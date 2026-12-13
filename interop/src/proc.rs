// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Child processes, their logs, and free loopback ports.

use std::fs::File;
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};

use crate::Ctx;

/// How often waits poll.
const POLL: Duration = Duration::from_millis(50);

/// A child process, its stdout and stderr in `<test dir>/<name>.log`. Killed
/// on drop.
pub struct Proc {
    name: String,
    child: Child,
    log: PathBuf,
}

impl Proc {
    /// Starts `cmd`, with no stdin.
    pub fn spawn(ctx: &Ctx, name: &str, mut cmd: Command) -> Result<Self> {
        let log = ctx.dir.join(format!("{name}.log"));
        let file = File::create(&log).with_context(|| format!("{}", log.display()))?;
        cmd.stdin(Stdio::null())
            .stdout(file.try_clone()?)
            .stderr(file);
        let child = cmd
            .spawn()
            .with_context(|| format!("unable to start {name}: {cmd:?}"))?;
        Ok(Self {
            name: name.to_owned(),
            child,
            log,
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn id(&self) -> u32 {
        self.child.id()
    }

    /// Everything it has written so far.
    pub fn log(&self) -> String {
        std::fs::read(&self.log)
            .map(|b| String::from_utf8_lossy(&b).into_owned())
            .unwrap_or_default()
    }

    /// The last lines it has written, for an error message.
    pub fn log_tail(&self) -> String {
        const LINES: usize = 40;
        let log = self.log();
        let lines: Vec<&str> = log.lines().collect();
        let start = lines.len().saturating_sub(LINES);
        format!(
            "--- {} (last {} lines of {}) ---\n{}",
            self.name,
            lines.len() - start,
            self.log.display(),
            lines[start..].join("\n")
        )
    }

    /// Fails if it has exited.
    pub fn check_running(&mut self) -> Result<()> {
        if let Some(status) = self.child.try_wait()? {
            bail!("{} exited: {status}\n{}", self.name, self.log_tail());
        }
        Ok(())
    }

    /// Waits up to `timeout` for it to exit.
    pub fn wait_timeout(&mut self, timeout: Duration) -> Result<ExitStatus> {
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(status) = self.child.try_wait()? {
                return Ok(status);
            }
            if Instant::now() >= deadline {
                bail!(
                    "{} still running after {timeout:?}\n{}",
                    self.name,
                    self.log_tail()
                );
            }
            std::thread::sleep(POLL);
        }
    }

    /// Waits up to `timeout` for it to exit successfully.
    pub fn wait_success(&mut self, timeout: Duration) -> Result<()> {
        let status = self.wait_timeout(timeout)?;
        if !status.success() {
            bail!("{} failed: {status}\n{}", self.name, self.log_tail());
        }
        Ok(())
    }

    /// Sends `SIGINT` (with `kill(1)`), as a Ctrl-C would.
    pub fn interrupt(&self) -> Result<()> {
        let status = Command::new("kill")
            .args(["-INT", &self.id().to_string()])
            .status()?;
        if !status.success() {
            bail!("kill -INT {}: {status}", self.name);
        }
        Ok(())
    }
}

impl Drop for Proc {
    fn drop(&mut self) {
        // It may have exited already.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Runs `cmd` to completion, failing if it takes over `timeout` or exits
/// unsuccessfully; returns its log.
pub fn run(ctx: &Ctx, name: &str, cmd: Command, timeout: Duration) -> Result<String> {
    let mut proc = Proc::spawn(ctx, name, cmd)?;
    proc.wait_success(timeout)?;
    Ok(proc.log())
}

/// A TCP port nothing listens on just now. Another process could take it
/// before it's used.
pub fn free_tcp_port() -> Result<u16> {
    Ok(TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?
        .local_addr()?
        .port())
}

/// An even UDP port whose odd neighbour is free too, for RTP and RTCP.
pub fn free_udp_pair() -> Result<u16> {
    for _ in 0..64 {
        let rtp = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0))?;
        let port = rtp.local_addr()?.port();
        if port.is_multiple_of(2)
            && port < u16::MAX
            && UdpSocket::bind((Ipv4Addr::LOCALHOST, port + 1)).is_ok()
        {
            return Ok(port);
        }
    }
    bail!("no free even/odd UDP port pair")
}

/// Waits up to `timeout` until something accepts TCP connections on
/// loopback `port`, failing early if `proc` exits.
pub fn wait_listening(proc: &mut Proc, port: u16, timeout: Duration) -> Result<()> {
    let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, port));
    let deadline = Instant::now() + timeout;
    loop {
        proc.check_running()?;
        if TcpStream::connect_timeout(&addr, Duration::from_millis(200)).is_ok() {
            return Ok(());
        }
        if Instant::now() >= deadline {
            bail!(
                "{} not listening on {addr} after {timeout:?}\n{}",
                proc.name(),
                proc.log_tail()
            );
        }
        std::thread::sleep(POLL);
    }
}

/// `result`, unless that's fine and `also` (e.g. a check that the servers
/// are still running) isn't. When both fail, the error says both, `result`'s
/// first.
pub fn and_also<T>(result: Result<T>, also: Result<()>) -> Result<T> {
    match (result, also) {
        (Ok(v), Ok(())) => Ok(v),
        (Ok(_), Err(e)) | (Err(e), Ok(())) => Err(e),
        (Err(e), Err(also)) => Err(anyhow::anyhow!("{e:?}\n\nalso: {also:?}")),
    }
}

#!/bin/sh
# Runs fuzz targets for a while each, under limits that make "never hang,
# never allocate unbounded" a finding (a `timeout-*`, `oom-*`, or
# `malloc-limit` artifact) rather than a slow run. Adapted from rocko's
# scripts/fuzz.sh.
#
# Usage: fuzz/fuzz.sh [-s SEEDS] [-j PARALLEL] SECS [TARGET...]
#
# Runs each TARGET (default: all of them) for SECS seconds, up to PARALLEL
# (default 1) at once, each on one core. Run from anywhere; needs a nightly
# toolchain and cargo-fuzz. Each target's corpus is fuzz/corpus/<target>/ and
# failing inputs go to fuzz/artifacts/<target>/, as with `cargo fuzz run`;
# both are gitignored. `cargo +nightly fuzz run <target> <input>` reproduces
# a failure. With -s, SEEDS/<target>/ is read as an extra corpus, if present:
# its inputs seed the run but new inputs go to fuzz/corpus/<target>/. After
# a run without a finding, the corpus is minimized (libFuzzer's `-merge=1`,
# as `cargo fuzz cmin` does), so it stays bounded by the target's coverage.
#
# Limits (https://llvm.org/docs/LibFuzzer.html#options):
#
# - `-timeout=10`: one input running longer than 10 s is a hang.
# - `-malloc_limit_mb=64`: any single allocation over 64 MiB, however
#   briefly it lives, is a finding: what a length field from the input sizes.
#   The largest buffers the targets allow are a 4 MiB frame
#   (`set_max_frame_bytes`, `client::MAX_FRAME_BYTES`), which a growing `Vec`
#   takes to 8 MiB, and 8 MiB of retained data (`max_retained_bytes`), which
#   the power-of-two `MarkBuf` ring may take to 16 MiB.
# - `-rss_limit_mb=2048`: the backstop for memory that piles up across
#   inputs. Most resident memory is AddressSanitizer's quarantine of freed
#   blocks, bounded below via ASAN_OPTIONS (a caller's own ASAN_OPTIONS
#   still win).
set -eu

seeds=
parallel=1
while getopts s:j: opt; do
  case $opt in
    s) seeds=$OPTARG ;;
    j) parallel=$OPTARG ;;
    *) echo "usage: $0 [-s SEEDS] [-j PARALLEL] SECS [TARGET...]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))
secs=${1:?usage: $0 [-s SEEDS] [-j PARALLEL] SECS [TARGET...]}
shift

cd "$(dirname "$0")"
if [ $# -eq 0 ]; then
  set -- $(cargo +nightly fuzz list)
fi
cargo +nightly fuzz build
bin_dir=../target/$(rustc +nightly -vV | sed -n 's/^host: //p')/release

ASAN_OPTIONS="quarantine_size_mb=64${ASAN_OPTIONS:+:$ASAN_OPTIONS}:detect_odr_violation=0"
export ASAN_OPTIONS

run_one() {
  target=$1
  corpus=corpus/$target
  mkdir -p "$corpus" "artifacts/$target"
  set -- "$corpus"
  if [ -n "$seeds" ] && [ -d "$seeds/$target" ]; then
    set -- "$@" "$seeds/$target"
  fi
  status=0
  "$bin_dir/$target" \
    -artifact_prefix="artifacts/$target/" \
    -timeout=10 \
    -malloc_limit_mb=64 \
    -rss_limit_mb=2048 \
    -max_total_time="$secs" \
    -print_final_stats=1 \
    "$@" > "artifacts/$target.log" 2>&1 || status=$?
  if [ "$status" -ne 0 ]; then
    echo "$target: FAILED (exit $status); see fuzz/artifacts/$target.log" >&2
    return 0
  fi
  rm -rf "$corpus.cmin"
  mkdir "$corpus.cmin"
  if "$bin_dir/$target" -merge=1 -timeout=10 -malloc_limit_mb=64 -rss_limit_mb=2048 \
      "$corpus.cmin" "$corpus" > "artifacts/$target.merge.log" 2>&1; then
    rm -rf "$corpus"
    mv "$corpus.cmin" "$corpus"
  else
    rm -rf "$corpus.cmin"
  fi
  echo "$target: ok, $(grep -E '^#[0-9]+.*DONE' "artifacts/$target.log" | tail -1)"
}

running=0
for target in "$@"; do
  run_one "$target" &
  running=$((running + 1))
  if [ "$running" -ge "$parallel" ]; then
    wait
    running=0
  fi
done
wait

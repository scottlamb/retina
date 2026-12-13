#!/bin/sh
# The interop tests (interop/) in Docker, with every program they use (interop/Dockerfile), on
# macOS, Linux or CI. Both ends of each test run inside the container: RTP over UDP between a
# macOS host and a container is unreliable.
#
#   scripts/interop.sh                  # every interop test
#   scripts/interop.sh mediamtx_ live555_  # arguments, if any, go to the test binaries (filters)
#
# The checkout is mounted read-only at /src. The build and the registry stay in volumes
# (retina-interop-*), so the host's target/ is untouched and a rerun builds only what changed.
# Each test's files (the clip, every program's log, what was received) are in the target volume
# under /target/tmp/<test>/; RETINA_INTEROP_OUT=dir copies them there after the run.
set -eu
repo=$(cd "$(dirname "$0")/.." && pwd)
docker build -q -t retina-interop "$repo/interop" >/dev/null
tty=
[ -t 1 ] && tty=-t
status=0
# shellcheck disable=SC2086 # $tty: one word or none
docker run --rm $tty \
  -v "$repo:/src:ro" \
  -v retina-interop-target:/target \
  -v retina-interop-cargo:/usr/local/cargo/registry \
  -w /src \
  retina-interop \
  cargo test -p retina-interop --locked --no-fail-fast -- --ignored --nocapture "$@" || status=$?
if [ -n "${RETINA_INTEROP_OUT:-}" ]; then
  mkdir -p "$RETINA_INTEROP_OUT"
  docker run --rm --user "$(id -u):$(id -g)" -v retina-interop-target:/target \
    -v "$(cd "$RETINA_INTEROP_OUT" && pwd):/out" \
    retina-interop sh -c 'cp -R /target/tmp/. /out/'
fi
exit "$status"

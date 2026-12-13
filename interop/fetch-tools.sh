#!/bin/sh
# Downloads the interop tests' pinned static builds of MediaMTX, ffmpeg and ffprobe for this
# machine, checks each download's SHA-256, and installs them into one directory:
#
#   interop/fetch-tools.sh                 # into target/interop-tools/bin, where the tests look
#   interop/fetch-tools.sh /usr/local/bin  # anywhere else (the Dockerfile does this)
#
# The tests find a program in, first, its own variable (RETINA_INTEROP_FFMPEG=/path/to/ffmpeg),
# then target/interop-tools/bin (or $RETINA_INTEROP_TOOLS_DIR), then PATH. A system ffmpeg works
# too if it has the encoders a test needs (libx264, libx265, libopus); the tests that need one
# it lacks are skipped.
#
# The pins are rocko's (mise.toml / mise.lock), so both projects test against the same builds:
#
# * MediaMTX: the release assets on GitHub.
# * ffmpeg 9.0.2, static GPL builds with libx264, libx265 and libopus. Linux: BtbN/FFmpeg-Builds,
#   the build ffmpeg.org links, a month-end autobuild (kept for years) from the release/9.0 branch.
#   macOS arm64: Martin Riedl's static release build, the ffprobe checksum as the site publishes it
#   (ffprobe.zip.sha256).
set -eu

dest=${1:-$(cd "$(dirname "$0")/.." && pwd)/target/interop-tools/bin}

mediamtx_version=v1.21.4
btbn_release=autobuild-2026-09-30-13-08
btbn_build=ffmpeg-n9.0.2-17-g2a571b6068
riedl=https://ffmpeg.martin-riedl.de/download/macos/arm64/1789931890_9.0.2

case "$(uname -s)/$(uname -m)" in
Linux/x86_64)
  mediamtx_asset=linux_amd64
  mediamtx_sha=be0c05d9c8af8338116977e7f1c3fcb409fbf882075e5ab075cf8baad76a59d2
  btbn_asset=$btbn_build-linux64-gpl-9.0
  btbn_sha=68ee646831adaae2495618346f3bba94ff207ff83bbd34d643e7004730d66269
  ;;
Linux/aarch64 | Linux/arm64)
  mediamtx_asset=linux_arm64
  mediamtx_sha=47784081da54c0608ea4dc359f5cfb19880209434769c532b3ed3a67ea99c29d
  btbn_asset=$btbn_build-linuxarm64-gpl-9.0
  btbn_sha=91afcd7695d4bbbb9e0057aa10baaf9875ec4e1a97303f9059ec971336a2ab46
  ;;
Darwin/arm64)
  mediamtx_asset=darwin_arm64
  mediamtx_sha=20dfa23c1db149b935c2f23439ffbf0820a0ac1d6979a6eb9b21f74fc8376647
  ffmpeg_sha=c8ed4c4e6978a03c485edbfe4e0a5dc2380f8a30bba5150531b31b094492d924
  ffprobe_sha=fcbe839537485eaee7a7a8bc5cbc0f90d53617e80943e8a5b2e31cb851197ea6
  ;;
*)
  echo "fetch-tools.sh: no pinned builds for $(uname -s)/$(uname -m); put mediamtx, ffmpeg and ffprobe on PATH" >&2
  exit 1
  ;;
esac

if command -v sha256sum >/dev/null; then
  sha256() { sha256sum "$1" | cut -d' ' -f1; }
else
  sha256() { shasum -a 256 "$1" | cut -d' ' -f1; }
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/retina-interop-tools.XXXXXX")
trap 'rm -rf "$work"' EXIT

# fetch URL SHA256 FILE: downloads URL to $work/FILE and checks it.
fetch() {
  echo "fetching $1" >&2
  curl -fsSL --retry 3 -o "$work/$3" "$1"
  actual=$(sha256 "$work/$3")
  if [ "$actual" != "$2" ]; then
    echo "fetch-tools.sh: $1: SHA-256 $actual, expected $2" >&2
    exit 1
  fi
}

mkdir -p "$dest"

fetch "https://github.com/bluenviron/mediamtx/releases/download/$mediamtx_version/mediamtx_${mediamtx_version}_$mediamtx_asset.tar.gz" \
  "$mediamtx_sha" mediamtx.tar.gz
tar -xzf "$work/mediamtx.tar.gz" -C "$work" mediamtx
install -m 755 "$work/mediamtx" "$dest/mediamtx"

if [ -n "${btbn_asset:-}" ]; then
  fetch "https://github.com/BtbN/FFmpeg-Builds/releases/download/$btbn_release/$btbn_asset.tar.xz" \
    "$btbn_sha" ffmpeg.tar.xz
  tar -xJf "$work/ffmpeg.tar.xz" -C "$work" "$btbn_asset/bin/ffmpeg" "$btbn_asset/bin/ffprobe"
  install -m 755 "$work/$btbn_asset/bin/ffmpeg" "$work/$btbn_asset/bin/ffprobe" "$dest/"
else
  fetch "$riedl/ffmpeg.zip" "$ffmpeg_sha" ffmpeg.zip
  fetch "$riedl/ffprobe.zip" "$ffprobe_sha" ffprobe.zip
  unzip -q -o "$work/ffmpeg.zip" -d "$work"
  unzip -q -o "$work/ffprobe.zip" -d "$work"
  install -m 755 "$work/ffmpeg" "$work/ffprobe" "$dest/"
fi

echo "installed mediamtx $mediamtx_version, ffmpeg and ffprobe 9.0.2 in $dest" >&2

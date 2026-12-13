# The interop tests' image (scripts/interop.sh runs them in it): Debian with Rust and every program
# the tests use, so the whole matrix runs the same anywhere, both ends of each test inside the
# container (RTP over UDP through Docker Desktop's NAT VM is unreliable).
#
# * Base: the official Rust image (Debian trixie), pinned by digest.
# * apt: snapshot.debian.org at a fixed date, so a rebuild installs the same packages: GStreamer
#   (rtspsrc and the elements the tests name), gst-rtsp-server. Not VLC: trixie builds it without
#   live555, its only RTSP client (`--rtsp-tcp` is an unknown option), so the VLC tests run only
#   natively (e.g. RETINA_INTEROP_CVLC=/Applications/VLC.app/Contents/MacOS/VLC).
# * test-launch: gst-rtsp-server's example, built from its release tarball (checksum pinned)
#   against Debian's library.
# * live555 (openRTSP, testOnDemandRTSPServer, live555ProxyServer): built from a pinned release.
# * MediaMTX, ffmpeg and ffprobe: the pinned static builds of fetch-tools.sh.
#
# The build context is this directory: `docker build -t retina-interop interop`.
FROM rust:1.100-slim-trixie@sha256:391b75c3f92c9be38199a8c5b93a4e05394f1b33e288aac99f327706f918a578

ARG DEBIAN_SNAPSHOT=20261210T000000Z
RUN set -eux; \
    rm -f /etc/apt/sources.list; \
    printf '%s\n' \
      'Types: deb' \
      "URIs: http://snapshot.debian.org/archive/debian/$DEBIAN_SNAPSHOT" \
      'Suites: trixie trixie-updates' \
      'Components: main' \
      'Signed-By: /usr/share/keyrings/debian-archive-keyring.gpg' \
      '' \
      'Types: deb' \
      "URIs: http://snapshot.debian.org/archive/debian-security/$DEBIAN_SNAPSHOT" \
      'Suites: trixie-security' \
      'Components: main' \
      'Signed-By: /usr/share/keyrings/debian-archive-keyring.gpg' \
      > /etc/apt/sources.list.d/debian.sources; \
    apt-get -o Acquire::Check-Valid-Until=false update; \
    DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      ca-certificates curl unzip xz-utils \
      gcc g++ libc6-dev make pkg-config libssl-dev libgstrtspserver-1.0-dev \
      gstreamer1.0-tools gstreamer1.0-plugins-base gstreamer1.0-plugins-good \
      gstreamer1.0-plugins-bad gstreamer1.0-rtsp; \
    rm -rf /var/lib/apt/lists/*

ARG GST_RTSP_SERVER_VERSION=1.26.2
ARG GST_RTSP_SERVER_SHA256=f942b2a499ed6d161222868db0e80de45297b4777ff189c6fb890bde698c2dc3
RUN set -eux; \
    cd /tmp; \
    curl -fsSLo gst-rtsp-server.tar.xz \
      "https://gstreamer.freedesktop.org/src/gst-rtsp-server/gst-rtsp-server-$GST_RTSP_SERVER_VERSION.tar.xz"; \
    echo "$GST_RTSP_SERVER_SHA256  gst-rtsp-server.tar.xz" | sha256sum -c -; \
    tar -xJf gst-rtsp-server.tar.xz "gst-rtsp-server-$GST_RTSP_SERVER_VERSION/examples/test-launch.c"; \
    cc -O2 -o /usr/local/bin/test-launch \
      "gst-rtsp-server-$GST_RTSP_SERVER_VERSION/examples/test-launch.c" \
      $(pkg-config --cflags --libs gstreamer-rtsp-server-1.0); \
    rm -rf /tmp/*

# live555 isn't packaged in trixie. VideoLAN keeps every release it builds VLC's contribs with;
# live555.com keeps only the latest.
ARG LIVE555_VERSION=2026.06.24
ARG LIVE555_SHA256=b22182db20fe554be886f74c453f6b900e471de9585a401b0b60228aebc27ef7
RUN set -eux; \
    cd /tmp; \
    curl -fsSLo live.tar.gz "https://download.videolan.org/pub/contrib/live555/live.$LIVE555_VERSION.tar.gz"; \
    echo "$LIVE555_SHA256  live.tar.gz" | sha256sum -c -; \
    tar -xzf live.tar.gz; \
    cd live; \
    ./genMakefiles linux; \
    make -j"$(nproc)"; \
    install -m 755 testProgs/openRTSP testProgs/testOnDemandRTSPServer proxyServer/live555ProxyServer \
      /usr/local/bin/; \
    rm -rf /tmp/*

COPY fetch-tools.sh /tmp/fetch-tools.sh
RUN /tmp/fetch-tools.sh /usr/local/bin && rm /tmp/fetch-tools.sh

# Not root: the tests' programs needn't be (and VLC refuses, should it come back). The volumes
# scripts/interop.sh mounts (/target, the registry) take their ownership from these directories
# when first created.
RUN set -eux; \
    useradd --create-home --uid 1000 interop; \
    mkdir -p /target /usr/local/cargo/registry; \
    chown -R interop /target /usr/local/cargo
USER interop

# Every program but cvlc is here, so a missing one is a failure, not a skip; and a checkout's own
# target/interop-tools (perhaps macOS builds) is never used.
ENV CARGO_TARGET_DIR=/target \
    RETINA_INTEROP_REQUIRE_ALL=1 \
    RETINA_INTEROP_OPTIONAL=cvlc \
    RETINA_INTEROP_TOOLS_DIR=/usr/local/bin

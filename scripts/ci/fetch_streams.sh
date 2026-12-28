#!/bin/bash
# Download certificate stream archives (release assets of tag $STREAMS_TAG, default streams-v1, one archive s7_<ID>.tar.zst per statement)
# and check them: archive SHA-256 against data/STREAMS_ARCHIVES.sha256, every member against data/STREAMS.sha256.
# usage: fetch_streams.sh ID...   -> streams/<ID>/{hdr.txt,seed.bin,pieces/*.bin}
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
TAG="${STREAMS_TAG:-streams-v1}"; mkdir -p streams dl
for a in "$@"; do
  f=s7_$a.tar.zst
  [ -f dl/$f ] || gh release download "$TAG" --repo "${STREAMS_REPO:-$GITHUB_REPOSITORY}" -p "$f" -D dl
  (cd dl && grep "  $f\$" "$ROOT/data/STREAMS_ARCHIVES.sha256" | sha256sum -c --quiet -)
  zstd -dc dl/$f | tar -xf - -C streams
  (cd streams && grep -F "  $a/" "$ROOT/data/STREAMS.sha256" | sha256sum -c --quiet -)
  want=$(grep -cF "  $a/" data/STREAMS.sha256); have=$(cd streams && find "$a" -type f | wc -l | tr -d ' ')
  [ "$want" = "$have" ] || { echo "member count mismatch for $a: $have files, $want pinned"; exit 1; }
  rm -f dl/$f
  echo "streams $a: OK ($have files)"
done

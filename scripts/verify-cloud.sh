#!/usr/bin/env bash
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
  printf 'Usage: %s LEAN_TOOLCHAIN_DIRECTORY [LOG_DIRECTORY]\n' "$0" >&2
  exit 2
fi
toolchain=$(realpath -- "$1")
checkout=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
logs=${2:-.lake/comparator-logs}
if [[ $logs = /* || $logs = ../* ]]; then
  printf 'Use a log directory under the isolated checkout.\n' >&2
  exit 2
fi
cd -- "$checkout"
image=circjac-comparator-runtime:lean435
docker build --file comparators/Dockerfile --tag "$image" comparators
docker run --rm --network none --cpus=2 --memory=12g \
  --security-opt seccomp=unconfined --security-opt systempaths=unconfined \
  --user "$(id -u):$(id -g)" \
  --mount "type=bind,src=$toolchain,dst=/lean,readonly" \
  --mount "type=bind,src=$checkout,dst=$checkout" \
  --workdir "$checkout" \
  --env PATH=/lean/bin:/usr/sbin:/usr/bin:/sbin:/bin \
  --env CIRCJAC_INDEPENDENT_KERNEL=1 \
  "$image" bash scripts/verify-comparator.sh --independent "$logs"

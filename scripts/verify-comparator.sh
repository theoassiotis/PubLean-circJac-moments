#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
independent=0
case "${1:-}" in
  "") ;;
  --independent) independent=1 ;;
  *) echo "Usage: $0 [--independent] [LOG_DIRECTORY]" >&2; exit 2 ;;
esac
if [[ "${1:-}" == --independent ]]; then shift; fi
logs=${1:-.lake/comparator-logs}
mkdir -p "$logs"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
failed=0
printf 'check	exit_status
' > "$logs/status.tsv"
run() {
  local name=$1 code=0
  shift
  timeout --kill-after=30 "${COMPARATOR_TIMEOUT:-1800}" "$@" > "$logs/$name.log" 2>&1 || code=$?
  printf '%s	%s
' "$name" "$code" | tee -a "$logs/status.tsv"
  (( code == 0 )) || failed=1
}
python3 verification/check.py
lean --version > "$logs/toolchain.log"
grep -Eq 'version 4\.35\.0([ ,]|$)' "$logs/toolchain.log"
run project-build lake build
run solution-build lake build Solution
run solution-axioms lake env lean -DautoImplicit=false comparators/Axioms.lean
for group in cayley normalization circular laguerre; do
  run "comparator-$group" lake comparator --config "comparators/$group.json"
done
if (( independent )); then
  run comparator-cayley-lean4lean lake comparator --config comparators/lean4lean.json
fi
exit "$failed"

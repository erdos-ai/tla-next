#!/usr/bin/env bash
# Waits until GITHUB_SHA has passed every suite a release needs, and fails if one didn't pass:
# Verification, Parity and Platforms, as they run on main. A pull request leaves the last two and
# some of the first to main. Reads GitHub with gh, and history from a full checkout.
set -euo pipefail

# The newest result of a check Depot posts. Any of its own apps may post it: Depot Checks, Depot
# Checks 2 to 7, or Depot Code Access.
depot_check() { # commit name
  gh api -X GET "repos/$GITHUB_REPOSITORY/commits/$1/check-runs" -f check_name="$2" -f filter=latest \
    --jq '[.check_runs[] | select(.app.slug | test("^depot-(code-access|checks(-[2-7])?)$"))] | max_by(.started_at) | if . == null then "missing" elif .status != "completed" then .status else .conclusion end'
}

platforms() {
  gh api -X GET "repos/$GITHUB_REPOSITORY/actions/workflows/platforms.yml/runs" -f head_sha="$GITHUB_SHA" \
    --jq '.workflow_runs | max_by(.run_started_at) | if . == null then "missing" elif .status != "completed" then .status else .conclusion end'
}

# Parity skips a push to main that changes only prose (its paths-ignore), so the result that counts
# is on the newest commit since the last one that changed anything else.
parity() { # name
  local commit result
  for commit in $parity_commits; do
    result=$(depot_check "$commit" "Parity / $1")
    [[ "$result" == missing ]] || break
  done
  echo "$result"
}

main=$(gh api "repos/$GITHUB_REPOSITORY/compare/main...$GITHUB_SHA" --jq .status)
[[ "$main" == identical || "$main" == behind ]] || { echo "$GITHUB_SHA isn't on main" >&2; exit 1; }

changed=$(git log -1 --first-parent --format=%H "$GITHUB_SHA" -- . ':(exclude,glob)**/*.md' ':(exclude)docs' ':(exclude)LICENSE')
[[ -n "$changed" ]] || { echo "No commit in $GITHUB_SHA's history changed more than prose" >&2; exit 1; }
parity_commits=$(git rev-list --first-parent "$GITHUB_SHA" "^$changed"; echo "$changed")

while true; do
  gate=$(depot_check "$GITHUB_SHA" "Verification / Gate")
  conformance=$(parity Conformance)
  differential=$(parity Differential)
  platforms=$(platforms)
  echo "Verification: $gate, Conformance: $conformance, Differential: $differential, Platforms: $platforms"
  waiting=false
  for result in "$gate" "$conformance" "$differential" "$platforms"; do
    case "$result" in
      success) ;;
      missing | queued | in_progress | waiting | pending | requested) waiting=true ;;
      *) echo "A suite didn't pass on $GITHUB_SHA. Run it again there, then this job." >&2; exit 1 ;;
    esac
  done
  [[ "$waiting" == true ]] || break
  sleep 30
done

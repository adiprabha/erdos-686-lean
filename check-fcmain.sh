#!/bin/bash
# Builds lean/standalone/K3N4_fcmain.lean against google-deepmind/formal-conjectures (no TaskSupport),
# then prints the axioms of the final theorems.
# Usage: lean/standalone/check-fcmain.sh [path to a formal-conjectures checkout]
#   Without an argument, clones formal-conjectures into lean/standalone/fc-main (git-ignored) at the commit
#   below. Needs elan, git, internet access (GitHub and the Mathlib cache), about 7 GB of disk.
set -eu
FC_COMMIT=3c015386985e74819d9e30929dda3ed181f2d08e   # main on 2026-12-05; toolchain leanprover/lean4:v4.33.1
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FC="${1:-$HERE/fc-main}"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ ! -d "$FC/.git" ]; then
  git clone https://github.com/google-deepmind/formal-conjectures.git "$FC"
  git -C "$FC" checkout --detach "$FC_COMMIT"
fi
cd "$FC"
lake exe cache get
lake build FormalConjectures.ErdosProblems.«686»
TMP="$(mktemp -d)/K3N4_fcmain_axcheck.lean"
{ cat "$HERE/K3N4_fcmain.lean"; printf '\n#print axioms Bounty.erdos_686_four_three\n#print axioms Bounty.k3_four_no_solution\n#check @Bounty.erdos_686_four_three\n'; } > "$TMP"
lake env lean "$TMP"
echo "exit code: $?"

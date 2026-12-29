#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
d=$(mktemp -d)
cp submission/*.lean "$d/"
cd "$d"
export LEAN_PATH=".:${LEAN_PATH:?Use lake env bash check.sh}"
lean --version
mods=(Base Upper Lower Roots Momentum Diamond Matrix Entries Signs Reduce Endpoint PC3472)
for m in "${mods[@]}"; do
  echo "Compiling $m"
  lean -j3 -o "$m.olean" "$m.lean"
done
mapfile -t deps < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lean --run "$root/RecheckAll.lean" "${deps[@]}" -- "${mods[@]}"

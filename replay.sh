#!/bin/bash
set -eu
export LEAN_PATH="$1:${LEAN_PATH:-}"
modnames=()
for f in "$1"/Formal/*.olean; do n=$(basename "$f" .olean); modnames+=("Formal.$n"); done
for f in "$1"/Referee*.olean; do n=$(basename "$f" .olean); modnames+=("$n"); done
lean --version
lean -j3 -DwarningAsError=true --run "$(dirname "$0")/KernelReplay.lean" "${modnames[@]}"

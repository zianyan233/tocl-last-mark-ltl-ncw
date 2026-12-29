#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${LEAN_PATH:-}" ]; then
  exec lake env sh -c 'test -n "$LEAN_PATH" && exec sh verify.sh'
fi
export LEAN_PATH=".:$LEAN_PATH"
lean --version
lean -j1 Key.lean

#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -f "$tmp/probe" "$tmp/ipc.o"; rmdir "$tmp"' EXIT
ulimit -c 0
for mode in default checks; do
    echo "Testing interrupted compaction ($mode)"
    case "$mode" in
        default) set -- -O2 ;;
        checks) set -- -O0 -DDUALFLOW_BUFFER_CHECKS ;;
    esac
    set -- "$@" -std=c17 -D_DEFAULT_SOURCE -Iinclude -Wall -Wextra -Wpedantic
    gcc "$@" -c src/ipc.c -o "$tmp/ipc.o"
    gcc "$@" -finstrument-functions tests/interrupted_buffer.c "$tmp/ipc.o" -o "$tmp/probe"
    "$tmp/probe"
done

#!/bin/sh
# All gates: a clean build (axiom pins, axiom audit, rule-name gate) and the
# two w3c-pinned checks of the pinned tables.
set -e
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
lake clean
lake build
W3C="${W3C_PINNED:-$HOME/projects/w3c-pinned}"
PYTHONDONTWRITEBYTECODE=1 python3 "$W3C/check.py" --doc ds --lean \
  --module OwlRlPr1.Full.Pinned.DirectSemantics --project "$(pwd)"
PYTHONDONTWRITEBYTECODE=1 python3 "$W3C/check.py" --doc profiles --lean \
  --module OwlRlPr1.Full.Pinned.Rules --project "$(pwd)"
# The bridge gate: pr1-cert certifies its positive fixtures and refuses
# each negative test with the named check (scripts/bridge/selftest.py).
lake build pr1-cert
PYTHONDONTWRITEBYTECODE=1 python3 scripts/bridge/selftest.py

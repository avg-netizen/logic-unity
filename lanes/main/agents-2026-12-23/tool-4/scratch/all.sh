#!/bin/bash
# all.sh: the audit against the built library, all test cases, the round trip
S=$(cd "$(dirname "$0")" && pwd); T=$S/../../tape-tool; L=$(cd "$S/../../../../../lean" && pwd)
(cd "$L" && LEAN_PATH=$(cat ~/.cache/logic-unity-tape-path) lean "$S/ToolAudit4.lean" > "$S/ToolAudit4.log" 2>&1)
"$T/tests/run.sh" > "$S/tests.log" 2>&1; "$T/tests/roundtrip.sh" > "$S/roundtrip.log" 2>&1; echo done >> "$S/roundtrip.log"

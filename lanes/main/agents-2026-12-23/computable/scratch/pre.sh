#!/bin/bash
# pre.sh Log: the proved statements of Log.log as a module Pre in the private copy, for quick trials
cd "$(dirname "$0")"; O=/tmp/claude-1002/s/862958720427/scratchpad/ol
export LEAN_PATH=$O:$(cat $HOME/.cache/logic-unity-tape-path)
python3 - "$1" <<'P'
import re,sys
out=[];cur=None
for l in open(sys.argv[1],errors='ignore').read().split('\n'):
    if l.startswith('BLOCK '): out.append([open(l.split()[1]+'.lean').read()]); cur=None
    elif l.startswith('OK '): cur=[l[3:]];out.append(cur)
    elif re.match(r'(FAIL|SKIP|PANIC|backtrace)',l): cur=None
    elif cur is not None and l.startswith('  '): cur.append(l)
open('Pre.lean','w').write("import LogicUnity.CrossRepo.RoadCrossRootMainCompHand\nset_option linter.all false\nset_option synthInstance.maxSize 2000\nset_option synthInstance.maxHeartbeats 400000\nset_option maxRecDepth 4000\nset_option maxHeartbeats 2000000\nopen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.TrackA.Raw LogicUnity.CrossRepo\nvariable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}\n"+'\n'.join('\n'.join(c) for c in out)+'\n')
P
s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/Pre.olean -i $O/Pre.ilean Pre.lean 2>&1 | grep -A3 error | head -20; echo "Pre in $(( $(date +%s)-s )) s"

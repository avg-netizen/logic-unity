# comments.py [write]: two comments; then checks that the text without comments is the same as at HEAD
import subprocess,re,sys
D='lean/LogicUnity/CrossRepo/'
E=[('RoadClosureIHead','''Used: `bound_strictly_before_core`, `fact_head_reach` (Dot); `stageJump_eq_stageOneI_iff` (Gemini). The
proof of `terminal_stable` is that of a private lemma in `GeminiClosureIPosCoreLastCut`.''','''Used directly: `core_of_reach_core`, `bound_strictly_before_core`, `global_reach_iff`, `fact_head_reach`
(Dot); `stageJump` with `stageJump_eq_stageOneI_iff`, `posCoreI_stageOneI_iff_forall_posNext_le`,
`classI_leastFailParam_purely_negative` (Gemini; the last one only in `core_head_row`); and `last_cut_row`
of `RoadClosureICore`. The proof of `terminal_stable` is that of a private lemma in
`GeminiClosureIPosCoreLastCut`.'''),
('RoadCrossRootMainOpen','''/-- **OPEN**: this bound holds in the joint class. Nothing here speaks for or against it. -/''','''/-- **OPEN**: this bound holds in the joint class. Settled later with a weaker constant for one call: if one call with one result leads from a valid tape with `p` rows and rank `ε_f` to a tape of the recursive class,
flat or not, then `L+7 ≤ 3p` (`one_call` in `RoadCrossRootThirdCallRows`). The exact form `L+16 ≤ 3p` is open there too, and nothing is proved for two or more calls to a tape that is not flat. -/''')]
def strip(s):
    o=[];i=0;d=0
    while i<len(s):
        if s.startswith('/-',i): d+=1;i+=2
        elif d and s.startswith('-/',i): d-=1;i+=2
        elif d: i+=1
        elif s.startswith('--',i):
            while i<len(s) and s[i]!='\n': i+=1
        else: o.append(s[i]);i+=1
    return ' '.join(''.join(o).split())
for f,a,b in E:
    p=D+f+'.lean'; s=open(p).read()
    if 'write' in sys.argv:
        assert s.count(a)==1,(f,s.count(a)); s=s.replace(a,b); open(p,'w').write(s)
    h=subprocess.run(['git','show','HEAD:'+p],capture_output=True,text=True,check=True).stdout
    print(f,'code unchanged:',strip(s)==strip(h),'text changed:',s!=h)

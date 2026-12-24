# comments.py [write]: comments that called settled statements open; then checks that the text without comments is the same as at HEAD
import subprocess,re,sys
D='lean/LogicUnity/CrossRepo/'
E=[('RoadClosureICofinal', 'that are positive cores, or have S as second next positive stage, are to be tested.', 'that are positive cores, or have S as second next positive stage, are to be tested, besides the rows with\nall points from S on (they are part of `Late`).'),
('RoadClosureICofinal', '/-- **All late copies change the same rows.** For a last cut nothing like this is proved. -/', '/-- **All late copies change the same rows.** For a last cut this is not proved; there, if S < K, one fixed\nrow changes under copies arbitrarily late below S (`GeminiClosureILastCutHeads.posCore_lastCut_changed_row`). -/'),
('RoadCrossRootThirdCallRows', 'under the hypothesis that the class has no row of 7 entries at these ranks.', 'under the hypothesis that `Q` has no row of 7 entries.'),
('RoadRankAboveStarts', '`Stages.startTape k`. Whether it has one stays open here. Proved:', '`Stages.startTape k`. It has one: `above_ranked` in `RoadRankTopEntries`, later; the statements here that assume it hold there. Proved:'),
('RoadRankAboveStarts', ' No theorem was found that gives `link` a rank.', ' Later `RoadRankLinkFrameLink.link_ranked`: `link` has a rank.'),
('RoadRankFiveRows', '  `Stages.startTape k`.\n\nThis is no statement', '  `Stages.startTape k`. Both have one: `unit_ranked` in `RoadRankThreeLeft`, `above_ranked` in `RoadRankTopEntries`, later.\n\nThis is no statement'),
('RoadOneMeasureShort', 'without a measure on all subsets of θ. Not covered', 'without a measure on all subsets of θ; later `clubs_in` in `RoadOneMeasureBelow` proves it if some κ₀ < θ has a long measure. Not covered'),
('RoadOneMeasureShortClub', 'that it guides is not proved here in these terms.', 'that it guides is `crit_tail` in `RoadOneMeasureInside`, later.'),
('RoadOneMeasureShortClub', "Not proved: that such an E is in L[V'].", "Not proved here: that such an E is in L[V']. Later: `crit_set` in `RoadOneMeasureInside`, if the short level is in L[V'], and `short_normal` in `RoadOneMeasureNormalShort`, if V is normal at a length from κ⁺ of L[V] on."),
('RoadOneMeasureInside', "Not proved: that κ < κ' alone puts L_δ[V] into L[V'].", "Not proved: that κ < κ' alone puts L_δ[V] into L[V']. Later `short_sets` in `RoadOneMeasureNormalShort`: it is so if V is normal at a length from κ⁺ of L[V] on, and δ < κ⁺ of L[V]."),
('RoadOneMeasureNormalShortRest', 'Nothing is said here on where its iterate goes.', 'Where its iterate goes: `short_other` in `RoadOneMeasureBelow`, later.')]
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

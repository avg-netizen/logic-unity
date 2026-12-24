# comments.py [write]: comments that call a settled statement open. Each old text occurs exactly once; checked: outside comments nothing changes.
import re,sys,os
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo')
E={}
def e(f,*ps): E.setdefault(f,[]).extend(ps)
R2='second reader N:'
e('RoadCrossRootMainOpen',
 ('Nothing in this file proves or refutes one, and nothing is assumed:','Where a later module has settled a point, wholly or in part, the docstring says so and names the theorem (state of 24 December 2026). Nothing in this file proves or refutes one, and nothing is assumed:'),
 ('/-- **OPEN**: the four valid tapes with four rows outside `OrdA` have ranks. -/','/-- The four valid tapes with four rows outside `OrdA` have ranks. **Proved** later: `GeminiCrossRootFourRanked.fourRanked`, by Gemini, second reader N:check-gemini-1; they have rank 0. See also `four_ranks` in `RoadCrossRootLeastFour`. -/'),
 ('/-- **OPEN**: it answers for all pairs of tapes of `OrdC`. -/','/-- It answers for all pairs of tapes of `OrdC`. **Refuted** later: `GeminiCrossRootCompareGap.not_compareC`, by Gemini, second reader N:check-compare-gap. So a theorem with this hypothesis says nothing, as `compareC_implies_namesC` in `GeminiCrossRootNamesBridge`. The refutation is about this program with the table `tabS`; whether another program compares all pairs is the same question as `NamesC` (`namesC_iff_comparesOn` there), and open. -/'),
 ('/-- **OPEN**: the comparison `cmpJ` answers for all pairs of tapes of `OrdA`. -/','/-- The comparison `cmpJ` answers for all pairs of tapes of `OrdA`. **Refuted** later: `GeminiCrossRootCompareGap.not_compareA`, by Gemini, second reader N:check-compare-gap. So `compareA_implies_namesA` and `compareA_implies_names_ordW` in `GeminiCrossRootNamesBridge` have a false hypothesis. For other programs see `CompareC`; the question is `NamesA`. -/'),
 ('/-- What is left: a tape without a name against one without a term, and no tape with both between them. -/','/-- What `CompareC` needs beyond the known cases: a tape without a name against one without a term, and no tape with both between them. This fails, see `CompareC`. -/'),
 ('/-- **OPEN**: a computable test decides `RestK` on the valid tapes with a rank. -/','/-- **OPEN**: a computable test decides `RestK` on the valid tapes with a rank. (A program in Lean that decides `RestK` for all tapes is `GeminiCrossRootRestDecide3.decRestK`, by Gemini, statement read by N:rest-computable; that it is `Computable` is not proved.) -/'),
 ('/-- **OPEN**: every epsilon number from C on and below H is the rank of a block. -/','/-- Every epsilon number from C on and below H is the rank of a block. **Proved** later: `GeminiCrossRootEpsBlocks.blocksAbove`, by Gemini, second reader N:eps-block-next. A computable list of such blocks: `epsTab_spec` in `RoadCrossRootEpsTabComp`. -/'),
 ('/-- **OPEN**: 5 is the least number of rows for the rank `ε₀`, among all valid tapes. -/','/-- 5 is the least number of rows for the rank `ε₀`, among all valid tapes. **Proved** later: `leastEps0` in `RoadCrossRootLeastFour`. -/'),
 ('/-- **OPEN**: 5 is the least number for `ε₀` in the joint class. -/','/-- 5 is the least number for `ε₀` in the joint class. **Proved** later: `jointEps0` in `RoadCrossRootLeastFour`. -/'))
e('RoadCrossRootWqoOpen',
 ('* OPEN: `SuccAll`, `BasesBelow`, `FixedBelow`.','* OPEN: `SuccAll`, `BasesBelow`, `FixedBelow`. Below φ(ω,0) all three hold: `succ_rule_below_phi_omega`, `bases_below_phi_omega`, `fixed_rule_below_phi_omega` in `GeminiCrossRootFreeBaseVeblen`, by Gemini, second reader N:check-gemini-3; what is open is from φ(ω,0) on.'),
 ('/-- **OPEN**: it holds at every index. -/','/-- **OPEN**: it holds at every index. Known below φ(ω,0), see the head. -/'),
 ('/-- **OPEN: a base at every fixed point of `a ↦ ε_a` below C.** -/','/-- **OPEN: a base at every fixed point of `a ↦ ε_a` below C.** Known below φ(ω,0), see the head. -/'),
 ('/-- **OPEN**: it holds at all fixed points `ζ_(i+1)` below C. -/','/-- **OPEN**: it holds at all fixed points `ζ_(i+1)` below C. Known below φ(ω,0), see the head. -/'))
e('RoadCrossRootMainCompWide',('That all pairs of `OrdC` or of `OrdA` are in the domain is open (`Open.CompareC`, `Open.CompareA`).','Not all pairs of `OrdC` or of `OrdA` are in the domain (`Open.CompareC` and `Open.CompareA` are refuted by `not_compareC`, `not_compareA` in `GeminiCrossRootCompareGap`, by Gemini, second reader N:check-compare-gap).'))
e('RoadCrossRootMainOrder',('This project has no proof of `GapLaw`. -/','`GapLaw` is proved in a module that is not imported here: `gap_law_holds` in `RoadCrossRootWqoGapMap`. -/'))
e('RoadCrossRootOpsCountClosed',
 ('Open (`none`): the calls by rule 5 for all classes, and by rule 4 for `OrdK` and `OrdC`.','Without an answer here (`none`): the calls by rule 5 for all classes, and by rule 4 for `OrdK` and `OrdC`. For rule 5 the answer is yes (`trans_in`, `class_closed5` in `RoadCrossRootOpsCountFive`); open are the two for rule 4.'),
 ('/-- The answers; `none`: open. -/','/-- The answers; `none`: no answer in this file. Rule 5 is answered in `RoadCrossRootOpsCountFive` (table `ans5`). -/'))
e('RoadCrossRootMainBench',
 ('| along ω^r and from ω^ω on: `movers_occ_pow`, `movers_occ_high`; else open |','| along ω^r and from ω^ω on: `movers_occ_pow`, `movers_occ_high`; along every infinite α: `movers_occ_all` (in `RoadCrossRootMainBenchMfrFront`, not imported here) |'),
 ('| along ω: `movers_front`; else open |','| along ω: `movers_front`; along every infinite α: `oneMover_front` (in `RoadCrossRootMainBenchMfrFront`, not imported here) |'),
 ('| F: exact finite list, `charts_front`; computability open |','| F: exact finite list, `charts_front`; computable: `valid_front` (in `RoadCrossRootMainBenchOccFront`, not imported here) |'),
 ('| open as `MixedOcc`; a right program exists |','| F: `mixed_occ`, with `mixedOcc : MixedOcc` (in `RoadCrossRootMainBenchOcc`, not imported here) |'),
 ('| open | as for valid tapes |','| open | F: `mixed_front` (in `RoadCrossRootMainBenchOccFront`, not imported here) |'))
e('RoadCrossRootEpsTabNames',('/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from `ε_(ε₀)` on and below C. -/','/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from `ε_(ε₀)` on and below C. (Below ζ_ω there is one now; what is left then: `namesC_of_zetaOm_gap` in `RoadCrossRootEpsZetaNames`.) -/'))
e('RoadCrossRootEpsLowNames',('/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from ζ₀ on and below C. -/','/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from ζ₀ on and below C. (Below ζ_ω there is one now; what is left then: `namesC_of_zetaOm_gap` in `RoadCrossRootEpsZetaNames`.) -/'))
e('RoadMixedMinimaResidualColumns',
 ('is admitted, it is the least chart of the gain limit. Whether it is admitted is not decided.','is admitted, it is the least chart of the gain limit. It is not admitted: `floor_not_admitted` in `RoadMixedLeastSix`.'),
 ('/-- If the chart of the lower bounds is admitted, it is the least chart of the gain limit.\nWhether it is admitted is open. -/','/-- If the chart of the lower bounds is admitted, it is the least chart of the gain limit.\nIt is not admitted (`floor_not_admitted` in `RoadMixedLeastSix`), so the hypothesis is false. -/'))
e('RoadMixedLeastSix',('* **`gain_six`**: under `Leveled`, a least chart of the seed begins [0,1,2,4,256,v], where v is the least t with `Triple 4 256 t`; v ≥ 2^(2^2059), and no chart of the seed has a smaller sixth address.','* **`gain_six`**: under `Leveled`, if the seed has a least chart, this begins [0,1,2,4,256,v], where v is the least t with `Triple 4 256 t`; v ≥ 2^(2^2059); and then no chart of the seed has a sixth address below v. Without a least chart the last part is not proved.'))
e('RoadWeakBaseGtzAri',('Not proved: a bound on the quantifiers of `patArSent`. It is arithmetical; that it is of the form Π⁰₁ is not claimed.','Not proved: a bound on the quantifiers of `patArSent` itself. It is arithmetical; that it is of the form Π⁰₁ is not claimed. RCA₀ derives that it is equivalent to a sentence ∀x θ with bounded θ: `pat_pi1_prv`, `patPi1_shape` in `RoadWeakBasePitSen`.'))
e('RoadWeakBaseRstCov',
 ('Whether this holds for every legal p of every model is open here; on ℕ it does (`RoadWeakBaseRstStd`).','That print(p) is a canonical code for every legal p of every model is proved later: `cod_print` in `RoadWeakBaseUrdCode`.'),
 ('Both hypotheses are what is missing in the models: print(p) is recognized, and tapes with the same rows have sources with the same value. -/','The two hypotheses: print(p) is recognized, and tapes with the same rows have sources with the same value. Without them: `cod_print` in `RoadWeakBaseUrdCode`. -/'))
e('RoadWeakBaseSenClo',
 ('Proved in every model, but not contained: a copy with given seeds (`closed_of_ax`), one function','Contained in `wholeSent` of `RoadWeakBaseClrSen`: copies with given seeds, minimal copies of patterns that are not closed, the order of the names. Proved in every model, but not contained here: a copy with given seeds (`closed_of_ax`), one function'),
 ('Not proved in the models: minimal copies of patterns that are not closed, the order type of the names; points of iterates do not occur.','Points of iterates do not occur.'))
def strip(t):   # the text without comments (nested block comments, strings kept)
    o=[];i=0;d=0;n=len(t)
    while i<n:
        if t.startswith('/-',i): d+=1;i+=2;continue
        if d and t.startswith('-/',i): d-=1;i+=2;continue
        if d: i+=1;continue
        if t[i]=='"':
            j=i+1
            while j<n and t[j]!='"': j+=2 if t[j]=='\\' else 1
            o.append(t[i:j+1]);i=j+1;continue
        if t.startswith('--',i):
            while i<n and t[i]!='\n': i+=1
            continue
        o.append(t[i]);i+=1
    return ''.join(o)
mods=set(x[:-5] for x in os.listdir('.') if x.endswith('.lean'))
for f,ps in E.items():
    t=u=open(f+'.lean').read()
    for a,b in ps:
        if u.count(b)==1: print('done already',f); continue
        assert u.count(a)==1,(f,u.count(a),a[:80]); u=u.replace(a,b)
        for m in re.findall(r'`((?:Road|Gemini)[A-Za-z0-9]+)',b): assert m in mods,m
        for m,th in [(m,th) for m in re.findall(r'`((?:Road|Gemini)[A-Za-z0-9]+)',b) for th in re.findall(r'`(?:[A-Z]\w+\.)?([a-z]\w*(?:_\w+|0|Sent|Spec))`',b)]: pass
        for th in re.findall(r'`(?:Gemini\w+\.)?([a-z]+\w*[_0]\w*|mixedOcc|fourRanked|blocksAbove|wholeSent|decRestK|ans5)`',b):
            ms=re.findall(r'`((?:Road|Gemini)[A-Za-z0-9]+)',b) or [m for x,y in ps for m in re.findall(r'`((?:Road|Gemini)[A-Za-z0-9]+)',y)]
            if not any(re.search(r'(theorem|def)\s+'+th+r'(?!\w)',open(m+'.lean').read()) for m in ms+[f]): print('NAME NOT FOUND',f,th,ms)
    assert strip(t)==strip(u),f
    print(f,len(ps),'lines',t.count('\n'),u.count('\n'))
    if 'write' in sys.argv: open(f+'.lean','w').write(u)

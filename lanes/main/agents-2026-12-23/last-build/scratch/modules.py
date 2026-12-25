# modules.py [write] (copy of clean-up-4/scratch/modules.py, with titles and theorems set by hand for new modules; last-build, 24 December; LEFT: modules left out on purpose): section 5 of lanes/main/cross-root/MODULES.md: every committed module Road*.lean without a line in sections 1 to 4, one line from its head (title and first main theorem).
# "+": added after commit c8c9c2b (24 December, 11:27). Run it again when a module is added; it replaces section 5 only.
import subprocess,re,sys,os,collections
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
BASE=os.environ.get('BASE','HEAD'); SKIP=re.compile(os.environ.get('SKIP','$^'))   # set by prep.sh: the commit that is built, and modules of running lanes that stay out
D='lean/LogicUnity/CrossRepo/'; MF='lanes/main/cross-root/MODULES.md'
git=lambda *a: subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout.split()
fs=[p[len(D):-5] for p in git('ls-tree','--name-only',BASE,D) if p.endswith('.lean') and not SKIP.search(p)]
new={p[len(D):-5] for p in git('diff','--name-only','--diff-filter=A','c8c9c2b',BASE,'--',D)}
M=open(MF).read().split('\n## 5. ')[0].rstrip('\n')+'\n'
SRC={'RoadClosureICore':'uses theorems by Dot and Gemini','RoadClosureIHead':'uses theorems by Dot and Gemini','RoadCrossRootEpsLow':'on a draft by Gemini; blocks by Dot','RoadCrossRootEpsTab':'on a draft by Gemini','RoadCrossRootEpsTabAll':'on a draft by Gemini','RoadCrossRootEpsZeta':'blocks built with operations by Dot',
 'RoadMixedLeastSix':'two statements first written in a draft by Gemini, the proofs are separate','RoadMixedPage':'some theorems copied from lane files by Astra','RoadmapAudit3':'theorems by Astra','RoadFiniteProofOrder':'by agy; does not compile, nothing may import it'}
TI={'RoadIblpDiagram':'Diagrams of the iBLP system and their operation, own definitions from the published text (`way_before_native`)','RoadIblpNative':'The native completion of a row: every old pair stays a pair of every member of the family, and the new pairs','RoadIblpRungs':'Ladders: after both completions of all rows a ladder is again a ladder (`Ladder.final`)','RoadIblpFacts':'The outside facts, as hypotheses in our own words, and what they give at every stage of a scan','RoadIblpRank':'The three kinds of calls together, and the end of every run','RoadWalls3EpsLaw':'The law for walls after an epsilon number; the converse need only be shown for limits of epsilon numbers','RoadDisplayWeak':'What the rank of a whole width needs: weak displays, long lists, certificates; at width four only reflection is left','RoadDisplayWidth':'One display with n+1 points gives a rank to every valid tape of width at most n; the converse question','RoadWeakBaseRasHilDrv':'Second-order arithmetic with arithmetical comprehension and transfinite induction up to each sum of the comparator of the canonical codes, in its usual form, and that its derivations go into S + TI',
 'RoadWeakBaseRasHilSen':'That this usual second-order arithmetic does not derive ⊥, as a sentence, and that RCA₀ derives it from "no sequence of canonical codes descends"',
 'RoadWeakBaseRamHilDrv':'Second-order arithmetic with arithmetical comprehension and transfinite induction below each notation < φ(1,0,0,0), in its usual form, and that its derivations go into S + TI','RoadmapHeight':'Which lengths L have, for each n, n points in the relation of order 2: exactly those ≥ C','RoadmapOffset':'A flat tape for the seed and the tape of its successor: both valid and stable, with their ranks'}   # no head in the file
TH={'RoadDisplayWeak':'ranked_of_weak`, `weak_four','RoadDisplayWidth':'ranked_of_display`, `Converse','RoadDisplayLongChart':'available_of_longCharts','RoadMatrixTapeTypes':'rankWitness_type','RoadMatrixBridge':'form_expand','RoadIblpRank':'covered_acc','RoadIblpRuleE':'covered_ranked','RoadIblpFive':'five_ranked','RoadIblpFacts':'Facts','RoadMatrixCovers':'expansionsEnd_of_callsEnd','RoadWalls3EpsLaw':'converse_iff_limit_of_epsilons','RoadWalls3FirstRoofValue':'first_roof_value','RoadWeakBaseRasHilDrv':'hder_dv','RoadWeakBaseRasHilSen':'nd_uc_prv','RoadWeakBaseTibCAca':'strength','RoadWeakBaseTibCEmb':'der_emb','RoadWeakBaseTibCVal':'dv_true','RoadWeakBaseTibCDv':'dv_iff','RoadWeakBaseTibCCod':'dv_of_sox','RoadWeakBaseTibSTree':'step_wgT','RoadWeakBaseTibCode':'ev_leS','RoadWeakBaseSepMFal':'fq_spec','RoadWeakBaseSepMGThy':'TLx',
 'RoadWeakBaseMTypeRank':'mo_type','RoadWeakBaseExprCodType':'expr_type',
 'RoadWeakBaseRamHilDrv':'hder_dv','RoadWeakBaseRamDrv':'dTi','RoadWeakBaseUnprovGen':'gen','RoadRankLinkFrameGrow':'grow_tail','RoadRankLinkFrameLink':'link_ranked','RoadRankThreeLeft':'three_ranked','RoadCrossRootOrdETestOut':'outT_spec','RoadOneMeasureInsideRec':'rec_mem','RoadOneMeasureNormalShortCol':'collapse_mem','RoadOneMeasureNormalShortRest':'short_not_long','RoadCrossRootBackBlocksCls':'inB_halts','RoadCrossRootNamesMoreB':'namesB_iff_namesC',
 'RoadClosureETwoPins':'two_wall','RoadClosureEWalls':'wall_add','RoadClosureICore':'last_cut_row','RoadClosureIHead':'eq_iff_core_heads_kept','RoadCrossRootThirdCallRows':'one_call','RoadWeakBaseGtsFml':'Fm','RoadWeakBaseGtsHilFm':'Hf','RoadWeakBaseGtsDrv':'Der','RoadWeakBaseGtsDv':'Dv','RoadWeakBaseGtsTrm':'Cm','RoadWeakBaseGtsHilDrv':'hder_bot','RoadWeakBaseGtsRed':'s_of_gam','RoadWeakBaseGtsHilSen':'nd_u2_prv','RoadWeakBaseGtsSen':'nd_s_prv',
 'RoadCrossRootEpsNext':'next_least','RoadCrossRootEpsLow':'zetaTab_all','RoadWeakBaseKpiMain':'pi1_kt','RoadWeakBaseKpiFfm':'cov_ffm_aca','RoadWeakBaseKpiNat':'kt_true','RoadWeakBasePitSen':'flmPi2_patPi1_prv','RoadWeakBasePitCov':'flmPi2','RoadmapPins':'keep','RoadmapCone':'fan_spec','RoadmapDiagonal':'overhead','RoadmapHeight':'rich_iff','RoadmapOffset':'next','RoadmapStep':'test_iff','RoadmapTriples':'fixedPair'}   # chosen by hand
SEC=[('CROSS-ROOT without one measure and Track A',r'RoadCrossRoot(?!Main(Coit|Meas|Bench|Plain|Track))'),('One measure: iterates and levels',r'RoadCrossRootMainCoit'),('One measure: measures and their names',r'RoadCrossRootMainMeas'),
 ('One measure: patterns and the completion test',r'RoadCrossRootMainBench'),('Statements from plain definitions',r'RoadCrossRootMainPlain'),('Track A',r'RoadCrossRootMainTrack'),('RCA₀ and stronger theories (WEAK BASE)',r'RoadWeakBase'),
 ('Mixed',r'RoadMixed'),('Other rows of the roadmap',r'Road')]
def line(f):
    t=open(D+f+'.lean').read(); m=re.search(r'/-!(.*?)-/',t,re.S); h=m[1].strip() if m else ''
    m=re.match(r'#+\s*(.+(?:\n(?!\s*$|\s*[*#]).+)*)',h); ti=TI.get(f) or ' '.join(m[1].split()) if m or f in TI else (re.split(r'(?<=[.]) ',' '.join(h.split()))[0] or None)
    if ti and len(ti)>200: ti=re.split(r'(?<=[.:;]) ',ti)[0]
    thms=re.findall(r'\*\*[^*]*?`([A-Za-z_][\w.\']*)`',h) or re.findall(r'^\s*[*-] `([A-Za-z_][\w.\']*)`',h,re.M)
    thms=[x for x in thms if re.search(r'(theorem|lemma|def|abbrev|structure|inductive)\s+(\S*\.)?'+re.escape(x.split('.')[-1])+r'(?!\w)',t)]
    if f in TH: assert all(re.search(r'(theorem|def|abbrev|structure) (\S*\.)?'+x+r'(?!\w)',t) for x in TH[f].split('`, `')),(f,TH[f]); return ti,TH[f]
    return ti,thms[0] if thms else None
LEFT=set()
RUN=[p[len(D):-5] for p in git('ls-tree','--name-only',BASE,D) if p.endswith('.lean') and SKIP.search(p) and '/Road' in p]
miss=[f for f in fs if f not in LEFT and f.startswith('Road') and not f.startswith('RoadRoot') and not re.search(r'(?<![A-Za-z0-9])('+re.escape(f)+'|'+re.escape(f.replace('RoadCrossRoot',''))+r')(?![A-Za-z0-9])',M)]
G=collections.defaultdict(list); nt=[]
for f in miss:
    s=next(i for i,(_,p) in enumerate(SEC) if re.match(p,f)); ti,th=line(f)
    if not ti: nt.append(f); ti='(no title in the file)'
    ti=ti.replace('codes. WEAK BASE, ','codes. ')
    ti=re.sub(r'^(CROSS-ROOT|WEAK BASE|Mixed)\s*[:,]\s*','',ti); ti=ti[0].upper()+ti[1:] if ti[1:2].isalpha() or ti[:2]=='a ' else ti; ti+='' if ti.endswith('.') else '.'
    G[s].append(f"- **`{f.replace('RoadCrossRoot','')}`**{' +' if f in new else ''} {ti}"+(f' `{th}`' if th else '')+(f' *({SRC[f]})*' if f in SRC else ''))
o=[M,f'''## 5. The other modules, all tracks

Sections 1 to 4 describe the modules `RoadCrossRoot…` of 23 December, 15:30. This section lists the {len(miss)} other modules `Road*.lean`, one line each: the title in the head of the file and the first theorem or definition named there. It is made by `lanes/main/agents-2026-12-23/last-build/scratch/modules.py`; what rests on these modules is not computed. "+" means: added after 24 December, 11:27. Whose draft or operations a module uses is said for the modules with "+", and for a few others, where the head of the file or a note says it; some modules of the last part, from before 22 December, may be by other agents. For what is by Gemini or Dot among the *imports*, see the heads of the root files `RoadRoot*.lean`; these build whole tracks, `RoadRootRest` the modules outside the five tracks, and are not listed here.
''']
for i,(n,_) in enumerate(SEC):
    if G[i]: o.append(f'### 5.{len([x for x in range(i+1) if G[x]])} {n} ({len(G[i])})\n\n'+'\n'.join(G[i])+'\n')

# Filed results by Gemini, statements checked by one of ours (notes integrate-gemini-1 to -5 and -7), filed since clean-up-3; lines by hand.
GEM=[('GeminiClosureEFirstLimit','CLOSURE on E: the first limit of walls that the older laws do not pass is no wall; where the next wall is','next_wall_eq_l_add_D','row 26','1'),
('GeminiClosureELimitWalls','CLOSURE on E: the same step after every (ε₀·ω²)·n, and that it breaks down at ε₀·ω³','not_wall_lOm_le_add_D','row 5','2'),
('GeminiClosureEWallTower','CLOSURE on E: the next wall after every ε₀·ω^(k+2), and that nothing from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω is guarded','not_wall_LT_lt_WT','row 5','4'),
('GeminiClosureILastCutHeads','CLOSURE on I: the last cut with S a positive core, which facts a copy has to keep','posCore_lastCut_eq_iff_kept','row 4','3'),
('GeminiCrossRootEpsLevel','Names up to φ(ω,0), a computable table of blocks','names_tabPhiOm','row 25','1'),
('GeminiCrossRootEpsTransfinite','Names up to φ(ω,φ(ω,0)), a computable table of blocks','names_tabTrans','rows 13, 25','4'),
('GeminiCrossRootOmegaNonIsolated','The rank of ω-pointers over certain bodies that are not isolated',None,'row 7','2'),
('GeminiCrossRootRestDecided','`RestK` and `OrdR` are decided by a program',None,'row 14','1'),
('GeminiCrossRootRowOrderMonotone','A well-quasi-order on `OrdA` along which the rank is monotone',None,'row 18','2'),
('GeminiCrossRootThirdCallSevenLean','No tape of the recursive class has a row of more than 6 entries; the bound L+16 ≤ 3p for one call, from L = 22 on','treeIn_le_six','row 15','4'),
('GeminiMeasLongOrders','One measure: one moving map with sums along longer orders','one_mover_long_orders_equiv','row 21','2'),
('GeminiMeasSmallClassAudit','One measure: single steps of the program for one moving map; the theorem itself stays by hand',None,'row 29','2'),
('GeminiMeasSmallClassLean','One measure: copies of a pattern with sums and at most one moving map shrink to bounded seeds; the program itself stays by hand','oneMover_shrink_bounded_seeds','row 29','5'),
('GeminiMeasThreeMovers','One measure: three moving maps with sums, the reduction','compile3_iff_nat','row 21','2'),
('GeminiRecoverTwoPoints','RECOVER: two points and unrelated movers, equivalent to equal tables for every n','two_recover_iff_from_six','row 24','3'),
('GeminiTrackAExactTransfer','Track A: transfer between pairs, more settled pairs','exactAt_root_0_11_iff_0_7','row 28','1'),
('GeminiTrackAInvAndI2','Track A: what transfer gives for i = 2','no_rangeU_2_transfer_other_above_12','row 20','2'),
('GeminiWeakBaseAnyStepCover','WEAK BASE: covering statements without the condition on the first row',None,'row 23','1'),
('GeminiWitnessForwardFirstCase','WITNESSES (F): the raised family at n = 4d, first cases','not_triple_16_256_65536','row 8','3'),
('GeminiWitnessForwardSplitBoundComplete','WITNESSES (F): the three results that `GeminiWitnessForwardSplitBound` left unproved',None,'row 8','3'),
('GeminiClosureEOmegaPowOmega', 'CLOSURE on E: the first wall after ε₀·ω^ω and the period of the walls after it', 'wall_WOm', 'rows 5, 26', '7'),
('GeminiClosureEOmegaAddKTower', 'CLOSURE on E: the first wall after every ε₀·ω^(ω+k) and after ε₀·ω^(ω·2), with the periods', 'wall_WOmK', 'rows 5, 26', '7'),
('GeminiClosureIBrokenSuitable', 'CLOSURE on I: a row that breaks the closure is suitable; exact form of a failure at a limit of cuts', 'broken_suitable', 'row 4', '7'),
('GeminiCrossRootEpsPhiOmegaPlusOne', 'Names up to φ(ω+1,0), a computable table of blocks', 'names_tabOmPlusOne', 'rows 13, 25', '7'),
('GeminiCrossRootOmegaNonIsolatedGeneral', 'The a·ω law for ω-pointers fails for a body with two rows', 'not_forall_nonisolated_omegaPointer_mul_omega', 'row 7', '7'),
('GeminiCrossRootThirdCallExact', 'The exact bound L+16 ≤ 3p for one call, for every L ≥ 14 but L = 15', 'third_one_call_ge_14_ne_15', 'row 15', '7'),
('GeminiCrossRootThirdTwoCalls', 'Two calls lead from p rows to at most 4p−9; the factor 4 is needed', 'treeIn_two_calls_four', 'row 15', '7'),
('GeminiMixedSeedPlaces', 'Mixed: places 7 to 10 of a least chart of the seed, bounds and necessary conditions', None, 'row 11', '7'),
('GeminiSeedTransport', 'Mixed: one word cannot carry a small failure of the seed over to 4 and 256', 'transport_destroys_failure', 'row 30', '7'),
('GeminiRankWideSideFiveRows', 'RANK (W): 11 of 23 tapes with five rows and width 6 give no rank above width 5; the other 12 are reduced to 9 limit tapes', None, 'row 3', '7'),
('GeminiRecoverMultiPoints', 'RECOVER: any finite number of points, patterns without a word between points and patterns with one word', 'fin_invariant_singleton', 'row 12', '7'),
('GeminiTrackAInvObstructions', 'Track A: W 66 and W 108 are not in `Inv 0`', 'W66_not_mem_inv_0', 'rows 20, 28', '7'),
('GeminiTrackAInvSeparation', 'Track A: equal tables up to κ₄ do not decide `Inv`', 'dyadic_4_separates_above_kappa4', 'rows 20, 28', '7'),
('GeminiWitnessForwardFiveD', 'WITNESSES (F): the raised family for d = 4 and n < 32', 'every_d4_lt_32', 'rows 2, 8, 27', '7')]
# 25 December: integrate-gemini-8 and -9, check-limit-three
GEM.append(('GeminiCrossRootCmpCTabU', '`cmpC` with the table `tabU` answers exactly if both tapes have a name', 'cmpC_of_mid', 'row 17', '9'))
GEM.append(('GeminiCrossRootCovECovADisagree', '`covA` yes and `covE` no for a pair in `OrdA` with 7 and 9 rows', 'not_covE_eq_covA_on_ordA', 'row 18', '9'))
GEM.append(('GeminiCrossRootD3ExactRank', 'The rank of the pointer over D₃ is ν, the rank of `gainLimit`', 'omegaPointer_D₃_exact_rank', 'row 7', '9'))
GEM.append(('GeminiCrossRootOneCopyTriple', 'The ranks with 0, 1, 2 copies do not fix the rank of a limit tape; infinitely many such pairs', 'refute_one_copy_triple_family', 'row 32', '9'))
GEM.append(('GeminiCrossRootThirdCallFifteen', 'The bound (L+16)/3 for one call for all L ≥ 14', 'third_one_call_ge_14', 'row 15', '9'))
GEM.append(('GeminiMeasTermCalculus', 'One measure: patterns in which every point is named by a term: occurrence, least copies, comparison, recovery', 'ki_termPresented_has_least_copy', 'row 22', '9'))
GEM.append(('GeminiMixedDescentThreshold', 'Mixed: least place to which a word 4 ↦ 256 can send 8 and 16', 'triple_seed_act_16_ge_65536', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedPairWordFourMinima', 'Mixed: which words 4 ↦ 256 cannot lead to a smaller chart', 'pairWord_four_minima', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturns256Lt16', 'Mixed: which r < 16 have `Returns 256 r`', 'returns_256_iff_lt_sixteen', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturns65536', 'Mixed: `Returns y 4` with y > 256 needs y > 65536 (`GeminiMixedReturnsFourFar` says more)', 'not_returns_65536_four', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsBarrier', 'Mixed: `Returns y 1` exactly for y = 2^(2^k)', 'returns_one_iff', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsFiveToFifteen', 'Mixed: which y have `Returns y r`, r = 5 to 15, below 2^(2^2059)', 'not_returns_five_to_fifteen_gt_256_lt_tower', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsFourFar', 'Mixed: no y with 256 < y < 2^(2^2059) and `Returns y 4`', 'not_returns_four_lt_tower', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsFourLtTower', 'Mixed: `Returns y 4` below 2^(2^2059) for y = 5, 6, 8, 16, 256 only', 'returns_four_iff_lt_tower', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsFullBandFar', 'Mixed: for 2 ≤ r < 256 no y with 256 < y < 2^(2^2059) and `Returns y r`', 'not_returns_below_256_lt_tower', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsThreeLtTower', 'Mixed: `Returns y 3` below 2^(2^2059) for y = 4, 256 only', 'returns_three_iff_lt_tower', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedReturnsTwoBarrier', 'Mixed: `Returns y 2` for y ≤ 65536', 'returns_two_le_65536_iff', 'rows 11, 30', '9'))
GEM.append(('GeminiMixedSeedUpperJ13J14', 'Mixed: named upper bounds for the sixth number v of the seed, under total F', 'least_seed_upper_bounds', 'row 11', '9'))
GEM.append(('GeminiMixedTripleCompose', 'Mixed: if c ↦ i ↦ e and i ↦ e ↦ t, then c ↦ e ↦ t', None, 'row 30', '9'))
GEM.append(('GeminiMixedTripleNonMono', 'Mixed: a larger middle number can allow a smaller last one', 'triple_not_monotone_in_second', 'row 30', '9'))
GEM.append(('GeminiPatOrdFourPairs', 'Patterns: none of the four open pairs of order 3 is decided by the rules', 'all_four_pairs_undecided_by_DWRT', 'row 35', '9'))
GEM.append(('GeminiPatOrdHigherLSR', 'Patterns: the rule for higher rows, with a chain condition; a pair for N = 4', 'canonicalValue_Q_eq_B', 'row 35', '9'))
GEM.append(('GeminiPatOrdLimitClosureThreshold', 'Patterns: limits β of ≤ₘ-successors δ of a with δ ≤ᵣ β are ≤ₘ-successors of a exactly for m ≤ r+2', 'limit_closure_threshold_iff', 'row 35', '9'))
GEM.append(('GeminiPatOrdPairPA', 'Patterns: the four pairs have equal values, for all rows m ≥ 3 in place of 3', 'canonicalValue_three_all_four_pairs', 'row 35', '9'))
GEM.append(('GeminiPatOrdRefuteAllCN', 'Patterns: C_N is false for every N ≥ 3: a pair with equal values that the rules D, W, R, T⁺ leave undecided', 'canonicalValue_QN_eq_BN', 'rows 33, 35', '9'))
GEM.append(('GeminiTrackAInvBandExclusion', 'Track A: a word in `Inv i` moves no number to a new place from κᵢ on and below κᵢ₊₁', 'no_inv_transfer_in_band_root', 'rows 20, 28', '9'))
GEM.append(('GeminiWitnessForwardD4ThirtyTwo', 'WITNESSES (F): d = 4, n ≤ 32, under total F', 'four_every_through_thirtytwo', 'rows 2, 8, 27', '9'))
GEM.append(('GeminiWitnessForwardD4Tower2059', 'WITNESSES (F): d = 4, all n with q + n < 2^2059', 'four_every_lt_tower2059', 'rows 2, 8, 27', '9'))
GEM.append(('GeminiPatOrdLimitThreeAdditive', 'Patterns: limits of ≤₃-successors for pure and additive patterns; the limit question answered with no', None, 'row 35, N:check-limit-three', None))
GEM.append(('GeminiRecoverAppCoinc', 'RECOVER: two points: when a·b and a agree at a point, and the words wᵐ and wᵐ·wᵏ', 'two_invariant_compPow_app_compPow', 'row 12', '8'))
GEM.append(('GeminiRecoverAppCompTowerCoinc', 'RECOVER: two points: where a·b and a∘b agree, and pairs of words of this kind', 'two_invariant_pair_app_comp', 'row 12', '8'))
GEM.append(('GeminiRecoverAppPrefixCancel', 'RECOVER: any finite number of points: a common word in front does not change the question', 'recover_image_app_iff', 'row 12', '8'))
GEM.append(('GeminiRecoverAtlasSix', 'RECOVER: equal tables for n = 6', 'atlas_six_eq`, `recover_iff_from_seven', 'row 12', '8'))
GEM.append(('GeminiRecoverBandSeparatedPowers', 'RECOVER: any finite number of points: powers of words in separate bands', 'fin_invariant_band_separated_powers', 'row 12', '8'))
GEM.append(('GeminiRecoverBandThreeSeven', 'RECOVER: n = 7, points in [μ₄, γ(4))', 'upperBand3Atlas_seven_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverBarrierBand', 'RECOVER: n = 8, points from γ(4) on', 'bandAtlas_eight_four_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverCompCoinc', 'RECOVER: two points and two words: the exact remaining question', 'two_invariant_pair_iff_coinc', 'row 12', '8'))
GEM.append(('GeminiRecoverFifthBandNine', 'RECOVER: n = 9, points from γ(4) on; the reduction to smaller tables', 'fifthBandAtlas_nine_eq`, `scaledBandAtlas_eq_of_atlas_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverLowerBand', 'RECOVER: every n, points below μ', 'lowerBandAtlas_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverMuBandEight', 'RECOVER: n = 8, points in [μ, γ(2))', 'r4BandAtlas_eight_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverMuBandSeven', 'RECOVER: n = 7, points in [μ, γ(2))', 'r4BandAtlas_seven_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverR5BandEight', 'RECOVER: n = 8, points in [γ(2), σ)', 'r5BandAtlas_eight_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverR5BandSeven', 'RECOVER: n = 7, points in [γ(2), σ)', 'r5BandAtlas_seven_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverR6BandSeven', 'RECOVER: n = 7, points in [σ, γ(3))', 'r6BandAtlas_seven_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverScalingEmbedLift', 'RECOVER: Laver tables: from A_m to A_(m+1) for multiplication by 2^r', 'scalingEmbed_succ_iff_eighth', 'row 12', '8'))
GEM.append(('GeminiRecoverScalingEmbedTwo', 'RECOVER: Laver tables: multiplication by 4 maps A_m into A_(m+2) exactly for m ≤ 4, by odd powers of 2 only for m ≤ 2', 'scalingEmbed_two_iff_le_four', 'row 12', '8'))
GEM.append(('GeminiRecoverSelfAppSemigroup', 'RECOVER: any finite number of points: words composed from w and w·w', 'multi_invariant_selfAppSemigroup', 'row 12', '8'))
GEM.append(('GeminiRecoverThirdBand', 'RECOVER: n = 7, points from γ(4) on', 'thirdBandAtlas_seven_eq', 'row 12', '8'))
GEM.append(('GeminiRecoverThirdBandEven', 'RECOVER: even n: which rows are live at 2^(n−3)', 'live_at_sub_three_even_subset', 'row 12', '8'))
GEM.append(('GeminiRecoverTowerMonoid', 'RECOVER: two points: words composed from w, w·w, w·(w·w), …', 'two_invariant_towerMonoid', 'row 12', '8'))
GEM.append(('GeminiRecoverTwoCodeSingleEdge', 'RECOVER: two points, two words: patterns in which no pair of points is joined by both words', 'two_invariant_two_codes_single_edge', 'row 12', '8'))
GEM.append(('GeminiRecoverUpperBandParity', 'RECOVER: every n ≥ 4, points from γ(n−2) on', 'upperBandAtlas_eq_unconditional', 'row 12', '8'))
GEM.sort()
DOT=[('DotIClosurePositiveRepairFiniteTargetLower','CLOSURE on I, S no positive core: the chain that narrows the first failure','lower_to_finite_target'),
('DotRankWidthFiveReplayOver','RANK: the call of one row over a pair, with any rows between','over_grow'),
('DotRankWidthFiveReplayPlainFrame','RANK: movable blocks as frames','dotPlainPairAllows'),
('DotRankWidthFiveReplaySeamCopy','RANK: copies of a word beside the seam stay aligned','copied_aligned'),
('DotRankWidthFiveReplaySeamRanked','RANK: words with aliases over a fixed prefix have a rank','ladder_decorated_ranked'),
('DotRankMovingHeaderDouble','RANK: movable blocks are closed under the second relay','dot_block_double'),
('DotRankMovingHeaderNativePair','RANK: a native pair is allowed','dot_native_unit_allows'),
('DotRankMovingHeaderRouteReturn','RANK: the route returns, and its length','route_return_len'),
('DotRankMovingHeaderAliasClass','RANK: aliases of rows with a recorded donor, to every depth','dotAnyMacroClass'),
('DotRankMovingHeaderLooseAliasClass','RANK: the same with less asked of the donor','dotLooseAnyMacroClass'),
('DotRankMovingHeaderPairAlias','RANK: aliases of a pair lead back to the pair; no rank statement','dotAnyPairClass'),
('DotRankMovingHeaderD2Reduction','RANK: D₂ has a rank iff every tape of one family has one','D2_rank_iff_stripes'),
('DotWitnessRaisedBandFork','WITNESSES (F): the raised family for d = 4, n = 16','every_four_sixteen'),
('DotWitnessRaisedBandSourceClass','WITNESSES (F): where a second source can lie','no_source_between')]
UNK=[('JointPinsClosureWallLimit','CLOSURE on E: the first guarded point from a limit of walls on; S_E = C_E if below S_E it is always a wall (not proved)','stageOne_eq_coreLimit_of_limit_first_guard_wall'),
('JointPinsClosureTransfiniteEngine','CLOSURE on E: transfer lemmas for blocks of walls','reach_of_blocks_transfinite'),
('JointPinsClosureOmegaMulTower','CLOSURE on E: the next wall after ε₀·ω^(ω·m+k), for all finite m ≥ 1 and k','wall_WOmMK'),
('JointPinsClosureOmegaSqCompression','CLOSURE on E: the next wall after ε₀·ω^(ω²)','wall_WOmSq')]
OLDG=[('TransfiniteVeblenFundSys','Fundamental sequences for codes below the large Veblen ordinal; no Bachmann property','fsL1_strictMono'),
('Wilken2026FundSeq','`fseq` after Wilken (2026), defined, with values; not shown to be a system of fundamental sequences','fseq_phi_omega_0'),
('HardyVisibilitySVO','Fundamental sequences with the Bachmann property up to the small Veblen ordinal; no Hardy visibility','bachmannS')]
for f,_,th,_,_ in [(a,b,x,d,e) for a,b,c,d,e in GEM for x in (c or '').split('`, `') if x]+[(a,b,c,0,0) for a,b,c in DOT+OLDG+UNK]: assert f in fs and (th is None or re.search(r'(theorem|lemma|def|abbrev|instance) (\S*\.)?'+th+r'(?!\w)',open(D+f+'.lean').read())),(f,th)
o.append(f"### 5.{sum(1 for x in range(len(SEC)) if G[x])+1} Results by Gemini, filed since 24 December, 14:47 ({len(GEM)})\n\nStatements checked by one of our sessions (N:integrate-gemini-1, -2, -3, -4, -5, -7, -8, -9); the proofs by Lean. Earlier files `Gemini*` are not listed here.\n\n"+'\n'.join(f"- **`{f}`** {ti}."+(f' `{th}`' if th else '')+f' *({r}'+(f', N:integrate-gemini-{n}' if n else '')+')*' for f,ti,th,r,n in GEM)+'\n')
NS=sum(1 for x in range(len(SEC)) if G[x]); FD=[f for f in open('lanes/main/agents-2026-12-23/integrate-dot-1/scratch/own.txt').read().split()]
o.append(f"### 5.{NS+2} Results by Dot, filed on 24 December, evening ({len(FD)} modules, {len(DOT)} end modules)\n\nStatements checked by one of our sessions (N:integrate-dot-1, where all modules stand by group); the proofs by Lean. Here only the modules that no other of them imports. Earlier files `Dot*` are not listed.\n\n"+'\n'.join(f"- **`{f}`** {ti}. `{th}`" for f,ti,th in DOT)+'\n')
# groups filed on 25 December, by hand: name, text, theorems (module, name), notes, author
GR=[('MatrixTape*, ParentMatrix', 'Bashicu matrices given by their parents, and one explicit family of tapes `rankWitness K`: all standard matrices have only finite paths of expansions iff each of these tapes has a rank; if every valid tape has a rank, no good matrix has an infinite path; the ranks have the same supremum as the seeds and lie below the cores of the additive patterns', [('MatrixTapeEnd', 'standard_end_iff_ranked'),
 ('MatrixTapeOrder', 'rankWitness_size'),
 ('MatrixTapeCore', 'rankWitness_lt_core')], 'zfc-lower-lean', 'ours'),
 ('MatrixValue, QiControl, QiUnprovable','Qi\'s f on matrices is monotone under covers; no good matrix has an infinite path of calls, without hypothesis; expansions with growing indices are bounded by f; the search for a bound of f has no certificate of the kind that a proof in Z₂ would give. The theorem on proofs in Z₂ stands outside Lean',[('MatrixValue','callsEnd'),('MatrixValue','Value.le_cover'),('QiControl','walk_le'),('QiUnprovable','no_certificate')],'zfc-total-f','ours'),
 ('RoadMatrix*', 'Calls on matrices and expansions, compared by covers (idea: hzyhhzy); the parent form is BM4; each `rankWitness K` has a rank, without hypothesis', [('RoadMatrixCovers', 'expansionsEnd_of_callsEnd'),
 ('RoadMatrixBridge', 'form_expand'),
 ('RoadMatrixTapeTypes', 'rankWitness_type')], 'zfc-matrix-bridge', 'ours'),
 ('RoadDisplay*', 'One display with n+1 points ranks all valid tapes of width at most n; what the proof really needs; long charts give displays. No display is shown to exist', [('RoadDisplayWidth', 'ranked_of_display'),
 ('RoadDisplayWeak', 'ranked_of_weak'),
 ('RoadDisplayLongChart', 'available_of_longCharts')], 'zfc-displays-lean, N:zfc-weak-displays', 'ours'),
 ('RoadIblp*', 'Tapes covered by diagrams of the iBLP system have ranks, among them D and 37 tapes with five rows: **under the hypothesis `Facts D`**, facts from an outside file that is not in this repository', [('RoadIblpRuleE', 'covered_ranked'),
 ('RoadIblpRuleE', 'rawD_ranked'),
 ('RoadIblpFive', 'five_ranked')], 'zfc-iblp-lean, N:zfc-facts', 'ours'),
 ('RoadWalls3*', 'Hard walls of order n ≥ 2: the first new wall of order 3 is a value; a least hard wall that is no value has an index in the range of φ_(ω·2). The converse for n = 3 is open', [('RoadWalls3FirstRoofValue', 'first_roof_value'),
 ('RoadWalls3SecondLimit', 'converse_iff_phi'),
 ('RoadWalls3SecondLimit', 'converse_three_iff_phi')], 'first-roof, N:integrate-dot-walls3', 'ours, on modules by Dot'),
 ('DotWalls3EpsilonRoof*', 'The exact values of hard walls whose index is an epsilon number, a fixed point of φ_r, a value of φ_ω or a fixed point of φ_(ω+r), if all earlier walls are values', [], 'integrate-dot-walls3', 'by Dot, statements checked by one of ours'),
 ('DotWalls3Transfinite*', 'Pure R₃ below L·ω, L = T·E: walls, values and a comparison by a finite reduction', [], 'integrate-dot-2-walls', 'by Dot, statements checked by one of ours'),
 ('DotWitness{ForkRecord, GeneralRecord}*', 'WITNESSES (F): under total F: the raised family for d = 8, n ≤ 64; the finite form of (F) for every tape', [], 'integrate-dot-2', 'by Dot, statements checked by one of ours'),
 ('Dot{RankD2Outer, RankRelativeMacro}*', 'RANK: certificates for further rows of D₂; whether D₂ has a rank stays open', [('DotRankD2OuterFourthRoute', 'D2_fourth_route'),
 ('DotRankRelativeMacroD2Rich', 'D2_stripes_rich')], 'integrate-dot-2', 'by Dot, statements checked by one of ours'),
 ('DotIClosureCorePredecessor*', 'CLOSURE on I, S no positive core, b a positive core with a pin from the last cut: three possibilities are left', [('DotIClosureCorePredecessorWideBarrier', 'core_predecessor_wide_barrier'),
 ('DotIClosureCorePredecessorDisplacedRoot', 'nonpin_core_long_gap')], 'integrate-gemini-9', 'by Dot, statements checked by one of ours')]
def members(p):
    r=[]
    for q in re.sub(r'(\w+)\{(.*?)\}(\*?)',lambda m:', '.join(m[1]+x.strip()+m[3] for x in m[2].split(',')),p).split(', '): r+=[f for f in fs if (f.startswith(q[:-1]) if q[-1]=='*' else f==q)]
    return r
o.append(f"### 5.{NS+3} Groups filed on 25 December ({len(GR)})\n\nOne line per group; the modules `Road*` among them stand singly above as well. A theorem is named with its module.\n\n"+'\n'.join(f"- **`{p}`** ({len(members(p))} modules, {au}) {ti}."+(' '+', '.join(f'`{m}.{x}`' for m,x in ths) if ths else '')+f' *(N:{n})*' for p,ti,ths,n,au in GR)+'\n')
o.append(f"### 5.{NS+4} Provisional and left out\n\nBy Gemini, delivered on 16 December, filed on 24 December after small repairs of proofs; only the lists of theorems were compared, no second reader, and no target uses them (N:integrate-old). The heads of the files say what is missing.\n\n"+'\n'.join(f"- **`{f}`** {ti}. `{th}`" for f,ti,th in OLDG)+"\n\nAuthor unknown, written on 24 December, filed unchanged; statements compared, proofs not read (N:check-e-wall-limit):\n\n"+'\n'.join(f"- **`{f}`** {ti}. `{th}`" for f,ti,th in UNK)+"\n\nIn `lean/`, but in no root file:\n\n- **`GeminiCrossRootOrdECallOut`** A call leads out of `OrdE`. `call_leads_out` *(row 1, N:integrate-gemini-7)* Lean needs up to 12.3 GB for this file and `tools/build.sh` stops at 6 GB, so it was checked alone (`tools/bigrun.sh`), with the three standard axioms, and has no compiled form in the build folder. Statement checked.\n"+(f"- Modules of running lanes, committed, not in the last full build: {', '.join('`'+x+'`' for x in RUN)}.\n" if RUN else ''))
txt='\n'.join(o)
print(len(miss),'modules; new',sum(f in new for f in miss),'; no title',nt,'; without a theorem',sum('`' not in l.split('**')[2] for v in G.values() for l in v),{SEC[i][0]:len(G[i]) for i in G}, len(txt))
if 'write' in sys.argv: open(MF,'w').write(txt)
else: open('/tmp/claude-1002/s/862958720427/scratchpad/mod.md','w').write(txt)

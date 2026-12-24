# texts as (file, why, old, new); checks that each old occurs exactly once, writes patched copies and the section of NOTE.md
import sys
D='/home/other/storage/projects/palace2/projects/logic-unity/'; N='lanes/main/agents-2026-12-23/'
ME='`'+N+'details-read/NOTE.md`'
T=[]
F='ROADMAP-DETAILS.md'
def r(why,old,new): T.append((F,why,old,new))
# --- missing hypotheses, too strong
r('**Too strong** (`Page.level_iff`): for one given ample δ of uncountable cofinality, and with a condition on V','that this one does not win is equivalent to the existence of V (`level_iff`).','for a given ample δ of uncountable cofinality, that this one does not win is equivalent to the existence of a V that is normal on κ for L_δ[V] and in whose filter any countably many sets have a common point (`level_iff`).')
r('**Missing hypothesis** (`absolute_of_apart`)','or if one set tells W from the others of its rank, however many (`absolute_of_apart`).','or if one set tells W from the others of its rank, however many, and one function gives this rank over all normal measures (`Canon`; such a function exists for every rank below #Ω⁺ · #Ω⁺) (`absolute_of_apart`).')
r('**Missing hypotheses** (`no_absolute_of_rank`, `gap_fails`)','It can fail above 2^#Ω (`no_absolute_of_rank`), and also for at most 2^#Ω measures if almost all segments have too many measures of the corresponding rank (`gap_fails`; whether its hypotheses can hold together is not known).','It fails for some W of a rank with more than 2^#Ω measures if any two of these lie below a common measure (`no_absolute_of_rank`), and also for at most 2^#Ω measures if all measures of the rank lie below one U, one function gives the rank, and almost all segments have too many measures of the corresponding rank, any two below a common one (`gap_fails`; whether its hypotheses can hold together is not known).')
r('**Missing hypothesis** (`sing_los`): V is normal on κ at all levels','below a regular limit cardinal θ > κ there is a δ, the limit of an increasing κ-sequence, where it holds (`sing_los`)','if V is normal on κ at all levels, then below a regular limit cardinal θ > κ there is a δ, the limit of an increasing κ-sequence, where it holds (`sing_los`)')
r('**Missing hypotheses** (`level_two_kappas`): "large" is explicit, and V, V′ are normal at larger levels, too',"For κ ≤ κ' and large δ, δ' a stage of the first structure","For κ ≤ κ' let θ = (2^|κ'|)⁺ and δ, δ' ≥ (2^θ)⁺, and let V and V' be normal also for levels L_μ[V], L_μ'[V'] with regular cardinals μ ≥ δ, μ' ≥ δ'. Then a stage of the first structure")
r('The same sentence, end: a later theorem needs less',"(`level_two_kappas`, 19.14(iii) for levels) [Lean, restated from plain definitions: `TwoOrdinals`].","(`level_two_kappas`, 19.14(iii) for levels) [Lean, restated from plain definitions: `TwoOrdinals`]; `PlainMeas.two_kappas` needs less (ONE MEASURE (a)).")
r('**Missing hypothesis** (`agree_club`): all iterates of length < θ are well-founded','For a club of stages λ < θ two iterations have the same critical point λ,','If all iterates of length below θ of both structures are well-founded, then for a club of stages λ < θ the two iterations have the same critical point λ,')
r('**Missing hypothesis** (`closed_parts`): two kinds of maps, m ≥ 1','Restriction: for a property of m points that depends only on the type of their closed superset there is one finite list','Restriction, for these maps (β + ξ, every β, and ω·ξ) and m ≥ 1: for a property of m points that depends only on the type of their closed superset there is one finite list')
r('**Missing hypothesis** (`gen_parts`)','need not be minimal in every world [hand] (`gen_parts`).','need not be minimal in every world [hand] (`gen_parts`, for every S with least copies in all worlds).')
r('**Too strong** (paper, `look-std`, Theorem 3): "necessary" is shown for lists for all m together; reader','if β, β′ ≠ 0 and both well-orders go on above the largest exponent, this is also necessary. Pairs with the same patterns with a copy are a special case [hand, no second reader, `'+N+'look-std/NOTE.md`].','if β, β′ ≠ 0 and both well-orders go on above the largest exponent, this is also necessary for common lists for all m of the model and all sets of types; for one fixed m this is not shown. Pairs with the same patterns with a copy are a special case [hand, second reader '+ME+', four small gaps, no wrong step; `'+N+'look-std/NOTE.md`].')
r('Unclear: the example starts from a normal measure (`size_needed`)','the size condition is needed, `size_needed`)','the size condition is needed: `size_needed` gives, from any normal measure, two families of functions at θ = ℵ₁ that disagree)')
r('Unclear: which of the two levels is short (`short_fails`); reader','Below κ⁺ of L[V] this fails for cofinally many lengths, already for a normal measure on all subsets of κ (`short_fails`) [Lean, not audited;','If the second level is shorter than κ⁺ of L[V], this fails for cofinally many of its lengths, already for a normal measure on all subsets of κ and V = V′ (`short_fails`) [Lean, the theorem and its own proof read by a second reader, `'+N+'close-readings/NOTE.md`, the lemmas under it not;')
# --- places of names
r('`scales_char` is not in the library','(`scales_char`, same file; from ω to ω only n ↦ a + n)','(`scales_char`, only in `audit-movers/scratch/Clo.lean`; from ω to ω only n ↦ a + n)')
# --- readers out of date
r('Reader: audit 33 has read the three; its limit','(`finite_bound`) [Lean, not audited].','(`finite_bound`) [Lean, audit 33]. That `direct` itself is primitive recursive is not proved (the test `directTest_primrec` is).')
r('Reader: audit C5, section 4','(`frl`, `fro`, `RoadCrossRootMainBenchFrlDef`, `...Sub`, `...Raw`) [Lean, not audited].','(`frl`, `fro`, `RoadCrossRootMainBenchFrlDef`, `...Sub`, `...Raw`) [Lean, audit C5].')
r('Reader: audit C2 has read both plain files (all 19 statements)','(`RoadCrossRootMainPlainMeas`, `...PlainMore`); they have no other audit.','(`RoadCrossRootMainPlainMeas`, `...PlainMore`) [Lean, audit C2: definitions and all 19 statements; `IsIteration` determines the iterate for well-orders only].')
r('Reader','[Lean, definitions read by the main thread, not audited; `'+N+'disagree-plain/NOTE.md`;','[Lean, second reader: `'+N+'audit-disagree/NOTE.md`; `'+N+'disagree-plain/NOTE.md`;')
r('Reader (statements and definitions read here)','(`exists_rank_no_function`) [Lean, not audited; `'+N+'names-absolute/NOTE.md`]','(`exists_rank_no_function`) [Lean, second reader for the statements: '+ME+'; `'+N+'names-absolute/NOTE.md`]')
r('What the hypothesis of `exists_rank_no_function` is','Under a hypothesis some rank has no function, so no measure of it has such a name','If any two normal measures lie below a common one and the ranks reach every ordinal below (2^#Ω)⁺, some rank has no function, so no measure of it has such a name')
r('Reader (statement read here)','`kmap_shift` [Lean, not audited]).','`kmap_shift` [Lean, statement read in '+ME+']).')
r('Reader (statement and definitions read here)','[Lean; the main theorem `coloured_points` read by the main thread, no other audit]','[Lean; the main theorem `coloured_points`: second reader '+ME+']')
r('Reader (statements read here)','(`zero_needed`, `self_emb`, `step_least`, `names_low`), not audited]','(`zero_needed`, `self_emb`, `step_least`, `names_low`), statements read in '+ME+']')
r('Reader (statements read here)','whose own additions are in `RoadCrossRootMainBenchNrpGen`, not audited;','whose own additions are in `RoadCrossRootMainBenchNrpGen`, statements read in '+ME+';')
r('Reader (statements and `look_core` read here)','(`Lok.lookM_true`, `Lok.lookB_true`) [Lean, no second reader, `'+N+'look-std/NOTE.md`]','(`Lok.lookM_true`, `Lok.lookB_true`) [Lean, second reader for the statements '+ME+', `'+N+'look-std/NOTE.md`]')
r('Reader: commit 3ce240e','(`Lst.leastM_true`, `Lst.leastB_true`) [Lean, no second reader, `'+N+'least-std/NOTE.md`]','(`Lst.leastM_true`, `Lst.leastB_true`) [Lean, second reader: commit 3ce240e and `lanes/main/weak-base/EXPOSITION.md`; `'+N+'least-std/NOTE.md`]')
r('Reader of `plain_fails` (statement and proof read here)','second reader for `ramsey_nor` and `ramsey_ord` `'+N+'audit-combined-21/NOTE.md`; hand for the verdict','second reader for `ramsey_nor` and `ramsey_ord` `'+N+'audit-combined-21/NOTE.md`, for `plain_fails` '+ME+'; hand for the verdict')
r('Reader of `MifStd`','`'+N+'audit-combined-9/NOTE.md`; `MifStd` not read]','`'+N+'audit-combined-9/NOTE.md`; of `MifStd` the statements `minD_true`, `any_true`, `iso_true` read in '+ME+']')
r('Why `Fos*` has no reader','(`RoadWeakBaseFos{List,Not,Scr,Can}`) [Lean, not audited]:','(`RoadWeakBaseFos{List,Not,Scr,Can}`) [Lean, not read by a second reader; for the meaning of the sentences they need not be read, `'+N+'audit-final/NOTE.md`]:')
r('The same for `For*`','(`RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not audited, `'+N+'finite-formulas/NOTE.md`]','(`RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not read by a second reader; the meaning of the sentences does not rest on them, since `rca_main` does not contain them: `'+N+'audit-final/NOTE.md`, confirmed in '+ME+'; `'+N+'finite-formulas/NOTE.md`]')
r('Two readers have seen parts','(`'+N+'finite-paper/PROOF.md`) [hand, not read by anyone yet]','(`'+N+'finite-paper/PROOF.md`) [hand, not read as a whole; sections 5 and 13 in `audit-combined-16`, section 12 in `audit-finite-2`]')
r('Reader of sequences and recursion','(`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean, not audited].','(`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean; definitions of sequences read in `audit-models`, `Lin` and `WO` in `audit-finite-2`, the statements `crt`, `exists_seq`, `rec_ex`, `rec_fun`, `ca_iff_ranges` in '+ME+'].')
r('Reader','(`break_src`; no KT(Σ)) [Lean, not audited].','(`break_src`; no KT(Σ)) [Lean, both statements read by a second reader, `'+N+'kruskal-link/NOTE.md`].')
r('Reader of `rca_main`, `nat_main` (statements read here)','`nat_main` says that on ℕ trees, embedding, canonical codes and their order are those of the library.','`nat_main` says that on ℕ trees, embedding, canonical codes and their order are those of the library [Lean, both statements read by a second reader, '+ME+'].')
F='lanes/main/stage-3/STATE.md'
r('audit 33','`finite_bound` (*not audited*)','`finite_bound` (audit 33)')
r('audit C5','`fro_not_least`, `fro_front` (*not audited*)','`fro_not_least`, `fro_front` (audit C5)')
r('read here','(`coloured_points`, *not audited*)','(`coloured_points`, second reader `details-read`)')
r('audit-movers; audit 33 for `closed_om`','`closedMovers_few`, `old_all`, `closed_om` (*not audited*)','`closedMovers_few`, `old_all` (second reader `audit-movers`), `closed_om` (found by audit 33, statement read in `details-read`)')
r('audit-combined-6','On the iterates (*not audited*): `takes_iff`','On the iterates (second reader `audit-combined-6`): `takes_iff`')
r('read here; audit-combined-6','*Not audited*: `restr_not_inv`, `gen_parts`, `add_news`, `add_no_news` (`BenchNrpGen`); reason for the closure and iteration,','Statements read in `details-read`: `restr_not_inv`, `gen_parts`, `add_news`, `add_no_news` (`BenchNrpGen`). Second reader `audit-combined-6`: reason for the closure and iteration,')
r('audit-combined-6','`enx`, the next exponent (*not audited*)','`enx`, the next exponent (second reader `audit-combined-6`)')
r('audit-combined-6','`any_ceiling`, `above_eps` (*not audited*)','`any_ceiling`, `above_eps` (second reader `audit-combined-6`)')
r('audit-combined-6','(`BysSee`, *not audited*)','(`BysSee`, second reader `audit-combined-6`)')
r('audit-combined-6','(`Ctt*`, *not audited*)','(`Ctt*`, second reader `audit-combined-6`)')
r('read here','`plain_fails` (*not audited*)','`plain_fails` (second reader `details-read`)')
r('audit C4','at ω `omega_differs` (*not audited*)','at ω `omega_differs` (audit C4)')
F='lanes/main/weak-base/EXPOSITION.md'
r('read here','*(hand, `look-std`, no second reader)*','*(hand, `look-std`; second reader `details-read`)*')
if __name__=='__main__':
    out=''; bad=0
    for f in dict.fromkeys(t[0] for t in T):
        d=open(D+f).read(); out+=f'### {f}\n\n'; k=0
        for g,w,o,n in T:
            if g!=f: continue
            k+=1; c=d.count(o)
            if c!=1: bad+=1; print('COUNT',c,f,k,o[:100])
            else: d=d.replace(o,n)
            out+=f'{k}. {w}\n   Old:\n   > {o}\n\n   New:\n   > {n}\n\n'
        open(sys.argv[1]+'/'+f.split('/')[-1]+'.patched','w').write(d); print(f,k,'texts')
    open(sys.argv[1]+'/texts.md','w').write(out); print('bad',bad)

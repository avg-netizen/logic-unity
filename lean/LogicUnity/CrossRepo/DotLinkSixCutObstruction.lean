import LogicUnity.CrossRepo.DotLinkSixCanonicalChains
import LogicUnity.CrossRepo.DotLinkSixRelativizationClosure

namespace LogicUnity.CrossRepo.DotLinkSixCutObstruction
open Classical Ordinal Cardinal OriginalProblems.Patterns
open scoped Ordinal Cardinal
open DotAnswerCoreWall (O rel2)
open RnCarlson2016Part1Sec2
open DotWilkenHeight DotLinkSixFiniteDiagram DotLinkSixDiagramCuts DotLinkSixRegularCutSupply
open DotLinkSixCanonicalChains RnChainVeblenCube
open Alexander313.Carlson (coreBound)

/-- Only the copy field is used. An arbitrary finite chain below
the ambient is copied below the cut at that same base. -/
theorem cut_copies_relative_chain {b a ρ t : O}
    (C : DiagramCut b a) (p : 0<ρ) (ρa : ρ<a) {d : ℕ}
    (tb : t<b) (T : RelativeChainTop ρ d t) :
    ∃ z<a, RelativeChainTop ρ d z := by
  obtain ⟨f,S,E,last⟩ := T
  let s : Shape (d+2) :=
    ⟨id,∅,Finset.univ,∅,Finset.univ.filter (fun ij=>ij.1 ≤ ij.2),∅⟩
  have fb (i) : f i<b :=
    ((S.monotone (nativeChain_le_last i)).trans_eq last).trans_lt tb
  have G (i) := relative_chain_positive_grid p S E i
  have v : Places ρ b b 0 s (fun _=>0) (fun _=>0) f := by
    refine ⟨S,fb,?_,?_,?_,fun i _=>(G i).1,?_,?_,?_⟩
    · intro i
      exact (fOp_zero_eq_self_iff_dvd p).2 (G i).2
    · intro i
      exact (rem_eq_zero_iff_dvd p).2 (G i).2
    · intro _ h; exact (Finset.notMem_empty _ h).elim
    · intro _ h; exact (Finset.notMem_empty _ h).elim
    · intro ij h
      exact E _ _ (Finset.mem_filter.1 h).2
    · intro _ h; exact (Finset.notMem_empty _ h).elim
  have a0 := p.trans ρa
  obtain ⟨g,M,bg,_,_,_,_,_,row,_⟩ := C.copy s ρ 0 (fun _=>0) (fun _=>0) ρa a0
    (fun _=>a0) (fun _=>a0) ⟨f,v⟩
  refine ⟨g nativeChainLast,bg _,⟨g,M,?_,rfl⟩⟩
  intro i j le
  exact row (i,j) (Finset.mem_filter.2 ⟨Finset.mem_univ _,le⟩)

theorem relative_chain_top_lt_regular_cut {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ)
    {a ρ : O} (C : DiagramCut κ.ord a) (p : 0<ρ) (ρa : ρ<a) (d : ℕ) :
    firstTop ρ d<a := by
  obtain ⟨M,mb,H⟩ := simultaneous_chain_top_bound reg unc (ρa.trans C.below)
  obtain ⟨t,tm,T⟩ := H ρ p le_rfl d
  obtain ⟨z,za,Z⟩ := cut_copies_relative_chain C p ρa (tm.trans_lt mb) T
  exact ((firstTop_spec p d).2 Z).trans_lt za

/-- The unrestricted regular-ambient cut construction cannot be
localized below the native core. No stop field or second cut is used. -/
theorem core_le_full_regular_cut {R : Rows} (hR : presents (·≤2) false R)
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ)
    {a : O} (C : DiagramCut κ.ord a) (one : 1<a) : coreBound≤a := by
  rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
  apply Ordinal.iSup_le
  intro d
  exact ((firstTop_one_eq_native hR d).symm.trans_lt
    (relative_chain_top_lt_regular_cut reg unc C zero_lt_one one d)).le

theorem no_full_regular_cut_at_native_index {R : Rows} (hR : presents (·≤2) false R)
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ) (d : ℕ) :
    ¬ DiagramCut κ.ord (nativeChainIndex (d+1)) := by
  intro C
  have one := (DotAnswerCoreWall.admissible_epsilon (terminal_data_for_native_chain hR d).1).1
  have bound := (nativeChainIndex_lt_A (d+1)).trans_le RnAnswerCoreReduction.answer_le_coreBound
  exact bound.not_ge (core_le_full_regular_cut hR reg unc C one)

theorem answer_eq_of_cofinal_successive_chain_wall_gaps
    (h : ∀ d : ℕ, ∃ m≥d, chainValue (m+2)≤nativeChainIndex (m+1)) :
    DotAnswerCoreWall.A=coreBound := by
  apply AnswerCoreChainFixed.answer_eq_coreBound_iff_chain_index.2
  intro d
  obtain ⟨m,dm,H⟩ := h d
  have mono : Monotone (fun k : ℕ=>chainValue (k+2)) :=
    (strictMono_nat_of_lt_succ HeightChainReachUpsilon.chainValue_lt_succ).monotone
  exact ⟨m+1,(mono dm).trans H⟩

/-- Only the prefix ending at the previous index need be bounded.
No bound on the whole interval below the next index is assumed. -/
theorem successive_gap_of_previous_prefix {R : Rows} (hR : presents (·≤2) false R)
    (d : ℕ) (h : ∃ M<nativeChainIndex (d+1),
      ∀ β≤nativeChainIndex d, (ω:O)^β=β →
        ∃ t, RelativeChainTop β d t ∧ relRoot β t≤M) :
    chainValue (d+2)<nativeChainIndex (d+1) := by
  let x := nativeChainIndex d
  let y := nativeChainIndex (d+1)
  obtain ⟨M,My,H⟩ := h
  have xy : x<y := AnswerCoreChainFixed.nativeChainIndex_strictMono (Nat.lt_succ_self d)
  have eps : (ω:O)^y=y := (terminal_data_for_native_chain hR d).1
  have lim := NativeMuFirstLevel.eps_limit eps ((bot_le : (0:O)≤x).trans_lt xy)
  have bound : ∀ β≤x, (ω:O)^β=β → ∀ η, (ω:O)^η=RnCarlsonRow2Recurrence.muVal R β →
      terminalCap R β η<M := by
    intro β bx ep η eq
    obtain ⟨t,T,L⟩ := H β bx ep
    exact (DotLinkSixRelativizationClosure.terminal_cap_lt_any_relative_chain_root hR
      (bx.trans_lt xy) ep eq T).trans_le L
  have v := initial_terminal_caps_envelope hR (nativeChainIndex_lt_A d) bound x le_rfl
  have yb := NativeMuFirstLevel.tower_lt_eps eps (lim.add_one_lt
    ((NativeMuFirstLevel.eps_principal eps).1 (NativeMuFirstLevel.opow_lt_eps eps (lim.add_one_lt My)) xy))
  exact (AnswerCoreChainFixed.lhVal_nativeChainIndex d).symm.trans_lt (v.trans yb)

theorem answer_eq_of_cofinal_previous_prefixes {R : Rows} (hR : presents (·≤2) false R)
    (h : ∀ d : ℕ, ∃ m≥d, ∃ M<nativeChainIndex (m+1),
      ∀ β≤nativeChainIndex m, (ω:O)^β=β →
        ∃ t, RelativeChainTop β m t ∧ relRoot β t≤M) :
    DotAnswerCoreWall.A=coreBound := by
  apply answer_eq_of_cofinal_successive_chain_wall_gaps
  intro d
  obtain ⟨m,dm,H⟩ := h d
  exact ⟨m,dm,(successive_gap_of_previous_prefix hR m H).le⟩

#print axioms cut_copies_relative_chain
#print axioms relative_chain_top_lt_regular_cut
#print axioms core_le_full_regular_cut
#print axioms no_full_regular_cut_at_native_index
#print axioms answer_eq_of_cofinal_successive_chain_wall_gaps
#print axioms successive_gap_of_previous_prefix
#print axioms answer_eq_of_cofinal_previous_prefixes
end LogicUnity.CrossRepo.DotLinkSixCutObstruction

import LogicUnity.CrossRepo.DotMeasureGuardedDepth

namespace LogicUnity.CrossRepo.DotMeasureGuardedComparison
open Classical
open Cardinal Order Set
open scoped Ordinal Cardinal
open SubtleOmega TriplesMeasureSeeds MeasureDependentMitchell
open CoiterateSmallMeasures RnKunenCoiterationFodor DotMeasureGuardedDepth
universe v
local instance (priority := high) : LT Ordinal.{0} := Ordinal.partialOrder.toLT
variable {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ]
variable {θ : Cardinal.{0}}

/-- In the actual constant finite-support semantics, a limit comparison
always agrees: a single seed above the two supports already reads both
stage-measure bits. This does not assert a theorem about true coiteration. -/
theorem stageAgreed_of_limit (hω : ℵ₀<θ) {α : Pt θ}
    (L : Order.IsSuccLimit α.1) (U : NormalMeasure Ω) (F : SmallPredFamily.{0,v} Ω)
    (V : NormalMeasure Λ) (G : SmallPredFamily.{0,v} Λ) : StageAgreed U F V G α := by
  intro x y same
  let s := x.supp∪y.supp
  have fit (z : Pt θ) (m : z∈s) : z<α :=
    (Finset.mem_union.mp m).elim (x.supp_lt z) (y.supp_lt z)
  obtain ⟨ξ,ξa,h⟩ : ∃ ξ : Pt θ, ξ<α ∧ ∀ j∈s,j<ξ := by
    by_cases ne : s.Nonempty
    · let m := s.max' ne
      have ma : m<α := fit m (Finset.max'_mem s ne)
      refine ⟨pt_succ hω m,?_,fun z hz=>(Finset.le_max' _ _ hz).trans_lt (lt_pt_succ hω m)⟩
      change Order.succ m.1<α.1
      exact L.succ_lt (show m.1 < α.1 from ma)
    · refine ⟨pt_zero hω,?_,?_⟩
      · change (0:Ordinal.{0})<α.1
        exact L.bot_lt
      ·
        intro z h
        exact (ne ⟨z,h⟩).elim
  exact (memStage_after_support U ξa x (fun j m=>h j (Finset.mem_union_left _ m))).symm.trans
    ((same ξ ξa).trans
      (memStage_after_support V ξa y (fun j m=>h j (Finset.mem_union_right _ m))))

variable {μ ν : Type} (env : μ→DepMeasureName Ω) (env' : ν→DepMeasureName Λ)

theorem not_agreed_succ_of_depth_difference (hω : ℵ₀<θ) (β : Pt θ)
    (U : NormalMeasure Ω) (V : NormalMeasure Λ) (n : ℕ)
    (d : depth n U) (e : ¬depth n V) :
    ¬StageAgreed U (family env) V (family env') (pt_succ hω β) := by
  let s : Finset (Pt θ) := {β}
  have hf : ∀ j∈s,j<pt_succ hω β := by
    intro j m
    have eq : j=β := Finset.mem_singleton.mp m
    exact eq.symm ▸ lt_pt_succ hω β
  have B : β∈s := Finset.mem_singleton_self β
  let x := atSupport env n s hf
  let y := atSupport env' n s hf
  intro h
  have same (ξ : Pt θ) (hξ : ξ<pt_succ hω β) : memStage U _ x ξ ↔ memStage V _ y ξ := by
    have ξb : ξ≤β := by
      change ξ.1 < Order.succ β.1 at hξ
      change ξ.1 ≤ β.1
      exact Order.le_of_lt_succ hξ
    exact iff_of_false (guard_not_before_support U n s hf B ξb)
      (guard_not_before_support V n s hf B ξb)
  exact e ((stageDepth V n s hf).1 ((h x y same).1 ((stageDepth U n s hf).2 d)))

theorem not_agreed_zero_of_depth_difference (hω : ℵ₀<θ)
    (U : NormalMeasure Ω) (V : NormalMeasure Λ) (n : ℕ)
    (d : depth n U) (e : ¬depth n V) :
    ¬StageAgreed U (family env) V (family env') (pt_zero hω) := by
  let α := pt_zero hω
  have hf : ∀ j∈(∅ : Finset (Pt θ)), j<α := by simp
  let x := atSupport env n ∅ hf
  let y := atSupport env' n ∅ hf
  intro h
  have same (ξ : Pt θ) (lt : ξ<α) : memStage U _ x ξ ↔ memStage V _ y ξ := by
    change ξ.1<(0:Ordinal.{0}) at lt
    exact (not_lt_of_ge bot_le lt).elim
  exact e ((stageDepth V n ∅ hf).1 ((h x y same).1 ((stageDepth U n ∅ hf).2 d)))

/-- If a canonical finite-depth atom distinguishes the two measures, the
guarded grammar agrees exactly at nonzero limit stages. In particular,
every successor stage witnesses a real disagreement with a nonempty,
pointwise active support. -/
theorem agreement_iff_limit (hω : ℵ₀<θ) (U : NormalMeasure Ω) (V : NormalMeasure Λ)
    (n : ℕ) (d : depth n U) (e : ¬depth n V) (α : Pt θ) :
    StageAgreed U (family env) V (family env') α ↔ Order.IsSuccLimit α.1 := by
  refine ⟨?_,fun L=>stageAgreed_of_limit hω L _ _ _ _⟩
  intro h
  rcases Ordinal.zero_or_succ_or_isSuccLimit α.1 with zero|⟨β,eq⟩|lim
  · have E : α=pt_zero hω := Subtype.ext zero
    exact (not_agreed_zero_of_depth_difference env env' hω U V n d e (E ▸ h)).elim
  · have βθ : β<θ.ord := (Order.lt_succ β).trans (eq.trans_lt α.2)
    let b : Pt θ := ⟨β,βθ⟩
    have E : α=pt_succ hω b := Subtype.ext eq.symm
    exact (not_agreed_succ_of_depth_difference env env' hω b U V n d e (E ▸ h)).elim
  · exact lim

noncomputable def omegaStage (hω : ℵ₀<θ) : Pt θ :=
  ⟨ω,Cardinal.omega0_lt_ord.2 hω⟩

/-- Automatic agreement at ω requires neither regularity of θ nor any
cardinality restriction on predicate codes in this implementation. -/
theorem agrees_omega_without_smallness (hω : ℵ₀<θ)
    (U : NormalMeasure Ω) (F : SmallPredFamily.{0,v} Ω)
    (V : NormalMeasure Λ) (G : SmallPredFamily.{0,v} Λ) :
    StageAgreed U F V G (omegaStage hω) :=
  stageAgreed_of_limit hω Ordinal.isSuccLimit_omega0 U F V G

theorem first_agreement_omega (hω : ℵ₀<θ) (U : NormalMeasure Ω) (V : NormalMeasure Λ)
    (n : ℕ) (d : depth n U) (e : ¬depth n V) :
    IsLeast {α : Pt θ | StageAgreed U (family env) V (family env') α} (omegaStage hω) := by
  refine ⟨stageAgreed_of_limit hω Ordinal.isSuccLimit_omega0 _ _ _ _,?_⟩
  intro α H
  have L := (agreement_iff_limit env env' hω U V n d e α).1 H
  change ω≤α.1
  by_contra! h
  obtain ⟨k,eq⟩ := Ordinal.lt_omega0.1 h
  exact (Ordinal.natCast_lt_of_isSuccLimit L k).not_ge eq.le

/-- If the lower member has exact finite depth, the named pair needs no
post-hoc separating subset. The first agreement of this model is already
the first limit with room above all finite supports. -/
theorem mitchell_pair_first_agreement {Ω : Type v} [LinearOrder Ω]
    (hω : ℵ₀<θ) {W U : NormalMeasure Ω} (w : MitchellLT W U)
    (n : ℕ) (yes : depth n W) (no : ¬depth (n+1) W)
    (env : Unit→DepMeasureName Ω) :
    IsLeast {α : Pt θ | StageAgreed U (family env) W (family env) α} (omegaStage hω) :=
  first_agreement_omega env env hω U W (n+1) ⟨W,w,yes⟩ no

#print axioms mitchell_pair_first_agreement
#print axioms agrees_omega_without_smallness
#print axioms stageAgreed_of_limit
#print axioms agreement_iff_limit
#print axioms first_agreement_omega
end LogicUnity.CrossRepo.DotMeasureGuardedComparison

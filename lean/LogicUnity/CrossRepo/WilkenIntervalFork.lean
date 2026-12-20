import LogicUnity.CrossRepo.WilkenIntervalFinite
import LogicUnity.CrossRepo.WilkenBridgeTransfiniteLastExpNativeWalls

/-!
# A transfinite index for finite fork patterns
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000

/-- The row-two endpoint b is allowed to precede y. The earlier
configurations below b all have the same source c. -/
def Branch (R : Rows) (γ : O) (F : Shape) : Prop :=
  Ex R F ∧ (∀ ⦃c y⦄, F c y → c ≤ y) ∧
    ∀ ⦃c y⦄, F c y → 0 < γ → ∃ b, c < b ∧ b ≤ y ∧ R 2 c b ∧ R 1 c y ∧
      ∀ δ, δ < γ → ∃ z < b, ∃ G : Shape, Branch R δ G ∧ G c z
termination_by γ
decreasing_by assumption

def Below (R : Rows) (c b γ : O) :=
  ∃ z < b, ∃ G : Shape, Branch R γ G ∧ G c z

variable {R : Rows} {F G Q : Shape} {γ δ c y b z : O}

theorem branch_intro (E : Ex R F) (B : ∀ ⦃c y⦄, F c y → c ≤ y)
    (D : ∀ ⦃c y⦄, F c y → 0 < γ → ∃ b, c < b ∧ b ≤ y ∧ R 2 c b ∧ R 1 c y ∧
      ∀ δ < γ, Below R c b δ) : Branch R γ F := by
  rw [Branch]
  exact ⟨E,B,D⟩

theorem Branch.ex (H : Branch R γ F) : Ex R F := by
  rw [Branch] at H
  exact H.1

theorem Branch.bound (H : Branch R γ F) (p : F c y) : c ≤ y := by
  rw [Branch] at H
  exact H.2.1 p

theorem Branch.top (H : Branch R γ F) (p : F c y) (g : 0 < γ) :
    ∃ b, c < b ∧ b ≤ y ∧ R 2 c b ∧ R 1 c y ∧ ∀ δ < γ, Below R c b δ := by
  rw [Branch] at H
  exact H.2.2 p g

theorem Branch.weaken (H : Branch R γ F) (l : δ ≤ γ) : Branch R δ F := by
  refine branch_intro H.ex (fun _ _ p => H.bound p) ?_
  intro c y p g
  obtain ⟨b,h,i,r,s,D⟩ := H.top p (g.trans_le l)
  exact ⟨_,h,i,r,s,fun _ j => D _ (j.trans_le l)⟩

theorem Below.weaken (H : Below R c b γ) (l : δ ≤ γ) : Below R c b δ := by
  obtain ⟨a,h,G,S,q⟩ := H
  exact ⟨a,h,G,S.weaken l,q⟩

theorem empty_branch (R : Rows) : Branch R 0 Flat :=
  branch_intro Ex.le (fun _ _ p => p) (fun _ _ _ h => (lt_irrefl _ h).elim)

/-- Place F before the next row-two endpoint and a pattern Q
under a row-one edge beginning at that endpoint. -/
def grow (R : Rows) (F Q : Shape) : Shape :=
  fun c y => (∃ b, (joinPat F Tick c b ∧ R 2 c b) ∧ (Q b y ∧ R 1 b y)) ∧ R 1 c y

theorem grow_ex (H : Branch R γ F) (T : Tall R z Q) : Ex R (grow R F Q) :=
  (((H.ex.comp Ex.lt (fun _ _ h => h.le)).guard (by decide)).comp
    (T.ex.guard (by decide)) (fun _ _ q => T.bound q.1)).guard (by decide)

theorem grow_le (H : Branch R γ F) (T : Tall R z Q) (p : grow R F Q c y) : c ≤ y := by
  obtain ⟨⟨b,⟨⟨_,f,l⟩,_⟩,q,_⟩,_⟩ := p
  exact ((H.bound f).trans l.le).trans (T.bound q)

theorem portable_grow (hR : presents (· ≤ 2) false R) (H : Branch R γ F)
    (T : Tall R z Q) (A : Portable R F) (B : Portable R Q) : Portable R (grow R F Q) := by
  rintro c y ⟨⟨b,⟨⟨u,f,l⟩,r⟩,q,s⟩,w⟩ d J
  have L := (H.bound f).trans_lt l
  have p := (strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) L r).bot_lt
  have U := T.bound q
  exact ⟨⟨_,⟨⟨_,A f (J.cut (l.le.trans U)),(add_lt_add_iff_left d).2 l⟩,
    (J p L.le U).2 r⟩,B q J,(J (p.trans L) U le_rfl).1 s⟩,
    (J p (L.le.trans U) le_rfl).1 w⟩

#print axioms Branch.weaken
#print axioms grow_ex
#print axioms portable_grow

end
end LogicUnity.CrossRepo.WilkenInterval

import LogicUnity.CrossRepo.JointPinsClosureObstruction

/-!
# Roofs which can be sent down to the limiting start

For this lifting argument a point need not be the first
infinite limit. It suffices that every proper upper input
forces the row to be the identity and that no intermediate
point reaches the roof.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F : Finset Ω} {f : Ω → Ω}

structure LiftableRoof (d a : Ω) : Prop where
  lt : d < a
  proper : ∀ n (x y : ℕ → Ω), E n x y → y n = a →
    ∀ i < n, d ≤ y i → ∀ j ≤ n, x j = y j
  zero : ∀ z, d < z → z < a → ¬Reach z a

theorem RestartObstruction.liftable (U : RestartObstruction q d t S)
    (A : StrongCut d b) (h : b ≤ t) (w : b ⋖ a) (N : ¬AnyMotion (o) d b) :
    LiftableRoof d a := by
  have l := U.high hreg A h
  have k := le_of_not_gt (w.2 l)
  refine ⟨A.1.trans_lt w.lt,?_,fun z g v R =>
    w.lt.not_ge (A.level.blocks (R.param g) (w.le_of_lt v))⟩
  intro n x y e Y i j g
  have D := (U.limit.reach hreg U.lt.le).2
  have B := U.limit.rigid hreg U.lt U.base.bound
  have H (s) (m : s < n) := (e.shape.right _ _ m le_rfl).trans_eq Y
  have V (s) (m : s < n) (r : d ≤ y s) : d ≤ x s := by
    rcases (e.shape.le _ m.le).eq_or_lt with z|z
    · exact r.trans_eq z.symm
    exact incoming_floor hreg B (D.lower r ((H _ m).le.trans k))
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) m (e.shape.right _ _ m le_rfl) z)
  have G := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    (D.lower (V _ j g) ((e.shape.le _ j.le).trans ((H _ j).le.trans k)))
  have M := (G.dichotomy hreg B).resolve_right (by
    rintro ⟨s,R⟩
    rw [Y] at s
    have z := le_antisymm (w.le_of_lt s.lt) (s.le_of_lt w.lt)
    exact N ⟨_,z ▸ R⟩)
  have l' := w.lt.trans_eq Y.symm
  intro r m
  rcases m.eq_or_lt with rfl|m
  · have d' := (V _ j g).trans (e.shape.left _ _ j le_rfl).le
    rcases (e.shape.le _ le_rfl).eq_or_lt with l|l
    · exact l
    exact A.pin e l' M le_rfl d' (w.le_of_lt (l.trans_eq Y))
  rcases lt_or_ge (y r) d with z|z
  · have r' : r < i := by
      by_contra! u
      rcases u.eq_or_lt with rfl|u
      exacts [z.not_ge g,z.not_ge (g.trans (e.shape.right _ _ u m.le).le)]
    exact U.limit.prior e (Y.trans_lt (k.trans_lt U.base.bound)) j g
      ((H _ j).le.trans k) r' z
  exact A.pin e l' M m.le (V _ m z) ((e.shape.le _ m.le).trans (w.le_of_lt (H _ m)))

variable {δ : Ω}

include hreg in
theorem LiftableRoof.keep (L : LiftableRoof d a) (U : RegionLimit q d t δ)
    (v : a ≤ t) (e : E n x y) (m : On F n x y)
    (O : OrderOn F f) (K : ∀ z ∈ F, z < d → f z = z)
    (D : d ∈ F) (P : f a = d) (R : Reach (f d) d) (Y : y n = a) :
    E n (f ∘ x) (f ∘ y) := by
  have M := image_shape e.shape O m
  by_cases B : ∃ i < n, d ≤ y i
  · obtain ⟨i,j,s⟩ := B
    have Z := L.proper _ _ _ e Y _ j s
    exact (E.refl M.left).congr (fun _ _ => rfl) (fun _ u => congrArg f (Z _ u))
  push Not at B
  have A : a ∈ F := Y ▸ (m _ le_rfl).2
  have W := (O _ D _ A L.lt).trans_eq P
  have X := (e.shape.le _ le_rfl).trans_eq Y
  have E' := (congrArg f Y).trans P
  have px (i) (j : i < n) := K _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (B _ j))
  have py (i) (j : i < n) := K _ (m _ j.le).2 (B _ j)
  have C' (i) (j : i < n) : y i < f d :=
    (py _ j).symm.trans_lt (O _ (m _ j.le).2 _ D (B _ j))
  rcases lt_or_ge (x n) d with l|l
  · have Z := e.weaken le_rfl l.le (L.lt.le.trans_eq Y.symm) B (.inr rfl)
    rw [Function.update_eq_self] at Z
    refine Z.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · exact (K _ (m _ le_rfl).1 l).symm
    · exact (px _ j).symm
    · exact (Function.update_self ..).trans E'.symm
    exact (Function.update_of_ne j.ne _ _).trans (py _ j).symm
  rcases Nat.eq_zero_or_pos n with rfl|j
  · have Z : Reach (f (x 0)) (f (y 0)) := by
      rw [E']
      rcases X.eq_or_lt with z|z
      · rw [z,P]; exact JointPinsCoreHardWalls.reach_refl _
      rcases l.eq_or_lt with u|u
      · rwa [←u]
      have V : Reach (x 0) (y 0) :=
        e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
      exact (L.zero _ u z (Y ▸ V)).elim
    exact Z.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
  have G : f d ≤ f (x n) := l.eq_or_lt.elim
    (fun z => (congrArg f z).le) (fun t => (O _ D _ (m _ le_rfl).1 t).le)
  have V : Reach (f d) (y n) := Y.symm ▸ JointPinsCoreHardWalls.reach_trans R
    ((U.reach hreg (L.lt.le.trans v)).2.lower L.lt.le v)
  have Z := shorten_terminal e j V (W.le.trans l) C' G (M.le _ le_rfl)
    (E'.le.trans (L.lt.le.trans_eq Y.symm))
  refine E.congr Z ?_ ?_ <;> intro i z <;> rcases z.eq_or_lt with rfl|z
  · simp
  · exact (Function.update_of_ne z.ne _ _).trans (px _ z).symm
  · simp
  exact (Function.update_of_ne z.ne _ _).trans (py _ z).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LiftableRoof.keep


import LogicUnity.CrossRepo.JointPinsClosureOpenInput

/-!
# An immediate moving input has fixed earlier coordinates

Under terminal lift at q, the incoming row at the successor restricts
to a row fixing q. Its fixed anchor excludes every earlier movement.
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


open JointPinsSuccInsertInduction (CanSlideUp)
variable {i : ℕ} {r : Ω}

theorem TerminalLift.input_restrict (L : TerminalLift q p) (u : q ⋖ p)
    (e : E n x y) (j : i < n) (X : x i = q) (Y : y i = p)
    (w : y i ⋖ y n) (D : ∀ k < i, y k < q) :
    E n (Function.update x n p) (Function.update (Function.update y i q) n p) := by
  classical
  have I (k) (h : k < n) : k ≤ i := le_of_not_gt fun v =>
    w.2 (e.shape.right _ _ v h.le) (e.shape.right _ _ h le_rfl)
  have U (k) (h : k < n) : x k < p := by
    rcases (I _ h).eq_or_lt with rfl|t
    · exact X.trans_lt u.lt
    exact (e.shape.le _ h.le).trans_lt ((D _ t).trans u.lt)
  have V (k) (h : k < n) : Function.update y i q k < p := by
    rcases (I _ h).eq_or_lt with rfl|t
    · simpa using u.lt
    exact (Function.update_of_ne t.ne q y).trans_lt ((D _ t).trans u.lt)
  have W := Y.symm.trans_lt w.lt
  have B := (le_of_not_gt (u.2 (X.symm.trans_lt (e.shape.left _ _ j le_rfl))))
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left B U,update_inc
    (update_inc e.shape.right (u.le.trans_eq Y.symm) D)
    (W.le.trans_eq (Function.update_of_ne j.ne' _ _).symm) V,?_⟩,?_⟩
  · intro k h
    rcases h.eq_or_lt with rfl|h
    · simp
    rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
    rcases (I _ h).eq_or_lt with rfl|t
    · simp [X]
    rw [Function.update_of_ne t.ne]
    exact e.shape.le _ h.le
  intro F low
  rw [Function.update_self] at low
  let g := Function.update id q p
  have Z : g q = p := Function.update_self ..
  have H (z) (h : z < q) : g z = z := Function.update_of_ne h.ne _ _
  have T (z) (m : z ∈ F) := u.le_of_lt (low z m)
  let G := insert p (F.image g)
  have P : p ∈ G := Finset.mem_insert_self _ _
  have M (z) (m : z ∈ F) : g z ∈ G := Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ m)
  obtain ⟨f,R⟩ := e.respond G (by
    intro z h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact W
    obtain ⟨v,m,rfl⟩ := Finset.mem_image.mp h
    rcases (T _ m).eq_or_lt with rfl|t
    · exact Z.trans_lt W
    exact (H _ t).trans_lt (t.trans (u.lt.trans W)))
  have A := (congrArg f Y.symm).trans ((R.pin _ j.le (Y.symm ▸ P)).trans X)
  refine ⟨f ∘ g,fun _ m _ l h =>
    R.mono _ (M _ m) _ (M _ l) (OrderOn.top (f:=id) (fun _ _ _ _ b => b) T u.le _ m _ l h),
    ?_,?_,?_,?_⟩
  · intro z m h
    have k := Nat.zero_lt_of_lt j
    rw [Function.update_of_ne k.ne] at h
    have d := h.trans_le (show x 0 ≤ q from
      (Nat.zero_le i).eq_or_lt.elim (fun t => ((congrArg x t).trans X).le)
      (fun t => ((e.shape.left _ _ t j.le).trans_eq X).le))
    exact (congrArg f (H _ d)).trans (R.fix _ ((H _ d) ▸ M _ m) h)
  · intro k h m
    have t := h.lt_of_ne fun v => by subst k; rw [Function.update_self] at m; exact lt_irrefl _ (low _ m)
    rw [Function.update_of_ne t.ne] at m ⊢
    rw [Function.update_of_ne t.ne]
    rcases (I _ t).eq_or_lt with rfl|s
    · simpa [Z,X] using A
    rw [Function.update_of_ne s.ne] at m ⊢
    have l := H _ (D _ s)
    exact (congrArg f l).trans (R.pin _ h (l ▸ M _ m))
  · intro z m
    rw [Function.update_self]
    rcases (T _ m).eq_or_lt with rfl|t
    · exact ((congrArg f Z).trans A).trans_lt u.lt
    exact (R.mono _ (M _ m) _ P ((H _ t).trans_lt (t.trans u.lt))).trans
      (A.trans_lt u.lt)
  exact fun _ _ _ d b => R.keep _ _ _ (L _ _ _ d (T _ (b _ le_rfl).2))
    (fun _ h => ⟨M _ (b _ h).1,M _ (b _ h).2⟩)

include hreg in
theorem TerminalLift.no_prior (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q)
    (e : E n x y) (j : i < n) (Y : y i = p) (h : x i < y i) :
    ∀ k < i, x k = y k := by
  obtain ⟨X,w,D⟩ := L.input_row hreg u I e j Y h
  intro k t
  have G := slide_before A u (L.input_restrict u e j X Y w D) t j
    (by simp [j.ne,X]) (by simp [j.ne])
  simpa [(t.trans j).ne,t.ne] using G

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.no_prior

import LogicUnity.CrossRepo.JointPinsClosureReplaceImmediate

/-!
# Paired output substitutions at a sliding successor

At an immediate roof, a moved output p can be replaced
by its rigid predecessor q. The reverse substitution is
available when raising a terminal q to p preserves rows.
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

def TerminalLift (q p : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → y n ≤ q →
    E n (Function.update id q p ∘ x) (Function.update id q p ∘ y)

include hreg in
theorem immediate_drop (A : CanSlideUp a p) (u : q ⋖ p)
    (I : InputRigid (o) q) (e : E n x y) (j : i < n)
    (w : y i ⋖ y n) (X : x i = p) (s : p < y i) :
    0 < i ∧ E n (Function.update x i q) y := by
  classical
  have C' := prior_compress hreg e j (X.trans_lt s) I (X.symm ▸ u)
  have l := u.lt.trans s
  have J : 0 < i := by
    by_contra! k
    obtain rfl := Nat.eq_zero_of_le_zero k
    obtain ⟨F,f,H,B,V⟩ := C' {q} (by simpa using l.trans w.lt)
    have m := Finset.mem_singleton_self q
    exact (V _ m l).ne (H.fix _ (B m) (u.lt.trans_eq X.symm))
  refine ⟨J,replace_immediate e j J w
    (u.lt.trans (X.symm.trans_lt (e.shape.left _ _ j le_rfl))) l.le ?_ ?_⟩
  · intro r k
    have b := e.shape.right _ _ k j.le
    obtain ⟨F,f,H,B,V⟩ := C' {y r} (by simpa using b.trans w.lt)
    have m := Finset.mem_singleton_self (y r)
    exact (H.pin _ (k.trans j).le (B m)).symm.trans_lt (V _ m b)
  intro F low
  obtain ⟨B,f,H,Z,L⟩ := C' (insert (y i) F)
    (fun _ m => (Finset.mem_insert.mp m).elim (fun r => r.trans_lt w.lt) (low _))
  have Y : F ⊆ B := fun _ m => Z (Finset.mem_insert_of_mem m)
  have P : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have R := P.restrict Y
  have G (z) (m : z ∈ F) := L z (Finset.mem_insert_of_mem m)
  refine ⟨f,⟨R.mono,R.fix,fun _ k m => H.pin _ k (Y m),R.bound,R.keep⟩,G,?_⟩
  intro n x y E' m
  exact slide_top A u E' m R (fun _ k => w.le_of_lt (low _ k)) G
    ((H.pin _ j.le (Z (Finset.mem_insert_self _ _))).trans X)

theorem TerminalLift.raise (L : TerminalLift q p) (u : q ⋖ p)
    (e : E n x y) (j : i < n) (k : 0 < i) (w : y i ⋖ y n)
    (X : x i = q) (v : p < x n) (s : p ≤ y i) :
    E n (Function.update x i p) y := by
  classical
  refine replace_immediate e j k w v s
    (fun _ b => (e.shape.left _ _ b j.le).trans (X.trans_lt u.lt)) ?_
  intro F low
  let B := insert (y i) F
  have Y : y i ∈ B := Finset.mem_insert_self _ _
  have Z : F ⊆ B := Finset.subset_insert _ _
  obtain ⟨f,H⟩ := e.respond B
    (fun _ m => (Finset.mem_insert.mp m).elim (fun r => r.trans_lt w.lt) (low _))
  have P : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have R := P.restrict Z
  have fY := (H.pin _ j.le Y).trans X
  have G (z) (m : z ∈ F) (b : z < y i) := (H.mono _ (Z m) _ Y b).trans_eq fY
  refine ⟨f,⟨R.mono,R.fix,fun _ k m => H.pin _ k (Z m),R.bound,R.keep⟩,
    fun _ m b => (G _ m b).trans u.lt,?_⟩
  have U (z) (m : z ∈ F) :
      Function.update id q p (f z) = Function.update f (y i) p z := by
    rcases (w.le_of_lt (low _ m)).eq_or_lt with rfl|b
    · rw [fY,Function.update_self,Function.update_self]
    rw [Function.update_of_ne b.ne,Function.update_of_ne (G _ m b).ne]
    rfl
  intro m a b E' z
  have l : f (b m) ≤ q := (w.le_of_lt (low _ (z _ le_rfl).2)).eq_or_lt.elim
    (fun h => ((congrArg f h).trans fY).le) (fun h => (G _ (z _ le_rfl).2 h).le)
  exact (L _ _ _ (R.keep _ _ _ E' z) l).congr
    (fun _ h => U _ (z _ h).1) (fun _ h => U _ (z _ h).2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.immediate_drop
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.raise

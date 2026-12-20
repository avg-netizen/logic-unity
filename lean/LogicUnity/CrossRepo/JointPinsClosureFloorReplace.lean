import LogicUnity.CrossRepo.JointPinsClosureFloorRigidity

/-!
# Replacing the output of a finite proper movement

Compressed responses allow direct replacement by the base.
The inverse replacement uses only terminal lift from the base to
the desired finite value.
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


variable {i : ℕ}

theorem FiniteLayer.replace (U : FiniteLayer q (x i)) (d : q < x i)
    (e : E n x y) (j : i < n) (w : y i ⋖ y n)
    (C' : Compresses (Response n x y E E) (y n) q (y i)) :
    0 < i ∧ E n (Function.update x i q) y := by
  classical
  have l := d.trans_le (e.shape.le _ j.le)
  have J : 0 < i := by
    by_contra! k
    obtain rfl := Nat.eq_zero_of_le_zero k
    obtain ⟨F,f,H,B,V⟩ := C' {q} (by simpa using l.trans w.lt)
    have m := Finset.mem_singleton_self q
    exact (V _ m l).ne (H.fix _ (B m) d)
  refine ⟨J,replace_immediate e j J w
    (d.trans (e.shape.left _ _ j le_rfl)) l.le ?_ ?_⟩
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
  exact U.top E' m R (fun _ k => w.le_of_lt (low _ k)) G
    (H.pin _ j.le (Z (Finset.mem_insert_self _ _)))

include hreg in
theorem FiniteFloor.lower (D : FiniteFloor (o) q) (U : FiniteLayer q (x i))
    (e : E n x y) (j : i < n) (g : x i < y i) :
    E n (Function.update x i q) y := by
  rcases U.le.eq_or_lt with r|d
  · rw [r,Function.update_eq_self]
    exact e
  obtain ⟨w,_,V,_⟩ := D.moving hreg U e j g
  exact (U.replace d e j w V).2

theorem TerminalLift.raise_to (L : TerminalLift q p) (u : q < p)
    (e : E n x y) (j : i < n) (k : 0 < i) (w : y i ⋖ y n)
    (X : x i = q) (v : p < x n) (s : p ≤ y i) :
    E n (Function.update x i p) y := by
  classical
  refine replace_immediate e j k w v s
    (fun _ b => (e.shape.left _ _ b j.le).trans (X.trans_lt u)) ?_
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
    fun _ m b => (G _ m b).trans u,?_⟩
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

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteFloor.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.raise_to

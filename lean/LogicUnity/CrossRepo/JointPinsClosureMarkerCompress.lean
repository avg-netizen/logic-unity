import LogicUnity.CrossRepo.JointPinsClosureMarkerBound

/-!
# Compression below a last moving input

If the cut itself is unforced then every earlier point than the
marked input is unforced. Thus any finite set strictly below that
input can be copied entirely below the cut. The range bound on the
test makes this conclusion apply to arbitrary-width rows.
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


variable {G : Finset Ω → (Ω → Ω) → Prop} {w : Ω} {i : ℕ}

include hreg in
theorem MarkerSystem.before (D : MarkerSystem G a c d p b t)
    (I : InputRigid (o) p) (N : ¬Marked G a p p)
    (k : p ≤ w) (j : w < b) : ¬Marked G a p w := by
  intro K
  obtain ⟨v,⟨l,M⟩,U⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p ≤ v ∧ Marked G a p v} ⟨w,k,K⟩
  have h := (le_of_not_gt (U _ ⟨k,K⟩)).trans_lt j
  have g := l.lt_of_ne fun e => N (e.symm ▸ M)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder v
  have B := D.rise g h.le M (fun _ z x y => U _ ⟨z,y⟩ x) s
  exact N (D.lower hreg I g h.le M B ((le_of_not_gt (s.2 h)).trans_lt D.high))

def Compresses (G : Finset Ω → (Ω → Ω) → Prop) (a p b : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < a) →
    ∃ B f, G B f ∧ F ⊆ B ∧ ∀ z ∈ F, z < b → f z < p

include hreg in
theorem MarkerSystem.compress (D : MarkerSystem G a c d p b t)
    (I : InputRigid (o) p) (N : ¬Marked G a p p) (j : p < b) :
    Compresses G a p b := by
  classical
  intro F L
  let A := insert p (F.filter (· < b))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' m
  have k : p ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have l : z < b := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt j) (fun e => (Finset.mem_filter.mp e).2)
  have H := D.before hreg I N k l
  unfold Marked at H
  push Not at H
  obtain ⟨B,f,Y,Z,U⟩ := H (insert z F) (by
    intro r h
    exact (Finset.mem_insert.mp h).elim (fun e => e.trans_lt (l.trans D.high)) (L r))
  have V : F ⊆ B := fun _ m => Z (Finset.mem_insert_of_mem m)
  refine ⟨B,f,Y,V,?_⟩
  intro u h j
  have t : u ≤ z := A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,j⟩))
  rcases t.eq_or_lt with e|e
  · exact (congrArg f e).trans_lt U
  exact ((D.copy _ _ Y).mono _ (V h) _ (Z (Finset.mem_insert_self _ _)) e).trans U

theorem row_system (e : E n x y) (j : i < n) (nz : o < q)
    (R : Reach q (x i)) :
    MarkerSystem (Response n x y E E) (y n) (x n) (o) q (y i) (x i) := by
  classical
  have h : q ≤ x i := R.shape.le 0 le_rfl
  have k := e.shape.right _ _ j le_rfl
  refine ⟨nz,h.trans (e.shape.le _ j.le),k,R,?_,fun _ _ H => response_bot hreg e H,
    fun _ _ H v => (H.pin _ j.le v).le,{y i},?_,?_⟩
  · intro B f H
    exact ⟨H.mono,fun z _ l => (no_bottom hreg z l).elim,H.bound,H.keep⟩
  · simpa using k
  intro B f H Z
  exact h.trans_eq (H.pin _ j.le (Z (Finset.mem_singleton_self _))).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MarkerSystem.compress

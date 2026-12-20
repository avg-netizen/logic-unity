import LogicUnity.CrossRepo.JointPinsClosureOpenPrior

/-!
# Compressed rows into the open successor

Whenever responses compress all earlier positions below q and
land a proper pin at p, its input is the very last point. If its
roof were higher, a supported q-motion would move at p from below q.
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
variable {i : ℕ}

include hreg in
theorem TerminalLift.compress_immediate (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q)
    (e : E n x y) (j : i < n) (X : x i = p)
    (V : Compresses (Response n x y E E) (y n) q (y i)) : y i ⋖ y n := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,s⟩ := exists_covBy_of_noMaxOrder (y i)
  have M := compress_motion hreg A u e j X s V
  have Y := e.shape.right _ _ j le_rfl
  have H := le_of_not_gt (s.2 Y)
  suffices c = y n by rwa [←this]
  refine H.eq_or_lt.resolve_right ?_
  intro h
  let F : Finset Ω := {o,q,y i,c}
  have O : o ∈ F := by simp [F]
  have Q : q ∈ F := by simp [F]
  have T : y i ∈ F := by simp [F]
  have R : c ∈ F := by simp [F]
  obtain ⟨B,f,P,Z,K⟩ := V F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans Y),M.1.trans Y,Y,h])
  have W : PosCopy (x n) (x 0) B f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have D := M.map W (Z O) (Z Q) (Z T) (Z R)
  rw [response_bot hreg e P (Z O),P.pin _ j.le (Z T),X] at D
  exact (K _ Q M.1).ne (L.input hreg u I D)

include hreg in
theorem TerminalLift.output_row (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q)
    (e : E n x y) (j : i < n) (X : x i = p) (h : x i < y i) :
    y i ⋖ y n ∧ 0 < i ∧ E n (Function.update x i q) y ∧ ∀ k ≤ n, y k ≠ p := by
  have w := L.compress_immediate hreg u A I e j X
    (prior_compress hreg e j h I (X.symm ▸ u))
  obtain ⟨s,R⟩ := immediate_drop hreg A u I e j w X (X.symm.trans_lt h)
  refine ⟨w,s,R,?_⟩
  intro k t v
  have g : k < i := lt_of_not_ge fun m =>
    h.not_ge ((m.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun l => (e.shape.right _ _ l t).le)).trans_eq (v.trans X.symm))
  have lt := e.shape.left _ _ g j.le
  have d := (L.input_row hreg u I e (g.trans j) v (lt.trans_eq (X.trans v.symm))).2.1
  exact d.2 (e.shape.right _ _ g j.le) w.lt

theorem compressed_drop (A : CanSlideUp a p) (u : q ⋖ p)
    (e : E n x y) (j : i < n) (w : y i ⋖ y n) (X : x i = p)
    (C' : Compresses (Response n x y E E) (y n) q (y i)) :
    0 < i ∧ E n (Function.update x i q) y := by
  classical
  have l := u.lt.trans_le (X.ge.trans (e.shape.le _ j.le))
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

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.output_row
#print axioms LogicUnity.CrossRepo.JointPinsClosure.compressed_drop

import LogicUnity.CrossRepo.JointPinsClosureSlideAnchor

/-!
# A terminal source one step above a rigid point

Compression here needs no reach hypothesis. Every response image
is already at or below the rigid predecessor. A forced top image
must therefore equal that predecessor.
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


open JointPinsFiniteGapRigidity
open JointPinsSuccInsertInduction (insertAt)

include hreg in
theorem next_marker_system (e : E n x y) (k : x n < y n)
    (w : q ⋖ x n)
    (l : q ≤ b) (u : b < y n) (M : Marked (Response n x y E E) (y n) q b) :
    MarkerSystem (Response n x y E E) (y n) (x n) (o) q b q := by
  have nz := (botElem_le hreg q).lt_of_ne fun z =>
    finite_end_unmarked e k (iterSucc_one.mpr w) ⟨∅,by simp,fun _ _ _ _ => z.ge.trans (botElem_le hreg _)⟩
  exact ⟨nz,l,u,JointPinsCoreHardWalls.reach_refl _,fun _ _ H =>
    ⟨H.mono,fun z _ l => (no_bottom hreg z l).elim,H.bound,H.keep⟩,
    fun _ _ H => response_bot hreg e H,fun _ _ H j => w.le_of_lt (H.bound _ j),M⟩

include hreg in
theorem next_compress (e : E n x y) (k : x n < y n)
    (I : InputRigid (o) q) (w : q ⋖ x n) :
    Compresses (Response n x y E E) (y n) q (y n) ∨
    ∃ b, b ⋖ y n ∧ Marked (Response n x y E E) (y n) q b ∧
      Compresses (Response n x y E E) (y n) q b ∧ Motion (o) (y n) q b := by
  classical
  by_cases J : ∃ b, q ≤ b ∧ b < y n ∧ Marked (Response n x y E E) (y n) q b
  · obtain ⟨b,l,u,M⟩ := J
    have D := next_marker_system hreg e k w l u M
    have N := finite_end_unmarked e k (iterSucc_one.mpr w)
    obtain ⟨w,V⟩ := (D.dichotomy hreg I).resolve_left N
    exact .inr ⟨b,w,M,D.compress hreg I N V.1,V⟩
  left
  intro F L
  let A := insert q F
  have m : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' m
  have g : q ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have h : z < y n := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun d => d.trans_lt ((w.le).trans_lt k)) (L _)
  have N : ¬ Marked (Response n x y E E) (y n) q z := fun Z => J ⟨_,g,h,Z⟩
  unfold Marked at N
  push Not at N
  obtain ⟨B,f,H,Y,V⟩ := N (insert z F) (by
    intro r d
    exact (Finset.mem_insert.mp d).elim (fun b => b.trans_lt h) (L _))
  have d : F ⊆ B := fun _ m => Y (Finset.mem_insert_of_mem m)
  refine ⟨B,f,H,d,?_⟩
  intro u m _
  have t : u ≤ z := A.le_max' _ (Finset.mem_insert_of_mem m)
  exact t.eq_or_lt.elim (fun t => (congrArg f t).trans_lt V)
    (fun t => (H.mono _ (d m) _ (Y (Finset.mem_insert_self _ _)) t).trans V)

include hreg in
theorem next_terminal_cases (e : E n x y) (w : q ⋖ x n) (g : x n < y n)
    (I : InputRigid (o) q) (L : ∀ i < n, x i < q) :
    Compresses (Response n x y E E) (y n) q (y n) ∨
    ∃ b, q < b ∧ b ⋖ y n ∧ 0 < n ∧ E (n+1) (insertAt n q x) (insertAt n b y) := by
  classical
  rcases next_compress hreg e g I w with D|⟨b,s,M,_,W⟩
  · exact .inl D
  have j : 0 < n := by
    by_contra! d
    obtain rfl := Nat.eq_zero_of_le_zero d
    exact finite_end_unmarked e g (iterSucc_one.mpr w)
      ⟨{q},by simpa using w.lt.trans g,fun _ _ H Z =>
        (H.fix _ (Z (Finset.mem_singleton_self q)) w.lt).ge⟩
  refine .inr ⟨b,W.1,s,j,insert_last e j w.lt L W.1.le s.lt ?_⟩
  obtain ⟨A,P,K⟩ := M
  intro F low
  obtain ⟨f,H⟩ := e.respond (A ∪ F) (fun _ m => (Finset.mem_union.mp m).elim (P _) (low _))
  have J : PosCopy (x n) (x 0) (A ∪ F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have R : PosCopy (x n) (x 0) F f := J.restrict Finset.subset_union_right
  exact ⟨f,⟨R.mono,R.fix,fun _ h m => H.pin _ h (Finset.mem_union_right _ m),R.bound,R.keep⟩,
    fun m => le_antisymm (w.le_of_lt (R.bound _ m)) (K _ _ H Finset.subset_union_left)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.next_terminal_cases

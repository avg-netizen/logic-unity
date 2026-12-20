import LogicUnity.CrossRepo.JointPinsClosureSlideUpTop

/-!
# Lowering a proper output at the predecessor

Compress the support before the given input and then lower its
maximum by the sliding law. The resulting motion uses the same
input and has the predecessor as output.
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


open JointPinsSuccInsertInduction (CanSlideUp leastTrap)
variable {i : ℕ}

theorem compress_motion (A : CanSlideUp a p) (w : q ⋖ p)
    (e : E n x y) (j : i < n) (X : x i = p) (s : y i ⋖ c)
    (V : Compresses (Response n x y E E) (y n) q (y i)) :
    Motion (o) c q (y i) := by
  classical
  have l := w.lt.trans_le (X.ge.trans (e.shape.le _ j.le))
  have t := e.shape.right _ _ j le_rfl
  have nz : o < q := by
    obtain ⟨B,f,H,Y,U⟩ := V {q} (by simpa using l.trans t)
    exact (botElem_le hreg _).trans_lt (U q (Finset.mem_singleton_self _) l)
  refine ⟨l,unfold_E.mpr ⟨trip_shape nz l.le s.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := s.le_of_lt (low _ m)
  let G := insert (y i) F
  obtain ⟨B,f,H,Y,U⟩ := V G (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [t,(L _ m).trans_lt t])
  have K : F ⊆ B := fun _ m => Y (Finset.mem_insert_of_mem m)
  have M : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have Z := (H.pin _ j.le (Y (Finset.mem_insert_self _ _))).trans X
  have D (z) (m : z ∈ F) := U z (Finset.mem_insert_of_mem m)
  refine ⟨Function.update f (y i) q,?_,?_,?_,?_,?_⟩
  · intro z u v b h
    rw [Function.update_of_ne (h.trans_le (L _ b)).ne]
    rcases (L _ b).eq_or_lt with rfl|g
    · rw [Function.update_self]
      exact D _ u h
    rw [Function.update_of_ne g.ne]
    exact H.mono _ (K u) _ (K b) h
  · exact fun z _ b => (no_bottom hreg z b).elim
  · intro r h b
    interval_cases r
    · exact (Function.update_of_ne (nz.trans l).ne _ _).trans
        (response_bot hreg e H (K b))
    · exact Function.update_self ..
    exact (lt_irrefl c (low _ b)).elim
  · intro z m
    change Function.update f (y i) q z < c
    rcases (L _ m).eq_or_lt with rfl|g
    · rw [Function.update_self]
      exact l.trans s.lt
    rw [Function.update_of_ne g.ne]
    exact (D _ m g).trans (l.trans s.lt)
  exact fun _ _ _ a b => slide_top A w a b (M.restrict K) L D Z

include hreg in
theorem predecessor_motion (A : CanSlideUp a p) (w : q ⋖ p)
    (I : InputRigid (o) q) (e : E n x y)
    (j : i < n) (X : x i = p) (u : p < y i) (s : y i ⋖ c) :
    Motion (o) c q (y i) :=
  compress_motion hreg A w e j X s
    (prior_compress hreg e j (X.trans_lt u) I (X.symm ▸ w))

include hreg in
theorem prior_rigid_interval (A : CanSlideUp a p) (w : q ⋖ p)
    (I : InputRigid (o) q) (J : InputRigid (o) p) (l : p ≤ a)
    (e : E n x y) (j : i < n) (X : x i = p) (v : y i ≤ leastTrap l) :
    x i = y i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro k
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder (y i)
  obtain ⟨b,t⟩ := exists_covBy_of_noMaxOrder p
  have u := X.symm.trans_lt k
  exact J _ _ (pull_slide hreg A w I l u.le v
    (predecessor_motion hreg A w I e j X u s) w.lt t)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.predecessor_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.prior_rigid_interval

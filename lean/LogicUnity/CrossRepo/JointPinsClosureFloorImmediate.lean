import LogicUnity.CrossRepo.JointPinsClosureCompressOrExact

/-!
# Immediate roofs from compression at finite outputs

Lowering only the top of a response yields a motion with output q.
If its immediate roof were below the row roof, the original response
would carry that motion beneath the assumed finite floor.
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

theorem FiniteLayer.motion_of_compress (U : FiniteLayer q (x i))
    (e : E n x y) (j : i < n) (l : q < y i) (s : y i ⋖ c)
    (V : Compresses (Response n x y E E) (y n) q (y i)) :
    Motion (o) c q (y i) := by
  classical
  have t := e.shape.right _ _ j le_rfl
  have nz : o < q := by
    obtain ⟨B,f,H,Y,U'⟩ := V {q} (by simpa using l.trans t)
    exact (botElem_le hreg _).trans_lt (U' q (Finset.mem_singleton_self _) l)
  refine ⟨l,unfold_E.mpr ⟨trip_shape nz l.le s.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := s.le_of_lt (low _ m)
  let G := insert (y i) F
  obtain ⟨B,f,H,Y,U'⟩ := V G (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [t,(L _ m).trans_lt t])
  have K : F ⊆ B := fun _ m => Y (Finset.mem_insert_of_mem m)
  have M : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have Z := H.pin _ j.le (Y (Finset.mem_insert_self _ _))
  have D (z) (m : z ∈ F) := U' z (Finset.mem_insert_of_mem m)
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
  exact fun _ _ _ a b => U.top a b (M.restrict K) L D Z

include hreg in
theorem FiniteFloor.compress_immediate (D : FiniteFloor (o) q)
    (U : FiniteLayer q (x i)) (e : E n x y) (j : i < n) (l : q < y i)
    (V : Compresses (Response n x y E E) (y n) q (y i)) : y i ⋖ y n := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,s⟩ := exists_covBy_of_noMaxOrder (y i)
  have M := U.motion_of_compress hreg e j l s V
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
  have D' := M.map W (Z O) (Z Q) (Z T) (Z R)
  rw [response_bot hreg e P (Z O),P.pin _ j.le (Z T)] at D'
  exact (K _ Q M.1).not_ge (D _ _ _ U D')

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteLayer.motion_of_compress
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteFloor.compress_immediate

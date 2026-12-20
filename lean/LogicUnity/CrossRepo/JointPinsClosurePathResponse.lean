import LogicUnity.CrossRepo.JointPinsClosurePathStep

/-!
# Testing the image of a rigid start against every earlier start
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

theorem PathRigid.low_test (I : PathRigid (o) d) (R : Reach q d) (g : q < d) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ d) ∧
      ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f → f (o) = (o) → d ∈ F →
        Reach (f d) d → q < f d := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder d
  by_contra! H
  have B (F : Finset Ω) (L : ∀ z ∈ F, z ≤ d) :
      ∃ s a f, PosCopy s a F f ∧ f (o) = (o) ∧ f d ≤ q ∧ Reach (f d) q ∧
        ∀ z ∈ F, z < d → f z < f d := by
    obtain ⟨A,s,a,f,U,P,O,D,V,K⟩ := H F L
    exact ⟨_,_,_,P.restrict U,O,K,V.lower K g.le,
      fun _ m h => P.mono _ (U m) _ D h⟩
  have nz : o < q := by
    have h := (botElem_le hreg q).trans_lt g
    obtain ⟨_,_,_,_,O,K,_,V⟩ := B {o} (by simpa using h.le)
    exact O.symm.trans_lt ((V _ (by simp) h).trans_le K)
  refine I R ⟨p,g,unfold_E.mpr ⟨trip_shape nz g.le w.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  obtain ⟨_,_,f,P,O,K,V,N⟩ := B F L
  have J : OrderOn F f := P.mono
  refine ⟨Function.update f d q,J.top L K,fun z _ h => (no_bottom hreg z h).elim,?_,?_,?_⟩
  · intro i j m
    interval_cases i
    · exact (Function.update_of_ne (nz.trans g).ne _ _).trans O
    · exact Function.update_self ..
    exact (lt_irrefl p (low _ m)).elim
  · intro z m
    change Function.update f d q z < p
    rcases (L _ m).eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact g.trans w.lt
    rw [Function.update_of_ne h.ne]
    exact (N _ m h).trans (K.trans_lt (g.trans w.lt))
  exact fun _ _ _ e b => (top_iff J L b V).mpr (P.keep _ _ _ e b)

theorem PathRigid.respond (I : PathRigid (o) d) (R : Reach d a) (M : Motion (o) p d a)
    (V : Reach q d) (G : q < d) (L : ∀ z ∈ F, z < p) :
    ∃ f, PosCopy p (o) F f ∧ f (o) = (o) ∧ f a = d ∧
      q < f d ∧ f d < d ∧ Reach (f d) d := by
  classical
  obtain ⟨A,T,H⟩ := I.low_test hreg V G
  let B := {d,a} ∪ (A ∪ F)
  have D : d ∈ B := by simp [B]
  have Y : a ∈ B := by simp [B]
  obtain ⟨f,P,O,Z⟩ := M.copy hreg (F:=B) (by
    intro z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m
    exacts [M.1.trans M.hi,M.hi,(T _ m).trans_lt (M.1.trans M.hi),L _ m])
  have X : Reach (f d) (f a) := P.keep _ _ _ R (fun _ _ => ⟨D,Y⟩)
  rw [Z] at X
  exact ⟨_,P.restrict (fun _ m => by simp [B,m]),O,Z,
    H (fun _ m => by simp [B,m]) P O D X,(P.mono _ D _ Y M.1).trans_eq Z,X⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathRigid.low_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathRigid.respond

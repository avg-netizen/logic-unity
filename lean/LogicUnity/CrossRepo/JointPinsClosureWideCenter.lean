import LogicUnity.CrossRepo.JointPinsClosureOverlapWide

/-!
# The image of a reachable lower input is exactly the wider restart anchor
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsClosureOverlapWide
variable (D : WideOverlap hreg q d a p c t δ u w v l)
include D

theorem wide_center (R : Reach u v) (h : j < d) (L : ∀ z ∈ F, z ≤ v) :
    ∃ r y f, PosCopy l (o) F f ∧ f (o) = (o) ∧ f v = d ∧ j < f d ∧
      f d < f a ∧ f a < f u ∧ f u < f w ∧ f w ≤ r ∧ r < y ∧ y < d ∧
      Reach (f a) d ∧ WideDoublePassage (f d) (f u) r t δ ∧
      RestartChild (f u) r y t t δ ∧ Region y t δ ∧
      ∀ z s, Motion (o) s d z → s ≤ v → z ∈ F → s ∈ F → f s ≤ r := by
  classical
  let G := insert u (insert v F)
  have U : u ∈ G := by simp [G]
  have V : v ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨A,r,y,f,P,fo,fv,b,z,T,H,m,s,p,g,B,M,N,Y,X⟩ :=
    D.reflect_wide hreg h (F:=G) (by
      intro z i
      simp only [G,Finset.mem_insert] at i
      rcases i with rfl|rfl|i
      exacts [D.lt.le,le_rfl,L _ i])
  have Q : Reach (f u) (f v) := P.keep _ _ _ R (fun _ _ => ⟨U,V⟩)
  rw [fv] at Q
  have W := (m.trans_le s).trans p
  have E := H.eq_or_lt.resolve_right fun t => N.net.clear hreg t W (Q.lower W.le g.le)
  subst A
  exact ⟨_,_,_,P.restrict I,fo,fv,b,z,T,m,s,p,g,B,M,N,Y,
    fun _ _ M h n a => X _ _ M h (I n) (I a)⟩

theorem wide_clear (R : Reach u v) (h : j < u) : ¬Age a j u := by
  classical
  intro E
  let F : Finset Ω := {a,j,u}
  have X : a ∈ F := by simp [F]
  have Y : j ∈ F := by simp [F]
  have Z : u ∈ F := by simp [F]
  obtain ⟨_,_,f,P,_,_,_,L,K,_,_,_,_,T,J,_⟩ :=
    wide_center hreg D R D.stuck.limit.1 (F:=F) (by
      intro z m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [(D.age.lo.trans D.lt).le,(h.trans D.lt).le,D.lt.le])
  have W := JointPinsCoreHardWalls.reach_trans T (D.stuck.limit.reach hreg D.stuck.lt.le).2
  exact (J.middle _ L K W).2 _ (P.mono _ Y _ Z h) (E.map P X Y Z)

theorem wide_no_age (R : Reach u v) (k : j ≤ z')
    (M : Motion (o) z' d s') (p : z' ≤ v) : ¬Age u j v := by
  classical
  intro A
  let F : Finset Ω := {u,j,s',z',v}
  have U : u ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have X : s' ∈ F := by simp [F]
  have Z : z' ∈ F := by simp [F]
  have V : v ∈ F := by simp [F]
  obtain ⟨_,_,f,P,_,fv,_,_,_,_,_,L,H,_,B,_,_,T⟩ :=
    wide_center hreg D R D.stuck.limit.1 (F:=F) (by
      intro z m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      exacts [D.lt.le,k.trans p,M.hi.le.trans p,p,le_rfl])
  have Y := A.map P U J V
  rw [fv] at Y
  have b : f j ≤ f z' := k.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun h => (P.mono _ J _ Z h).le)
  exact (L.trans H).not_ge (B.restart.start.blocks Y (b.trans (T _ _ M p X Z)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.wide_center
#print axioms LogicUnity.CrossRepo.JointPinsClosure.wide_clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.wide_no_age

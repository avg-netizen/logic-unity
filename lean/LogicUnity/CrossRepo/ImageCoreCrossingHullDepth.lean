import LogicUnity.CrossRepo.ImageCoreCrossingHullHead

/-!
# Iteration of the zeta enumeration on finitely many linked triples
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

theorem zetaEnum_opow_of_pos (h : 0 < α) :
    (ω : Ordinal.{u}) ^ zetaEnum α = zetaEnum α := by
  simpa only [zetaEnum_fp] using opow_epsEnum_of_pos
    (h.trans_le (zetaEnum_strictMono.id_le _))

/-- From a witness on c get the next one on a. In particular, no
signs on an infinite diagram are needed. -/
theorem forces_zetaEnum (h : Fact [a,b,x] 1) (w : Fact [x,y,z] 1) (l : z < c)
    (j : Fact [b,c,t] 1) (k : ImageCoreOrdinal.Forces reg β c G)
    (m : ∀ r ∈ G, c ≤ r) :
    ∃ F, (∀ r ∈ F, a ≤ r) ∧ FullForces reg (zetaEnum (ω ^ β)) a F := by
  obtain ⟨ab,bx⟩ := triple_shape h
  obtain ⟨xy,yz⟩ := triple_shape w
  have yc := yz.trans l
  have xc := xy.trans yc
  have bc := bx.trans xc
  have ac := ab.trans bc
  have o₀ : Amplifies reg zetaEnum 1 β := amplifies reg zetaEnum_isNormal zero_lt_one β
  have u := Amplifies.support reg o₀
    (raises_of_active reg h w) (by simp [ac,bc,xc,yc,l]) j k
  have v : FullForces reg (zetaEnum 0) a {a} := by rw [zetaEnum_zero];exact FullForces.zero reg a
  have o := u.force reg v (by simpa)
  rw [one_mul,zero_add] at o
  refine ⟨_,?_,o⟩
  intro r i
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
  rcases i with (rfl | (rfl|rfl|rfl|rfl|rfl) | i) | rfl
  exacts [(ac.trans (triple_shape j).2).le,le_rfl,ab.le,(ab.trans bx).le,
    (ab.trans (bx.trans xy)).le,(ab.trans (bx.trans (xy.trans yz))).le,
    ac.le.trans (m _ i),le_rfl]

include reg in
theorem HullHead.iterate (v : HullHead a) (n : ℕ) :
    ∃ F, (∀ t ∈ F, a ≤ t) ∧ FullForces reg (zetaEnum^[n+1] (1 : Ordinal.{u})) a F := by
  induction n generalizing a with
  | zero =>
    obtain ⟨b,x,y,z,_,_,_,h,w,_⟩ := v.later reg v.small
    obtain ⟨ab,bx⟩ := triple_shape h
    obtain ⟨xy,yz⟩ := triple_shape w
    have u := (FullForces.zero reg a).adjoin reg (by simpa) h w
    rw [Function.iterate_one,zetaEnum_one,← nextZeta_zero]
    exact ⟨_,by simp [ab.le,(ab.trans bx).le,(ab.trans (bx.trans xy)).le,
      (ab.trans (bx.trans (xy.trans yz))).le],u⟩
  | succ n ih =>
    obtain ⟨b,x,y,z,_,t,_,h,w,s⟩ := v.later reg v.small
    obtain ⟨c,q,_,_,l,u,_,j,_⟩ := t.later reg s
    obtain ⟨G,g,k⟩ := ih u
    obtain ⟨F,r,f⟩ := forces_zetaEnum reg h w l j (k.forces reg) g
    have p : (0 : Ordinal.{u}) < zetaEnum^[n] 1 :=
      zero_lt_one.trans_le ((zetaEnum_strictMono.iterate n).id_le 1)
    rw [Function.iterate_succ_apply',zetaEnum_opow_of_pos p] at f
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨F,r,f⟩

theorem highForce_iterate (n : ℕ) : HighForce reg (zetaEnum^[n+1] (1 : Ordinal.{u})) := by
  intro a c
  obtain ⟨r,l,k⟩ := hullHead_above reg c
  obtain ⟨G,j,w⟩ := k.iterate reg n
  exact ⟨_,G,fun _ i => l.trans_le (j _ i),w.forces reg⟩

#print axioms zetaEnum_opow_of_pos
#print axioms forces_zetaEnum
#print axioms HullHead.iterate
#print axioms highForce_iterate

end LogicUnity.CrossRepo.ImageCoreCofinalLift

import LogicUnity.CrossRepo.ImageCoreCrossingRestorePin

/-!
# An exact test for putting the first point back on an enlarged support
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

theorem PinGuard.restore (w : PinGuard a G H) (s : Sparse a)
    (i : a ∈ G) (k : Copy r H f) (u : a ≤ f a)
    (m : KeepsGaps G f) (h : CarriesAdjacent a G f) :
    Copy a G (ImageCoreCofinalLift.restore a f) := by
  have l (y) (b : y ∈ G) := w.high _ (w.sub b)
  have v : PosCopy a H f :=
    ⟨k.1,fun _ m t => (t.not_ge (w.high _ m)).elim,(posCopy_of_copy k).2.2⟩
  have eq (y) (t : a < y) : ImageCoreCofinalLift.restore a f y = f y := if_neg t.not_ge
  have id : ImageCoreCofinalLift.restore a f a = a := if_pos le_rfl
  apply sparse_restore s i l (copy_mono_subset k w.sub) u
  intro y iy z iz
  constructor
  · intro p
    obtain ⟨ay,yz⟩ := triple_shape p
    rw [eq _ ay,eq _ (ay.trans yz)]
    obtain ⟨r,t⟩ := sparse_edge s p
    obtain ⟨b,e⟩ := h _ iy _ iz r t
    exact b.at_succ e
  intro p
  obtain ⟨ay,yz⟩ := triple_shape p
  have ny := (l y iy).lt_of_ne (fun e => ay.ne (e ▸ id.symm))
  have nz := (l z iz).lt_of_ne (fun e => (ay.trans yz).ne (e ▸ id.symm))
  rw [eq _ ny,eq _ nz] at p
  obtain ⟨r,t⟩ := sparse_edge s p
  exact (w.reflect v u iy ny r (fun _ _ _ _ e => e)).at_succ (m _ iy _ iz t)

/-- An adjacent triple from a is enough to read off the one
root condition. The other edges just have to stay adjacent. -/
def KeepsSuccessors (a : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  ∀ y ∈ G, ∀ z ∈ G, Pin a y → y ⋖ z → f y ⋖ f z

def RootChoice (a : Ω) (t : Ω) : Prop := a = t ∨ Pin a t

theorem carries_of_choice (i : a ∈ G) (k : Copy r G f)
    (u : RootChoice a (f a)) (j : KeepsSuccessors a G f) : CarriesAdjacent a G f := by
  intro y iy z iz h t
  have q : Fact [f a,f y,f z] 1 := (k.2.2 [a,y,z] 1 (by simp [i,iy,iz])).mp (h.at_succ t)
  have b : Pin (f a) (f y) := ⟨_,q⟩
  exact ⟨u.elim (fun e => e.symm ▸ b) (fun p => p.trans b),j _ iy _ iz h t⟩

theorem carries_iff (i : a ∈ G) (k : Copy r G f) (up : a ≤ f a)
    (iy : y ∈ G) (iz : z ∈ G) (p : Pin a y) (t : y ⋖ z) :
    CarriesAdjacent a G f ↔ RootChoice a (f a) ∧ KeepsSuccessors a G f := by
  refine ⟨fun c => ⟨?_,fun _ j _ l m u => (c _ j _ l m u).2⟩,
    fun v => carries_of_choice i k v.1 v.2⟩
  have h : Fact [f a,f y,f z] 1 := (k.2.2 [a,y,z] 1 (by simp [i,iy,iz])).mp (p.at_succ t)
  exact up.eq_or_lt.imp_right fun v => (c _ iy _ iz p t).1.tree ⟨_,h⟩ v

#print axioms PinGuard.restore
#print axioms carries_of_choice
#print axioms carries_iff

end LogicUnity.CrossRepo.ImageCoreCofinalLift

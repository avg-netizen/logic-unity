import LogicUnity.CrossRepo.ImageCoreCrossingPlain

/-!
# Limit points through the first omega-to-omega interval and a bound on forced images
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

open Ordinal
open scoped Ordinal

include reg in
theorem Cut.early_empty (c : Cut a) (k : ∀ y, ¬y ⋖ z)
    (u : position z ≤ position a + ω ^ (ω : Ordinal.{u})) : ¬InternalTerminal a z := by
  rintro ⟨x,y,l,h⟩
  have ax := l.lt_of_ne fun e => k _ (c.first.sparse.triple_covBy (e.symm ▸ h))
  obtain ⟨xy,yz⟩ := triple_shape h
  exact (position_strict (xy.trans yz)).not_ge (u.trans (limit_roof_height reg h k ax))

include reg in
theorem Cut.early (c : Cut a) (r : Reach a z) (az : a < z)
    (k : ∀ y, ¬y ⋖ z) (u : position z ≤ position a + ω ^ (ω : Ordinal.{u})) :
    Active z ∧ Pin a z ∧ ∀ x, a ≤ x → x < z → (Pin x z ↔ Reach x z) := by
  have w := c.early_empty reg k u
  exact ⟨c.active_limit reg w r az k,c.early_limit_pin reg r az k u,
    fun _ i j => c.pin_inside reg w r i j⟩

include reg in
theorem Stretched.height (v : Stretched a G f) (ab : a < f a) :
    position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) := by
  obtain ⟨y,_,_,_,_,_,h,w⟩ := v
  have r := (double_iff_width reg).mp (show Double (f a) (f y) from ⟨_,h,w⟩)
  simpa only [Nat.cast_one,one_add_one_eq_two] using r.height reg ab

theorem barrier_bound (c : Cut a) (_ab : a < b) (r : Reach a b)
    (v : StepBarrier reg a b H) (j : y ∈ H) (e : z ∈ H) (m : Pin a y) (t : y ⋖ z)
    (k : Copy O H f) (w : ∀ x ∈ H, a ≤ f x ∧ f x < b) :
    (position a + ω ^ (ω : Ordinal.{u}) < position (f a) ∧ ¬Pin a (f a)) ∨
    (position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) ∧ Pin a (f a) ∧ Stretched a H f) := by
  obtain ⟨l,s⟩ := v.obstacle f k w
  by_cases h : Pin a (f a)
  · have u := s.resolve_left (fun n => n h)
    exact .inr ⟨u.height reg l,h,u⟩
  have p : Pin (f a) (f y) := ⟨f z,
    (k.2.2 [a,y,z] 1 (by simp [v.start,j,e])).mp (m.at_succ t)⟩
  have q := r.trim l.le (w _ v.start).2.le
  exact .inl ⟨lt_of_not_ge fun u => h (c.early_limit_pin reg q l p.no_prev u),h⟩

theorem LastCut.large_motion (v : LastCut a S) (no : ¬Covers (stepUp reg a) S) :
    ∃ H, StepBarrier reg a S H ∧
      (∀ f, Copy O H f → (∀ y ∈ H, a ≤ f y ∧ f y < S) →
        position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) ∧
        (Stretched a H f ∨ position a + ω ^ (ω : Ordinal.{u}) < position (f a))) ∧
      ∃ f, Copy O H f ∧ ∀ y ∈ H, a ≤ f y ∧ f y < S := by
  obtain ⟨H,h⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp no
  have p := Cut.first_pin reg v.cut (show Active a from ⟨_,v.lt,v.reach reg⟩)
  let y := stepUp reg a
  let z := stepUp reg y
  let G := insert y (insert z H)
  have sub : H ⊆ G := fun _ i => by simp [G,i]
  have e : y ⋖ z := cov_step reg _
  have high (x) (i : x ∈ G) : a ≤ x := by
    simp only [G,Finset.mem_insert] at i
    rcases i with rfl|rfl|i
    exacts [p.lt.le,p.lt.le.trans e.1.le,h.high _ i]
  have b : StepBarrier reg a S G := by
    refine ⟨sub h.start,high,fun f k m => ?_⟩
    obtain ⟨l,w⟩ := h.obstacle f (copy_mono_subset k sub) (fun _ j => m _ (sub j))
    refine ⟨l,w.imp_right ?_⟩
    rintro ⟨x,i,u,j,t⟩
    exact ⟨x,sub i,u,sub j,t⟩
  refine ⟨G,b,?_,(v.guard reg).upper reg high⟩
  intro f k m
  obtain u|u := barrier_bound reg v.cut v.lt (v.reach reg) b (y:=y) (z:=z)
    (by simp [G]) (by simp [G]) p e k m
  · have j : (2 : Ordinal.{u}) ≤ ω := (by simpa using Ordinal.natCast_lt_omega0 (2 : ℕ) :
      (2 : Ordinal.{u}) < ω).le
    have W := (Ordinal.isNormal_add_right (position a)).comp
      (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω))
    exact ⟨(W.monotone j).trans u.1.le,.inr u.1⟩
  exact ⟨u.1,.inl u.2.2⟩

#print axioms Cut.early_empty
#print axioms Cut.early
#print axioms Stretched.height
#print axioms barrier_bound
#print axioms LastCut.large_motion

end LogicUnity.CrossRepo.ImageCoreCofinalLift

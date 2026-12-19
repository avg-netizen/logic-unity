import LogicUnity.CrossRepo.RealizeLimitPeriod

/-!
# Regular points and the strength of F

Every left translation on the inverse limit is injective or has finite
image. A single regular point other than the identity forces F-total.
Failure of F gives one common vanishing iterate for all points.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical LaverDoughertyJech
open AppFiniteCriticalAction RealizeFiniteOrbits

def Regular (x : Point) := ∀ k, ∃ n, k < width x n

variable {x y : Point}

theorem regular_top : Regular top := fun k => ⟨k+1,by rw [width_top];omega⟩

theorem pin_ne (k : ℕ) : pin k ≠ top := by
  intro e
  have h := (pin_at k (k+1)).mp (congrArg (fun t : Point => t.val (k+1)) e)
  omega

theorem Regular.app_inj (h : Regular x) : Function.Injective (app x) := by
  intro a b e
  apply ext
  intro k
  obtain ⟨n,l⟩ := h k
  exact earlier _ _ l.le ((app_eq_iff _ _ _ n).mp (congrArg (fun t : Point => t.val n) e))

theorem Regular.comp_inj (h : Regular x) : Function.Injective (comp x) := by
  intro a b e
  apply ext
  intro k
  obtain ⟨n,l⟩ := h k
  exact earlier _ _ l.le ((comp_eq_iff _ _ _ n).mp (congrArg (fun t : Point => t.val n) e))

theorem Regular.preserve (h : Regular x) (e : y ≠ top) : app x y ≠ top :=
  fun f => e (h.app_inj (f.trans (app_top x).symm))

theorem regular_iff_no_pin : Regular x ↔ ∀ k, app x (pin k) ≠ top := by
  refine ⟨fun h k => h.preserve (pin_ne k),?_⟩
  intro h k
  by_contra! b
  exact h k (ext _ _ fun n => (image_at x k n).mpr (b n))

theorem regular_iff_no_kernel : Regular x ↔ ∀ a, a ≠ top → app x a ≠ top :=
  ⟨fun h _ => h.preserve,fun h => regular_iff_no_pin.mpr (fun k => h _ (pin_ne k))⟩

theorem regular_iff_app_inj : Regular x ↔ Function.Injective (app x) :=
  ⟨fun h => h.app_inj,fun f =>
    regular_iff_no_kernel.mpr (fun _ e t => e (f (t.trans (app_top _).symm)))⟩

theorem regular_iff_comp_inj : Regular x ↔ Function.Injective (comp x) := by
  refine ⟨fun h => h.comp_inj,fun f => regular_iff_app_inj.mpr ?_⟩
  intro a b e
  apply f
  rw [← square x a,← square x b,e]

theorem Regular.comp (h : Regular x) (g : Regular y) :
    Regular (RealizeLaverLimit.comp x y) := by
  intro k
  obtain ⟨i,a⟩ := g k
  obtain ⟨n,l⟩ := h i
  exact ⟨n,by rw [width_comp];exact a.trans_le (width_mono y l.le)⟩

theorem regular_comp : Regular (comp x y) ↔ Regular x ∧ Regular y := by
  constructor
  · intro h
    refine ⟨fun k => ?_,fun k => ?_⟩
    · obtain ⟨n,t⟩ := h k
      rw [width_comp] at t
      exact ⟨_,t.trans_le (width_le y _)⟩
    · obtain ⟨n,t⟩ := h k
      rw [width_comp] at t
      exact ⟨_,t⟩
  · exact fun p => p.1.comp p.2

theorem regular_app (h : Regular x) : Regular (app x y) ↔ Regular y := by
  have e : Regular (comp (app x y) x) ↔ Regular (comp x y) := by rw [square]
  simpa only [regular_comp,h,and_true,true_and] using e

theorem regular_word (H : Leveled) (w : LTerm) : Regular (word w) := by
  apply regular_iff_no_pin.mpr
  intro k e
  obtain ⟨n,h⟩ := H (.dot w (dyadic k))
  exact (laver_val_ne_zero.mp h) (congrArg (fun t : Point => t.val n) e)

theorem pin_inj : Function.Injective pin := by
  intro i j h
  have a := (pin_at i i).mpr le_rfl
  have b := (pin_at j j).mpr le_rfl
  rw [h] at a
  rw [←h] at b
  exact le_antisymm ((pin_at _ _).mp a) ((pin_at _ _).mp b)

instance : Infinite Point := Infinite.of_injective pin pin_inj

theorem finite_factor {f : Point → Point} (h : ¬Regular x)
    (p : ∀ y z n, (f y).val n = (f z).val n ↔ y.val (width x n) = z.val (width x n)) :
    ∃ k, (∀ y z, f y = f z ↔ y.val k = z.val k) ∧
      Set.range f = f '' (Set.range (fun i : Fin (2^k) => word (shiftWord i))) := by
  classical
  unfold Regular at h
  push Not at h
  obtain ⟨b,t⟩ := h
  have p₀ : ∃ k, ∃ n, b - width x n = k := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec p₀
  let k := width x n
  have mx (i) : width x i ≤ k := by
    have a := Nat.find_min' p₀ (m := b - width x i) ⟨i,rfl⟩
    have := t i
    unfold k
    omega

  have eq (y z) : f y = f z ↔ y.val k = z.val k := by
    refine ⟨fun e => (p _ _ n).mp (congrArg (fun t : Point => t.val n) e),?_⟩
    exact fun e => ext _ _ (fun i => (p _ _ _).mpr (earlier _ _ (mx i) e))
  refine ⟨k,eq,Set.Subset.antisymm ?_ (Set.image_subset_range _ _)⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨a,l⟩ := range y k
  refine ⟨_,⟨⟨y.val k-1,by omega⟩,rfl⟩,(eq _ _).mpr ?_⟩
  exact sample_eq y le_rfl

theorem finite_app (h : ¬Regular x) : (Set.range (app x)).Finite := by
  obtain ⟨k,_,e⟩ := finite_factor h (app_eq_iff x)
  rw [e]
  exact (Set.finite_range _).image _

theorem finite_comp (h : ¬Regular x) : (Set.range (comp x)).Finite := by
  obtain ⟨k,_,e⟩ := finite_factor h (comp_eq_iff x)
  rw [e]
  exact (Set.finite_range _).image _

def orbitPoint (x : Point) : ℕ → Point
  | 0 => x
  | k+1 => app x (orbitPoint x k)

def iterWord (a : LTerm) : ℕ → LTerm
  | 0 => a
  | k+1 => .dot a (iterWord a k)

theorem iter_sig (n : ℕ) (a : LTerm) (k : ℕ) : sigN n (iterWord a k) = orbit n a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterWord,sigN_app,ih,orbit]

theorem orbit_sample (x : Point) (n k : ℕ) :
    (orbitPoint x k).val n = evalL n (iterWord (sample x n) k) := by
  induction k with
  | zero => exact (sample_eq x le_rfl).symm
  | succ k ih =>
    rw [orbitPoint,app_at,ih,iterWord]
    change _ = value (2^n) (evalL n (sample x n)) _
    rw [sample_eq _ le_rfl]

theorem universal_vanish {n k : ℕ} (h : evalL n (uL k) = 2^n) (x : Point) :
    (orbitPoint x k).val n = 2^n := by
  rw [orbit_sample,sigN_zero _ le_rfl,iter_sig]
  exact ((sigN_zero _ le_rfl).mp h).trans (orbit_min _ _ _)

theorem failure : ¬FTotal ↔ ∃ k, ∀ x, orbitPoint x k = top := by
  constructor
  · intro h
    unfold FTotal at h
    push Not at h
    obtain ⟨k,p⟩ := h
    exact ⟨k,fun x => ext _ _ (fun n => universal_vanish (p n) x)⟩
  · rintro ⟨k,f⟩ H
    obtain ⟨n,e⟩ := H k
    have t : orbitPoint gen k = word (uL k) := by
      clear f e
      induction k with
      | zero => rfl
      | succ k ih => rw [orbitPoint,ih];rfl
    exact e (congrArg (fun p : Point => p.val n) (t.symm.trans (f gen)))

theorem orbit_ne (h : Regular x) (n : x ≠ top) (k : ℕ) : orbitPoint x k ≠ top := by
  induction k with
  | zero => exact n
  | succ k ih => exact h.preserve ih

theorem criterion : FTotal ↔ ∃ x : Point, x ≠ top ∧ Regular x := by
  constructor
  · intro H
    exact ⟨pin 0,pin_ne _,regular_word (leveled_of_F H) _⟩
  · rintro ⟨x,n,h⟩
    by_contra f
    obtain ⟨k,g⟩ := failure.mp f
    exact orbit_ne h n k (g _)

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.regular_comp
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.regular_app
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.finite_factor
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.failure
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.criterion

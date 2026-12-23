import MeasInLev
import Mathlib.SetTheory.Ordinal.CantorNormalForm

/-!
# Patterns without points do not see the iteration

`knx_jk`: the next indecomposable element after the constant ω^a is the constant ω^(a+1); so the name (0, a+1) has the value ω^a. `sum_low`:
a pattern that does not say of any variable that it is a point has the same least copy along **every** linear order I, also along bad ones and along the empty
one: it consists of ordinals below ω^ω, which lie below all points κ_i. So this part of the calculus speaks about κ only.
`sum_plus`: the names of the calculus and of the iterates of ordinals with addition are ordered in the same way.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set Ordinal Cardinal
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full Cop patx)
open LogicUnity.CrossRepo.MainMeasPat (Ft Cd Dat)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b

theorem ido_pow (a : Ordinal.{u}) : Ido (ω ^ a) := ⟨opow_pos _ omega0_pos, fun x hx y hy => isPrincipal_add_omega0_opow a hx hy⟩

theorem ido_iff (p : Ordinal.{u}) : Ido p ↔ ∃ a : Ordinal.{u}, p = ω ^ a := by
  constructor
  · rintro ⟨h0, h⟩
    rcases isPrincipal_add_iff_zero_or_omega0_opow.mp (fun _ _ hx hy => h _ hx _ hy) with e | ⟨a, e⟩
    · exact absurd e h0.ne'
    · exact ⟨a, e.symm⟩
  · rintro ⟨a, rfl⟩; exact ido_pow a

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
theorem pow_kap (n : ℕ) : (ω : Ordinal.{u}) ^ (n : Ordinal.{u}) < place c := by
  induction n with
  | zero => rw [Nat.cast_zero, opow_zero]; exact_mod_cast nat_kap hE H 1
  | succ n ih =>
    obtain ⟨b, hb, l, d⟩ := ind_unb hE H _ ih
    obtain ⟨a, rfl⟩ := (ido_iff b).mp d
    have l := (opow_lt_opow_iff_right one_lt_omega0).mp l
    refine lt_of_le_of_lt (opow_le_opow_right omega0_pos ?_) hb
    rw [Nat.cast_succ]; exact Order.add_one_le_of_lt l

variable (I : Type u) [LinearOrder I]

/-- **The next indecomposable element of a constant.** -/
theorem knx_jk (a b : Iio (place c)) (h1 : a < b) (h2 : Ido b.1) (h3 : ∀ z, a.1 < z → Ido z → b.1 ≤ z) : knx hE H (jk hE H I a) = jk hE H I b := by
  obtain ⟨k1, k2, k3⟩ := knx_spec hE H (jk hE H I a)
  have P := addS_spec hE H
  have i2 : (kiS hE H I).Ind (jk hE H I b) := (ki_ind hE H _).mpr ((cst_bd hE H (I := I) (n := 2) (Q := fun S t => S.In (t 0) (t 1)) (bd_in (vr 0) (vr 1))
    ![addS hE H, ⟨_, below_lev b.2⟩]).mpr ((P.ind (V := V) (le_of_lt b.2)).mpr h2))
  refine le_antisymm (k3 _ (jk_mono hE H I h1) i2) (not_lt.mp fun l => ?_)
  have q : Bd.{u+1} 3 fun S t => ∀ z, S.E z (t 2) → S.E (t 1) z → ¬ S.In (t 0) z :=
    Bd.all (Q := fun S t z => S.E (t 1) z → ¬ S.In (t 0) z) (vr 2) ((Bd.mem (vr 1) (vr 3)).imp (bd_in (vr 0) (vr 3)).not)
  refine (cst_bd hE H (I := I) q ![addS hE H, ⟨_, below_lev a.2⟩, ⟨_, below_lev b.2⟩]).mpr (fun z hz lz iz => ?_) _ l k1 ((ki_ind hE H _).mp k2)
  obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show z ∈ b.1.toZFSet from hz)
  exact absurd (h3 e (Ordinal.toZFSet_mem_toZFSet_iff.mp lz) ((P.ind (V := V) (he.trans b.2).le).mp iz)) (not_le.mpr he)

/-- ω^n as a constant. -/
noncomputable def pw (n : ℕ) : Iio (place c) := ⟨ω ^ (n : Ordinal.{u}), pow_kap hE H n⟩

/-- **The value of the name (0, a + 1) is ω^a.** -/
theorem el_pow (a : ℕ) : (ki_sys hE H I).el (0, a+1) = jk hE H I (pw hE H a) := by
  have next (x y : Iio (place c)) (n : ℕ) (hy : y.1 = ω ^ (n : Ordinal.{u})) (hx : x.1 < y.1) (h : ∀ γ : Ordinal.{u}, x.1 < ω ^ γ → (n : Ordinal.{u}) ≤ γ) :
      knx hE H (jk hE H I x) = jk hE H I y := by
    refine knx_jk hE H I x y hx (hy ▸ ido_pow _) fun z lz iz => ?_
    obtain ⟨γ, rfl⟩ := (ido_iff z).mp iz
    rw [hy]; exact opow_le_opow_right omega0_pos (h γ lz)
  have key : ∀ a : ℕ, ∃ y : (indW (kiS hE H I) (KP hE H I) All).O, valI (knW hE H I) (kpW hE H I) (0, a+1) = y ∧ y.1 = jk hE H I (pw hE H a) := by
    intro a
    induction a with
    | zero =>
      refine ⟨knW hE H I ⊥, scN_succ 0 _, next ⟨0, kap_pos hE H⟩ _ 0 rfl ?_ fun γ _ => ?_⟩
      · exact opow_pos _ omega0_pos
      · rw [Nat.cast_zero]; exact _root_.zero_le
    | succ a ih =>
      obtain ⟨y, h1, h2⟩ := ih
      refine ⟨knW hE H I y, (scN_succ (a+1) _).trans ?_, ?_⟩
      · exact congrArg (fun x => ((knW hE H I x : (indW (kiS hE H I) (KP hE H I) All).O) : WithBot (indW (kiS hE H I) (KP hE H I) All).O)) h1
      · change knx hE H y.1 = _
        rw [h2]
        refine next _ _ (a+1) rfl ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast a.lt_succ_self)) fun γ l => ?_
        rw [Nat.cast_succ]; exact Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).mp l)
  obtain ⟨y, h1, h2⟩ := key a
  rw [Sys.el, h1, ← h2]; rfl

/-- The value of the name (j + 1, 0) is the j-th point. -/
theorem el_point {j : ℕ} {i : I} (h : Nth j i) : (ki_sys hE H I).el (j+1, 0) = kpt hE H i := by
  have e : valI (knW hE H I) (kpW hE H I) (j+1, 0) = kpW hE H I i := ptN_eq h
  rw [Sys.el, e]; rfl

/-- The value of the name (j + 1, a) is κ_j·ω^a: a steps to the next indecomposable element. -/
theorem el_next {j : ℕ} {i : I} (h : Nth j i) (a : ℕ) : (ki_sys hE H I).el (j+1, a) = (knx hE H)^[a] (kpt hE H i) := by
  have key : ∃ y : (indW (kiS hE H I) (KP hE H I) All).O, valI (knW hE H I) (kpW hE H I) (j+1, a) = y ∧ y.1 = (knx hE H)^[a] (kpt hE H i) := by
    induction a with
    | zero => exact ⟨kpW hE H I i, ptN_eq h, rfl⟩
    | succ a ih =>
      obtain ⟨y, h1, h2⟩ := ih
      refine ⟨knW hE H I y, (scN_succ a _).trans ?_, ?_⟩
      · exact congrArg (fun x => ((knW hE H I x : (indW (kiS hE H I) (KP hE H I) All).O) : WithBot (indW (kiS hE H I) (KP hE H I) All).O)) h1
      · rw [Function.iterate_succ_apply', ← h2]; rfl
  obtain ⟨y, h1, h2⟩ := key
  rw [Sys.el, h1, ← h2]; rfl

/-- Constants are below all points. -/
theorem jk_point (a : Iio (place c)) (i : I) : jk hE H I a < kpt hE H i := by
  let σ : PUnit.{u+1} → I := fun _ => i
  have hσ : StrictMono σ := fun a b l => absurd l (lt_irrefl _)
  have h1 : jk hE H PUnit.{u+1} a < kpt hE H PUnit.unit := (pt_elem hE H _).mpr ⟨a.1, a.2, rfl⟩
  exact (kmap_lt hE H hσ).mpr h1

/-- Sums of the first names are constants. -/
theorem isum_low : ∀ l : List (ℕ × ℕ), (∀ s ∈ l, s ≠ (0, 0) ∧ s.1 = 0) → ∃ b : Iio (place c), b.1 < ω ^ (ω : Ordinal.{u}) ∧
    ∀ (I : Type u) [LinearOrder I], (kiS hE H I).isum (l.map (ki_sys hE H I).el) = jk hE H I b
  | [], _ => ⟨⟨0, kap_pos hE H⟩, opow_pos _ omega0_pos, fun _ _ => rfl⟩
  | (j, a) :: l, h => by
    obtain ⟨b, hb, k⟩ := isum_low l fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨h1, h2⟩ := h (j, a) List.mem_cons_self
    obtain rfl : j = 0 := h2
    obtain ⟨n, rfl⟩ : ∃ n, a = n+1 := ⟨a-1, by have : a ≠ 0 := fun e => h1 (by rw [e]); omega⟩
    refine ⟨⟨(pw hE H n).1 + b.1, kap_add hE H (pw hE H n).2 b.2⟩, isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 n)) hb, fun I _ => ?_⟩
    rw [List.map_cons, Sums.isum_cons, k I, el_pow]
    exact jk_add hE H

/-- **Patterns without points do not see the iteration.** If a pattern that occurs does not say of any variable that it is a point, there are ordinals
b a < κ, below ω^ω, whose constants are the least copy of the pattern in M_I, for every linear order I. They lie below all points of M_I. -/
theorem sum_low {D : SPat} {I₀ : Ix.{u}} (h₀ : (sumLevel hE H).Occurs D I₀) (np : ∀ a, (.base (.closed a), true) ∉ patx D.1) :
    ∃ b : Fin D.1.1 → Iio (place c), (∀ a, (b a).1 < ω ^ (ω : Ordinal.{u})) ∧ ∀ I : Ix.{u}, (sumLevel hE H).LeastCopy D I (fun a => jk hE H I.I (b a)) ∧
      ∀ a i, jk hE H I.I (b a) < kpt hE H i := by
  obtain ⟨N, n1, n2, n3⟩ := sum_value hE H h₀
  choose b b1 b2 using fun a => isum_low hE H (N a) fun s hs => ⟨n1 a s hs, n2 np a s hs⟩
  refine ⟨b, b1, fun I => ⟨?_, fun a i => jk_point hE H I.I _ i⟩⟩
  obtain ⟨m, h1, h2, -⟩ := sum_occ hE H h₀.choose_spec
  have := (n3 I (.inr np) ((h2 I).mpr (h1 np ▸ has_zero))).1
  simpa only [b2 _ I.I] using this

/-- **Comparison with the iterates of ordinals with addition**: along good orders I and J the names of two patterns are ordered in M_I as the names of their
translations are ordered in the iterate of any regular uncountable θ along J. -/
theorem sum_plus {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Ix.{u}} (g : MainBench.Good I.I) {J : Type u} [LinearOrder J] (g' : MainBench.Good J) {D D' : SPat}
    {x : Fin D.1.1 → KI hE H I.I} {y : Fin D'.1.1 → KI hE H I.I} (hx : (sumLevel hE H).LeastCopy D I x) (hy : (sumLevel hE H).LeastCopy D' I y)
    {x' : Fin D.1.1 → (plus r h).Iter J} {y' : Fin D'.1.1 → (plus r h).Iter J} (hx' : MainMeasExp.IsLeast' r h (patx (trP D).1) x')
    (hy' : MainMeasExp.IsLeast' r h (patx (trP D').1) y') (i : Fin D.1.1) (j : Fin D'.1.1) : x i ≤ y j ↔ x' i ≤ y' j := by
  have lc (D : SPat) {x : Fin D.1.1 → (plus r h).Iter J} (k : MainMeasExp.IsLeast' r h (patx (trP D).1) x) :
      LCop (plS r h J) (Closed r h) (Ne1 r h J) (patx D.1) x := ⟨(cop_trP r h D x).mp k.1, fun y hy => k.2 y ((cop_trP r h D y).mpr hy)⟩
  have l1 : LCop (kiS hE H I.I) (KP hE H I.I) All (patx D.1) x := hx
  have l2 : LCop (kiS hE H I.I) (KP hE H I.I) All (patx D'.1) y := hy
  exact sys_agree (ki_sys hE H I.I) (plus_sys r h J) g g' D.deco D'.deco l1 l2 (lc D hx') (lc D' hy') i j
end Level
end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_low
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_plus
#print axioms LogicUnity.CrossRepo.MainMeasIn.el_next

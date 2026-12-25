import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirStep
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJLev
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame

/-!
# Ordinals δ with ω·δ = δ, and an order of the finite sets of ordinals

`Omc δ`: δ > 0 and ω·δ = δ. This holds exactly if x + ω^k < δ for all x < δ and all natural numbers k (`omc_iff`). Every closed δ (`Closed`) has it, the limits of closed
ordinals and the others.

`Lx a b`: the last difference of a and b is in b. Each nonempty class of finite sets of ordinals has a first element (`lx_min`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- ω·δ = δ and δ > 0. -/
def Omc (δ : Ordinal.{u}) : Prop := 0 < δ ∧ ω * δ = δ

namespace Omc
variable {δ : Ordinal.{u}} (h : Omc δ)
include h

theorem mul {x : Ordinal.{u}} (hx : x < δ) : ω * x < δ := by
  have := (mul_lt_mul_iff_right₀ omega0_pos).mpr hx; rwa [h.2] at this
theorem limit : Order.IsSuccLimit δ := by rw [← h.2]; exact isSuccLimit_mul_left isSuccLimit_omega0 h.1
theorem mulw {x : Ordinal.{u}} (hx : x < δ) : ω * ω * x < δ := by rw [mul_assoc]; exact h.mul (h.mul hx)
theorem pow (k : ℕ) : ω ^ k * δ = δ := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ, mul_assoc, h.2, ih]
theorem add {x : Ordinal.{u}} (hx : x < δ) (k : ℕ) : x + ω ^ k < δ := by
  have p : (0 : Ordinal.{u}) < ω ^ k := pow_pos omega0_pos k
  have e := Ordinal.div_add_mod x (ω ^ k)
  have q : x / ω ^ k < δ := by rw [← Ordinal.lt_mul_iff_div_lt p.ne', h.pow k]; exact hx
  have l : x + ω ^ k ≤ ω ^ k * Order.succ (Order.succ (x / ω ^ k)) := by
    rw [Ordinal.mul_succ, Ordinal.mul_succ]
    refine add_le_add_left ?_ _
    rw [← Ordinal.mul_succ]; exact (Ordinal.lt_mul_succ_div x p.ne').le
  refine l.trans_lt ?_
  have := (mul_lt_mul_iff_right₀ p).mpr (h.limit.succ_lt (h.limit.succ_lt q)); rwa [h.pow k] at this
theorem lims : Lims δ := fun x hx => ⟨x + ω, lt_add_of_pos_right _ omega0_pos, by simpa using h.add hx 1, isSuccLimit_add x isSuccLimit_omega0⟩
end Omc

theorem omc_iff {δ : Ordinal.{u}} : Omc δ ↔ 0 < δ ∧ ∀ x < δ, ∀ k : ℕ, x + ω ^ k < δ := by
  refine ⟨fun h => ⟨h.1, fun x hx k => h.add hx k⟩, fun ⟨h0, h⟩ => ⟨h0, ?_⟩⟩
  have p : (0 : Ordinal.{u}) < ω ^ ω := opow_pos _ omega0_pos
  have e := Ordinal.div_add_mod δ (ω ^ ω)
  have r : δ % ω ^ ω = 0 := by
    by_contra c
    have l : δ % ω ^ ω < ω ^ ω := Ordinal.mod_lt _ p.ne'
    obtain ⟨o, ho, l⟩ := (Ordinal.lt_opow_of_isSuccLimit omega0_pos.ne' isSuccLimit_omega0).mp l
    obtain ⟨k, rfl⟩ := lt_omega0.mp ho
    rw [opow_natCast] at l
    have l1 : ω ^ ω * (δ / ω ^ ω) < δ := by
      conv_rhs => rw [← e]
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr c)
    have l2 := h _ l1 k
    conv_rhs at l2 => rw [← e]
    exact absurd l (not_lt.mpr ((add_lt_add_iff_left _).mp l2).le)
  rw [r, add_zero] at e
  rw [← e, ← mul_assoc]
  congr 1
  have : ω ^ (1 : Ordinal.{u}) * ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := by rw [← opow_add, one_add_omega0]
  rwa [opow_one] at this

/-- Closed ordinals have the property. -/
theorem omc_of_closed {δ : Ordinal.{u}} (h : Closed δ) : Omc δ := ⟨h.zero, h.omega_mul⟩

/-! ### The order -/

/-- The last difference of a and b is in b. -/
def Lx (a b : ZFSet.{u}) : Prop := ∃ x, x ∈ b ∧ ¬ x ∈ a ∧ ∀ y, x ∈ y → (y ∈ a ∨ y ∈ b) → (y ∈ a ↔ y ∈ b)

/-- A finite set of ordinals below d: each part below an ordinal has a last element. -/
def Fos (d : Ordinal.{u}) (a : ZFSet.{u}) : Prop := (∀ z ∈ a, z ∈ d.toZFSet) ∧
  ∀ l ∈ (Order.succ d).toZFSet, (∀ z ∈ a, ¬ z ∈ l) ∨ ∃ m ∈ a, m ∈ l ∧ ∀ z ∈ a, z ∈ l → z ∈ m ∨ z = m

theorem ozm {a b : Ordinal.{u}} : a.toZFSet ∈ b.toZFSet ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff

section Order
variable {d : Ordinal.{u}} {a b : ZFSet.{u}}

theorem Fos.ord (h : Fos d a) {z : ZFSet.{u}} (hz : z ∈ a) : ∃ o < d, z = o.toZFSet := by
  obtain ⟨o, h1, h2⟩ := Ordinal.mem_toZFSet_iff.mp (h.1 z hz); exact ⟨o, h1, h2.symm⟩

/-- A nonempty part below an ordinal has a last element. -/
theorem Fos.top (h : Fos d a) {l : Ordinal.{u}} (hl : l ≤ d) (hne : ∃ o < l, o.toZFSet ∈ a) : ∃ m < l, m.toZFSet ∈ a ∧ ∀ o < l, o.toZFSet ∈ a → o ≤ m := by
  obtain ⟨o, ho, k⟩ := hne
  rcases h.2 l.toZFSet (ozm.mpr (Order.lt_succ_iff.mpr hl)) with c | ⟨m, h1, h2, h3⟩
  · exact absurd (ozm.mpr ho) (c _ k)
  · obtain ⟨m, hm, rfl⟩ := h.ord h1
    refine ⟨m, ozm.mp h2, h1, fun o ho k => ?_⟩
    rcases h3 _ k (ozm.mpr ho) with c | c
    · exact (ozm.mp c).le
    · exact (Ordinal.toZFSet_injective c).le

theorem fos_of {a : ZFSet.{u}} (h : ∀ z ∈ a, z ∈ d.toZFSet) (k : ∀ l ≤ d, (∃ o < l, o.toZFSet ∈ a) → ∃ m < l, m.toZFSet ∈ a ∧ ∀ o < l, o.toZFSet ∈ a → o ≤ m) : Fos d a := by
  have od {z} (hz : z ∈ a) : ∃ o < d, z = o.toZFSet := by
    obtain ⟨o, h1, h2⟩ := Ordinal.mem_toZFSet_iff.mp (h z hz); exact ⟨o, h1, h2.symm⟩
  refine ⟨h, fun l hl => ?_⟩
  obtain ⟨l, hl', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hl
  by_cases c : ∃ o < l, o.toZFSet ∈ a
  · obtain ⟨m, h1, h2, h3⟩ := k l (Order.lt_succ_iff.mp hl') c
    refine .inr ⟨_, h2, ozm.mpr h1, fun z hz hl => ?_⟩
    obtain ⟨o, -, rfl⟩ := od hz
    rcases (h3 o (ozm.mp hl) hz).lt_or_eq with q | rfl
    · exact .inl (ozm.mpr q)
    · exact .inr rfl
  · refine .inl fun z hz hl => c ?_
    obtain ⟨o, -, rfl⟩ := od hz
    exact ⟨o, ozm.mp hl, hz⟩

/-- These sets are finite. -/
theorem Fos.fin (h : Fos d a) : {o : Ordinal.{u} | o.toZFSet ∈ a}.Finite := by
  have key (l : Ordinal.{u}) : l ≤ d → {o : Ordinal.{u} | o < l ∧ o.toZFSet ∈ a}.Finite := by
    induction l using WellFoundedLT.induction with
    | ind l ih =>
      intro hl
      by_cases c : ∃ o < l, o.toZFSet ∈ a
      · obtain ⟨m, h1, h2, h3⟩ := h.top hl c
        refine ((ih m h1 (h1.le.trans hl)).insert m).subset fun o ⟨h4, h5⟩ => ?_
        rcases (h3 o h4 h5).lt_or_eq with q | q
        · exact .inr ⟨q, h5⟩
        · exact .inl q
      · exact Set.finite_empty.subset fun o ho => c ⟨o, ho⟩
  refine (key d le_rfl).subset fun o ho => ?_
  obtain ⟨o', h1, h2⟩ := h.ord (show o.toZFSet ∈ a from ho)
  exact ⟨Ordinal.toZFSet_injective h2 ▸ h1, ho⟩

theorem fos_fin {s : Set Ordinal.{u}} (hs : s.Finite) (hd : ∀ o ∈ s, o < d) (h : ∀ z, z ∈ a ↔ ∃ o ∈ s, z = o.toZFSet) : Fos d a := by
  have mm {o : Ordinal.{u}} : o.toZFSet ∈ a ↔ o ∈ s := by
    rw [h]; exact ⟨fun ⟨o', k, e⟩ => Ordinal.toZFSet_injective e ▸ k, fun k => ⟨o, k, rfl⟩⟩
  refine fos_of (fun z hz => ?_) fun l hl ⟨o, h1, h2⟩ => ?_
  · obtain ⟨o, h1, rfl⟩ := (h z).mp hz; exact ozm.mpr (hd o h1)
  · obtain ⟨m, h3, h4⟩ := (hs.subset (inter_subset_left (t := Iio l))).exists_maximal ⟨o, mm.mp h2, h1⟩
    exact ⟨m, h3.2, mm.mpr h3.1, fun o k1 k2 => not_lt.mp fun c => not_le.mpr c (h4 ⟨mm.mp k2, k1⟩ c.le)⟩

/-- Two different sets have a last difference. -/
theorem lx_total (h : Fos d a) (k : Fos d b) (ne : a ≠ b) : Lx a b ∨ Lx b a := by
  let s : Set Ordinal.{u} := {o | o.toZFSet ∈ a ∧ ¬ o.toZFSet ∈ b ∨ o.toZFSet ∈ b ∧ ¬ o.toZFSet ∈ a}
  have fs : s.Finite := (h.fin.union k.fin).subset fun o ho => ho.elim (fun q => .inl q.1) fun q => .inr q.1
  have sn : s.Nonempty := by
    by_contra c
    refine ne (ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · obtain ⟨o, -, rfl⟩ := h.ord hz
      by_contra c'; exact c ⟨o, .inl ⟨hz, c'⟩⟩
    · obtain ⟨o, -, rfl⟩ := k.ord hz
      by_contra c'; exact c ⟨o, .inr ⟨hz, c'⟩⟩
  obtain ⟨m, hm, mx⟩ := fs.exists_maximal sn
  have ag (y : ZFSet.{u}) (hy : m.toZFSet ∈ y) (hab : y ∈ a ∨ y ∈ b) : y ∈ a ↔ y ∈ b := by
    obtain ⟨o, rfl⟩ : ∃ o : Ordinal.{u}, y = o.toZFSet := by
      rcases hab with q | q
      · obtain ⟨o, -, e⟩ := h.ord q; exact ⟨o, e⟩
      · obtain ⟨o, -, e⟩ := k.ord q; exact ⟨o, e⟩
    have l := ozm.mp hy
    have : o ∉ s := fun c => not_le.mpr l (mx c l.le)
    by_contra c
    refine this ?_
    by_cases ha : o.toZFSet ∈ a
    · exact .inl ⟨ha, fun q => c ⟨fun _ => q, fun _ => ha⟩⟩
    · exact .inr ⟨hab.resolve_left ha, ha⟩
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨_, h1, h2, fun y hy q => (ag y hy q.symm).symm⟩
  · exact .inl ⟨_, h1, h2, ag⟩

/-- **Each nonempty class has a first element.** -/
theorem lx_min (d : Ordinal.{u}) : ∀ P : ZFSet.{u} → Prop, (∃ a, Fos d a ∧ P a) → ∃ a, Fos d a ∧ P a ∧ ∀ b, Fos d b → P b → ¬ Lx b a := by
  classical
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro P ⟨a₀, h0, p0⟩
    by_cases em : P ∅
    · exact ⟨∅, ⟨fun z hz => absurd hz (ZFSet.notMem_empty z), fun _ _ => .inl fun z hz => absurd hz (ZFSet.notMem_empty z)⟩, em,
        fun b _ _ ⟨x, hx, _⟩ => ZFSet.notMem_empty x hx⟩
    have tops {a} (h : Fos d a) (p : P a) : ∃ m < d, m.toZFSet ∈ a ∧ ∀ o < d, o.toZFSet ∈ a → o ≤ m := by
      refine h.top le_rfl ?_
      by_contra c
      refine em ?_
      have : a = ∅ := (ZFSet.eq_empty a).mpr fun z hz => by
        obtain ⟨o, h1, rfl⟩ := h.ord hz; exact c ⟨o, h1, hz⟩
      exact this ▸ p
    let T : Set Ordinal.{u} := {m | m < d ∧ ∃ a, Fos d a ∧ P a ∧ m.toZFSet ∈ a ∧ ∀ o < d, o.toZFSet ∈ a → o ≤ m}
    have nT : T.Nonempty := by obtain ⟨m, h1, h2, h3⟩ := tops h0 p0; exact ⟨m, h1, a₀, h0, p0, h2, h3⟩
    let μ := WellFounded.min wellFounded_lt T nT
    have hμ : μ ∈ T := WellFounded.min_mem _ _ _
    have low {m} (hm : m ∈ T) : μ ≤ m := not_lt.mp (WellFounded.not_lt_min wellFounded_lt T hm)
    obtain ⟨μd, a₁, f1, p1, t1, t2⟩ := hμ
    -- the part below μ
    have cutF {a} (h : Fos d a) : Fos μ (ZFSet.sep (fun z => z ∈ μ.toZFSet) a) := by
      refine fos_fin (s := {o | o.toZFSet ∈ a ∧ o < μ}) (h.fin.subset fun o ho => ho.1) (fun o ho => ho.2) fun z => ?_
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨k1, k2⟩
        obtain ⟨o, -, rfl⟩ := h.ord k1; exact ⟨o, ⟨k1, ozm.mp k2⟩, rfl⟩
      · rintro ⟨o, ⟨k1, k2⟩, rfl⟩; exact ⟨k1, ozm.mpr k2⟩
    have cutE {a} (h : Fos d a) (m1 : μ.toZFSet ∈ a) (m2 : ∀ o < d, o.toZFSet ∈ a → o ≤ μ) : insert μ.toZFSet (ZFSet.sep (fun z => z ∈ μ.toZFSet) a) = a := by
      ext z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_sep]
      constructor
      · rintro (rfl | q); exacts [m1, q.1]
      · intro hz
        obtain ⟨o, h1, rfl⟩ := h.ord hz
        rcases (m2 o h1 hz).lt_or_eq with q | rfl
        · exact .inr ⟨hz, ozm.mpr q⟩
        · exact .inl rfl
    obtain ⟨b, b1, b2, b3⟩ := ih μ μd (fun b => P (insert μ.toZFSet b)) ⟨_, cutF f1, by rw [cutE f1 t1 t2]; exact p1⟩
    have ib {z} : z ∈ insert μ.toZFSet b ↔ z = μ.toZFSet ∨ z ∈ b := ZFSet.mem_insert_iff
    refine ⟨insert μ.toZFSet b, ?_, b2, fun a ha pa ⟨x, hx, nx, ag⟩ => ?_⟩
    · refine fos_fin (s := insert μ {o | o.toZFSet ∈ b}) (b1.fin.insert μ) ?_ fun z => ?_
      · rintro o (rfl | ho)
        · exact μd
        · exact (ozm.mp (b1.1 _ ho)).trans μd
      · rw [ib]
        constructor
        · rintro (rfl | q)
          · exact ⟨μ, .inl rfl, rfl⟩
          · obtain ⟨o, -, rfl⟩ := b1.ord q; exact ⟨o, .inr q, rfl⟩
        · rintro ⟨o, rfl | ho, rfl⟩; exacts [.inl rfl, .inr ho]
    · obtain ⟨m, k1, k2, k3⟩ := tops ha pa
      have l := low (show m ∈ T from ⟨k1, a, ha, pa, k2, k3⟩)
      have xl : ∃ o ≤ μ, x = o.toZFSet := by
        rcases ib.mp hx with rfl | q
        · exact ⟨μ, le_rfl, rfl⟩
        · obtain ⟨o, h1, rfl⟩ := b1.ord q; exact ⟨o, h1.le, rfl⟩
      obtain ⟨o, ho, rfl⟩ := xl
      rcases l.lt_or_eq with q | rfl
      · rcases ib.mp ((ag _ (ozm.mpr (ho.trans_lt q)) (.inl k2)).mp k2) with e | e
        · exact q.ne' (Ordinal.toZFSet_injective e)
        · exact lt_asymm q (ozm.mp (b1.1 _ e))
      · refine b3 _ (cutF ha) (by rw [cutE ha k2 k3]; exact pa) ?_
        have ob : o.toZFSet ∈ b := (ib.mp hx).resolve_left fun e => nx (e ▸ k2)
        refine ⟨_, ob, fun c => nx (ZFSet.mem_sep.mp c).1, fun y hy hab => ?_⟩
        rw [ZFSet.mem_sep]
        have yμ : y ∈ μ.toZFSet := hab.elim (fun c => (ZFSet.mem_sep.mp c).2) (b1.1 y)
        have ne : y ≠ μ.toZFSet := fun e => ZFSet.mem_irrefl _ (e ▸ yμ)
        have := ag y hy (hab.imp (fun c => (ZFSet.mem_sep.mp c).1) fun c => ib.mpr (.inr c))
        rw [ib] at this
        exact ⟨fun c => (this.mp c.1).resolve_left ne, fun c => ⟨this.mpr (.inr c), yμ⟩⟩
end Order

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld

-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlainRec; 429 of 568 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreTwoPlainProg

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The program is primitive recursive

Rational numbers are coded by numerator and denominator (`instance : Primcodable ℚ`). Comparison, midpoints, the lexicographic order of lists, the test `Data.Can` and the
insertion `Data.put` are primitive recursive; so is the function (k, n) ↦ `prog k tl n`, for the list `tl` of instructions (`prog_prim`).
-/

namespace LogicUnity.CoreTwo

open Primrec

set_option autoImplicit false

/-! ## Closure under quantifiers over lists -/

section lists

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem all_mem {f : α → List β} {p : α → β → Prop} (hf : Primrec f) (hp : PrimrecPred fun x : α × β => p x.1 x.2) : PrimrecPred fun a => ∀ b ∈ f a, p a b :=
  (PrimrecRel.forall_mem_list (R := fun b a => p a b) (hp.comp (Primrec.pair Primrec.snd Primrec.fst))).comp hf Primrec.id

theorem ex_mem {f : α → List β} {p : α → β → Prop} (hf : Primrec f) (hp : PrimrecPred fun x : α × β => p x.1 x.2) : PrimrecPred fun a => ∃ b ∈ f a, p a b :=
  (PrimrecRel.exists_mem_list (R := fun b a => p a b) (hp.comp (Primrec.pair Primrec.snd Primrec.fst))).comp hf Primrec.id

theorem filt {f : α → List β} {p : α → β → Prop} [∀ a b, Decidable (p a b)] (hf : Primrec f) (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    Primrec fun a => (f a).filter fun b => p a b := by
  haveI : DecidableRel fun (b : β) (a : α) => p a b := fun b a => inferInstance
  exact ((PrimrecRel.listFilter (R := fun b a => p a b) (hp.comp (Primrec.pair Primrec.snd Primrec.fst))).comp hf Primrec.id).of_eq fun a =>
    List.filter_congr fun b _ => decide_eq_decide.2 Iff.rfl

theorem memL {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ∈ g a :=
  (ex_mem (p := fun a b => b = f a) hg (Primrec.eq.comp Primrec.snd (hf.comp Primrec.fst))).of_eq fun a => by simp

theorem imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => p a → q a := (hp.not.or hq).of_eq fun a => by tauto

end lists

/-! ## Rational numbers -/

/-- p, n, b stand for (p − n)/b in lowest terms. -/
def Red (t : ℕ × ℕ × ℕ) : Prop := (t.1 = 0 ∨ t.2.1 = 0) ∧ 0 < t.2.2 ∧ ∀ d < t.2.2 + 1, (t.1 + t.2.1) % d = 0 ∧ t.2.2 % d = 0 → d = 1

theorem red_prim : PrimrecPred Red := by
  have p1 : Primrec fun t : ℕ × ℕ × ℕ => t.1 := Primrec.fst
  have p2 : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have p3 : Primrec fun t : ℕ × ℕ × ℕ => t.2.2 := Primrec.snd.comp Primrec.snd
  refine ((Primrec.eq.comp p1 (.const 0)).or (Primrec.eq.comp p2 (.const 0))).and ((Primrec.nat_lt.comp (.const 0) p3).and ?_)
  refine (all_mem (f := fun t : ℕ × ℕ × ℕ => List.range (t.2.2 + 1)) (p := fun t d => (t.1 + t.2.1) % d = 0 ∧ t.2.2 % d = 0 → d = 1)
    (Primrec.list_range.comp (Primrec.succ.comp p3)) ?_).of_eq fun t => by simp
  exact imp ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp (p1.comp .fst) (p2.comp .fst)) .snd) (.const 0)).and
    (Primrec.eq.comp (Primrec.nat_mod.comp (p3.comp .fst) .snd) (.const 0))) (Primrec.eq.comp .snd (.const 1))

theorem red_iff {t : ℕ × ℕ × ℕ} : Red t ↔ (t.1 = 0 ∨ t.2.1 = 0) ∧ 0 < t.2.2 ∧ Nat.Coprime (t.1 + t.2.1) t.2.2 := by
  refine and_congr_right fun _ => and_congr_right fun h => ⟨fun h1 => ?_, fun h1 d _ h2 => ?_⟩
  · exact h1 _ (Nat.lt_succ_of_le (Nat.gcd_le_right _ h)) ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _), Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩
  · exact Nat.eq_one_of_dvd_coprimes h1 (Nat.dvd_of_mod_eq_zero h2.1) (Nat.dvd_of_mod_eq_zero h2.2)

/-- The coordinates. -/
def co (q : ℚ) : ℕ × ℕ × ℕ := (q.num.toNat, (-q.num).toNat, q.den)

theorem co_red (q : ℚ) : Red (co q) := by
  refine red_iff.2 ⟨by show q.num.toNat = 0 ∨ (-q.num).toNat = 0; omega, q.den_pos, ?_⟩
  have : q.num.toNat + (-q.num).toNat = q.num.natAbs := by omega
  show Nat.Coprime (q.num.toNat + (-q.num).toNat) q.den
  rw [this]; exact q.reduced

/-- The value of a triple. -/
def va (t : ℕ × ℕ × ℕ) : ℚ := ((t.1 : ℤ) - (t.2.1 : ℤ) : ℤ) / ((t.2.2 : ℤ) : ℚ)

theorem va_co (q : ℚ) : va (co q) = q := by
  have : ((q.num.toNat : ℤ) - ((-q.num).toNat : ℤ)) = q.num := by omega
  show (((q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) = q
  rw [this]; exact_mod_cast q.num_div_den

theorem co_va {t : ℕ × ℕ × ℕ} (h : Red t) : co (va t) = t := by
  obtain ⟨p, n, b⟩ := t
  obtain ⟨h1, h2, h3⟩ := red_iff.1 h
  simp only at h1 h2 h3
  have hb : (0 : ℤ) < b := by exact_mod_cast h2
  have hc : ((p : ℤ) - n).natAbs.Coprime (b : ℤ).natAbs := by
    have : ((p : ℤ) - n).natAbs = p + n := by omega
    rw [this]; exact h3
  have e1 : (va (p, n, b)).num = (p : ℤ) - n := Rat.num_div_eq_of_coprime hb hc
  have e2 : ((va (p, n, b)).den : ℤ) = b := Rat.den_div_eq_of_coprime hb hc
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (va (p, n, b)).num.toNat = p; rw [e1]; omega
  · show (-(va (p, n, b)).num).toNat = n; rw [e1]; omega
  · show (va (p, n, b)).den = b; exact_mod_cast e2

noncomputable instance : DecidablePred Red := Classical.decPred _

def ratEquiv : ℚ ≃ {t // Red t} where
  toFun q := ⟨co q, co_red q⟩
  invFun t := va t.1
  left_inv := va_co
  right_inv t := Subtype.ext (co_va t.2)

noncomputable instance : Primcodable {t // Red t} := Primcodable.subtype red_prim

noncomputable instance : Primcodable ℚ := Primcodable.ofEquiv _ ratEquiv

theorem co_prim : Primrec co := (Primrec.subtype_val (hp := red_prim)).comp (Primrec.of_equiv (e := ratEquiv))

theorem prim_co {α : Type*} [Primcodable α] {f : α → ℚ} (h : Primrec fun a => co (f a)) : Primrec f :=
  (Primrec.of_equiv_iff ratEquiv).1 ((Primrec.subtype_val_iff (hp := red_prim)).1 h)

/-- The greatest common divisor by search. -/
theorem gcd_prim : Primrec₂ Nat.gcd := by
  have h : Primrec fun t : ℕ × ℕ => (t.1 + t.2).findGreatest fun d => t.1 % d = 0 ∧ t.2 % d = 0 :=
    Primrec.nat_findGreatest (Primrec.nat_add.comp .fst .snd) ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp .fst) .snd) (.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp .fst) .snd) (.const 0)))
  refine h.of_eq fun ⟨a, b⟩ => ?_
  show (a + b).findGreatest (fun d => a % d = 0 ∧ b % d = 0) = a.gcd b
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rfl
  · have hle : a.gcd b ≤ a + b := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · exact (Nat.gcd_le_left _ ha).trans (Nat.le_add_right _ _)
    have hg : a % a.gcd b = 0 ∧ b % a.gcd b = 0 := ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _), Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩
    refine le_antisymm ?_ (Nat.le_findGreatest hle hg)
    have := Nat.findGreatest_spec (P := fun d => a % d = 0 ∧ b % d = 0) hle hg
    exact Nat.le_of_dvd (Nat.gcd_pos_iff.2 (by omega)) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero this.1) (Nat.dvd_of_mod_eq_zero this.2))

/-- The value of a triple is a primitive recursive function. -/
theorem va_prim : Primrec va := by
  let r : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => if t.2.2 = 0 then (0, 0, 1) else
    ((t.1 - t.2.1) / Nat.gcd ((t.1 - t.2.1) + (t.2.1 - t.1)) t.2.2, (t.2.1 - t.1) / Nat.gcd ((t.1 - t.2.1) + (t.2.1 - t.1)) t.2.2,
      t.2.2 / Nat.gcd ((t.1 - t.2.1) + (t.2.1 - t.1)) t.2.2)
  have p1 : Primrec fun t : ℕ × ℕ × ℕ => t.1 - t.2.1 := Primrec.nat_sub.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have p2 : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 - t.1 := Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have p3 : Primrec fun t : ℕ × ℕ × ℕ => t.2.2 := Primrec.snd.comp Primrec.snd
  have pg : Primrec fun t : ℕ × ℕ × ℕ => Nat.gcd ((t.1 - t.2.1) + (t.2.1 - t.1)) t.2.2 := gcd_prim.comp (Primrec.nat_add.comp p1 p2) p3
  have hr : Primrec r := Primrec.ite (Primrec.eq.comp p3 (.const 0)) (.const _) (.pair (Primrec.nat_div.comp p1 pg) (.pair (Primrec.nat_div.comp p2 pg) (Primrec.nat_div.comp p3 pg)))
  refine prim_co (hr.of_eq fun ⟨p, n, b⟩ => ?_)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · show (0, 0, 1) = co (va (p, n, 0))
    have : va (p, n, 0) = 0 := by simp [va]
    rw [this]; rfl
  · show (if b = 0 then _ else _) = _
    rw [if_neg hb.ne']
    set x := p - n with hx
    set y := n - p with hy
    set g := Nat.gcd (x + y) b with hg
    have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ hb
    have gb : g ∣ b := Nat.gcd_dvd_right _ _
    have gx : g ∣ x ∧ g ∣ y := by
      have := Nat.gcd_dvd_left (x + y) b
      rcases (by omega : x = 0 ∨ y = 0) with h | h
      · rw [h, Nat.zero_add] at this
        exact ⟨h ▸ dvd_zero _, by rw [hg, h, Nat.zero_add]; exact this⟩
      · rw [h, Nat.add_zero] at this
        exact ⟨by rw [hg, h, Nat.add_zero]; exact this, h ▸ dvd_zero _⟩
    obtain ⟨x', ex⟩ := gx.1
    obtain ⟨y', ey⟩ := gx.2
    obtain ⟨b', eb⟩ := gb
    have hR : Red (x', y', b') := by
      refine red_iff.2 ⟨?_, ?_, ?_⟩
      · rcases (by omega : x = 0 ∨ y = 0) with h | h
        · exact Or.inl ((Nat.mul_eq_zero.1 (ex.symm.trans h)).resolve_left g0.ne')
        · exact Or.inr ((Nat.mul_eq_zero.1 (ey.symm.trans h)).resolve_left g0.ne')
      · exact Nat.pos_of_ne_zero fun h => hb.ne' (by rw [eb]; simp only at h; rw [h, Nat.mul_zero])
      · have := Nat.coprime_div_gcd_div_gcd (m := x + y) (n := b) g0
        rw [← hg] at this
        have e1 : (x + y) / g = x' + y' := Nat.div_eq_of_eq_mul_right g0 (by rw [Nat.mul_add, ← ex, ← ey])
        have e2 : b / g = b' := Nat.div_eq_of_eq_mul_right g0 eb
        rw [e1, e2] at this; exact this
    have e : va (p, n, b) = va (x', y', b') := by
      have h1 : ((p : ℤ) - n : ℤ) = g * ((x' : ℤ) - y') := by
        have : ((p : ℤ) - n : ℤ) = (x : ℤ) - y := by omega
        rw [this, ex, ey]; push_cast; ring
      have h2 : (b : ℤ) = g * b' := by exact_mod_cast eb
      show (((p : ℤ) - n : ℤ) : ℚ) / ((b : ℤ) : ℚ) = (((x' : ℤ) - y' : ℤ) : ℚ) / ((b' : ℤ) : ℚ)
      rw [h1, h2, Int.cast_mul, Int.cast_mul]
      exact mul_div_mul_left _ _ (by exact_mod_cast g0.ne')
    rw [e, co_va hR, Nat.div_eq_of_eq_mul_right g0 ex, Nat.div_eq_of_eq_mul_right g0 ey, Nat.div_eq_of_eq_mul_right g0 eb]

theorem rat_eq (q : ℚ) : q = ((co q).1 - (co q).2.1 : ℚ) / (co q).2.2 := by
  have := va_co q
  unfold va at this
  push_cast at this
  exact this.symm

section co

variable {α : Type*} [Primcodable α] {f g : α → ℚ} (hf : Primrec f) (hg : Primrec g)

include hf

theorem c1 : Primrec fun a => (co (f a)).1 := Primrec.fst.comp (co_prim.comp hf)

theorem c2 : Primrec fun a => (co (f a)).2.1 := (Primrec.fst.comp Primrec.snd).comp (co_prim.comp hf)

theorem c3 : Primrec fun a => (co (f a)).2.2 := (Primrec.snd.comp Primrec.snd).comp (co_prim.comp hf)

include hg

theorem ltQ : PrimrecPred fun a => f a < g a := by
  refine (Primrec.nat_lt.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (c1 hf) (c3 hg)) (Primrec.nat_mul.comp (c2 hg) (c3 hf)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (c1 hg) (c3 hf)) (Primrec.nat_mul.comp (c2 hf) (c3 hg)))).of_eq fun a => ?_
  have h1 : (0 : ℚ) < (co (f a)).2.2 := by exact_mod_cast (f a).den_pos
  have h2 : (0 : ℚ) < (co (g a)).2.2 := by exact_mod_cast (g a).den_pos
  conv_rhs => rw [rat_eq (f a), rat_eq (g a), div_lt_div_iff₀ h1 h2]
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem leQ : PrimrecPred fun a => f a ≤ g a := (ltQ hg hf).not.of_eq fun a => not_lt

theorem midQ : Primrec fun a => (f a + g a) / 2 := by
  have h := va_prim.comp (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (c1 hf) (c3 hg)) (Primrec.nat_mul.comp (c1 hg) (c3 hf)))
    (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (c2 hf) (c3 hg)) (Primrec.nat_mul.comp (c2 hg) (c3 hf)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (c3 hf) (c3 hg)))))
  refine h.of_eq fun a => ?_
  have h1 : ((co (f a)).2.2 : ℚ) ≠ 0 := by exact_mod_cast (f a).den_pos.ne'
  have h2 : ((co (g a)).2.2 : ℚ) ≠ 0 := by exact_mod_cast (g a).den_pos.ne'
  conv_rhs => rw [rat_eq (f a), rat_eq (g a)]
  unfold va
  push_cast
  field_simp
  ring

omit hg in
theorem predQ : Primrec fun a => f a - 1 := by
  have h := va_prim.comp (Primrec.pair (c1 hf) (Primrec.pair (Primrec.nat_add.comp (c2 hf) (c3 hf)) (c3 hf)))
  refine h.of_eq fun a => ?_
  have h1 : ((co (f a)).2.2 : ℚ) ≠ 0 := by exact_mod_cast (f a).den_pos.ne'
  conv_rhs => rw [rat_eq (f a)]
  unfold va
  push_cast
  field_simp
  ring

end co

theorem castQ : Primrec fun n : ℕ => (n : ℚ) :=
  (va_prim.comp (Primrec.pair Primrec.id (Primrec.const (0, 1)))).of_eq fun n => by simp [va]

/-! ## Lists of rational numbers -/

theorem lt_iff_take : ∀ l l' : List ℚ, l < l' ↔ ∃ n < l'.length, l.take n = l'.take n ∧ (l.length = n ∨ n < l.length ∧ l.getD n 0 < l'.getD n 0)
  | l, [] => by simp
  | [], b :: l' => by simp [List.nil_lt_cons]
  | a :: l, b :: l' => by
    rw [List.cons_lt_cons_iff, lt_iff_take l l']
    constructor
    · rintro (h | ⟨rfl, n, h1, h2, h3⟩)
      · exact ⟨0, by simp, rfl, Or.inr ⟨by simp, by simpa using h⟩⟩
      · exact ⟨n + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
    · rintro ⟨n, h1, h2, h3⟩
      cases n with
      | zero => exact Or.inl (by simpa using h3)
      | succ n =>
        obtain ⟨h4, h5⟩ : a = b ∧ l.take n = l'.take n := by simpa using h2
        exact Or.inr ⟨h4, n, by simpa using h1, h5, by simpa using h3⟩

section

variable {α : Type*} [Primcodable α] {f g : α → List ℚ} (hf : Primrec f) (hg : Primrec g)

include hf

theorem sortedL : PrimrecPred fun a => (f a).Pairwise (· ≥ ·) := by
  refine (all_mem (f := fun a => List.range (f a).length) (p := fun a i => ∀ j ∈ List.range i, (f a).getD i 0 ≤ (f a).getD j 0)
    (Primrec.list_range.comp (Primrec.list_length.comp hf)) (all_mem (f := fun x : α × ℕ => List.range x.2) (p := fun x j => (f x.1).getD x.2 0 ≤ (f x.1).getD j 0)
      (Primrec.list_range.comp Primrec.snd) (leQ ((Primrec.list_getD 0).comp (hf.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        ((Primrec.list_getD 0).comp (hf.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))).of_eq fun a => ?_
  rw [List.pairwise_iff_getElem]
  simp only [List.mem_range]
  constructor
  · intro h i j hi hj hij
    have := h j hj i hij
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
  · intro h j hj i hij
    have hi := hij.trans hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact h i j hi hj hij

include hg

theorem ltL : PrimrecPred fun a => f a < g a := by
  have a1 : Primrec fun x : α × ℕ => f x.1 := hf.comp Primrec.fst
  have a2 : Primrec fun x : α × ℕ => g x.1 := hg.comp Primrec.fst
  refine (ex_mem (f := fun a => List.range (g a).length) (p := fun a n => (f a).take n = (g a).take n ∧ ((f a).length = n ∨ n < (f a).length ∧ (f a).getD n 0 < (g a).getD n 0))
    (Primrec.list_range.comp (Primrec.list_length.comp hg)) ((Primrec.eq.comp (Primrec.list_take.comp Primrec.snd a1) (Primrec.list_take.comp Primrec.snd a2)).and
      ((Primrec.eq.comp (Primrec.list_length.comp a1) Primrec.snd).or ((Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp a1)).and
        (ltQ ((Primrec.list_getD 0).comp a1 Primrec.snd) ((Primrec.list_getD 0).comp a2 Primrec.snd)))))).of_eq fun a => ?_
  rw [lt_iff_take]; simp only [List.mem_range]

theorem leL : PrimrecPred fun a => f a ≤ g a := (ltL hg hf).not.of_eq fun _ => not_lt

end

/-! ## Data and instructions -/

def dataEquiv : Data ≃ List ℚ × List (ℚ × List ℚ) × List (ℚ × ℚ) × List (List ℚ) where
  toFun D := ⟨D.pts, D.g1, D.g2, D.old⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Primcodable Data := Primcodable.ofEquiv _ dataEquiv

noncomputable instance : Primcodable Instr := Primcodable.ofEquiv _ instrEquiv

theorem d_pts : Primrec Data.pts := Primrec.fst.comp (Primrec.of_equiv (e := dataEquiv))

theorem d_g1 : Primrec Data.g1 := (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := dataEquiv))

theorem d_g2 : Primrec Data.g2 := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := dataEquiv))

theorem d_old : Primrec Data.old := (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := dataEquiv))

theorem i_rule : Primrec Instr.rule := Primrec.fst.comp (Primrec.of_equiv (e := instrEquiv))

theorem i_d : Primrec Instr.d := (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := instrEquiv))

theorem i_G : Primrec Instr.G := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := instrEquiv))

theorem i_F : Primrec Instr.F := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp (Primrec.of_equiv (e := instrEquiv))

theorem i_T : Primrec Instr.T := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp (Primrec.of_equiv (e := instrEquiv))

theorem i_b : Primrec Instr.b := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp (Primrec.of_equiv (e := instrEquiv))

theorem i_a : Primrec Instr.a := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp (Primrec.of_equiv (e := instrEquiv))

section tests

variable {α : Type*} [Primcodable α] {D : α → Data} (hD : Primrec D)

include hD

theorem r1P {x : α → ℚ} {l : α → List ℚ} (hx : Primrec x) (hl : Primrec l) : PrimrecPred fun a => (D a).R1 (x a) (l a) := by
  refine (all_mem (p := fun a y => y ∈ (D a).pts) hl (memL .snd (d_pts.comp (hD.comp .fst)))).and ((sortedL hl).and
    ((ltL (Primrec.list_cons.comp hx (.const [])) hl).and (ex_mem (f := fun a => (D a).g1) (p := fun a p => p.1 = x a ∧ l a ≤ p.2) (d_g1.comp hD) ?_)))
  exact (Primrec.eq.comp (Primrec.fst.comp .snd) (hx.comp .fst)).and (leL (hl.comp .fst) (Primrec.snd.comp .snd))

theorem g2P {x y : α → ℚ} (hx : Primrec x) (hy : Primrec y) : PrimrecPred fun a => (x a, y a) ∈ (D a).g2 := memL (.pair hx hy) (d_g2.comp hD)

theorem viaP {F : α → List ℚ} {x g : α → ℚ} (hF : Primrec F) (hx : Primrec x) (hg : Primrec g) : PrimrecPred fun a => (D a).Via (F a) (x a) (g a) :=
  ex_mem (p := fun a y => (x a = y ∨ (x a, y) ∈ (D a).g2) ∧ (y, g a) ∈ (D a).g2) hF
    (((Primrec.eq.comp (hx.comp .fst) .snd).or (g2P (hD.comp .fst) (hx.comp .fst) .snd)).and (g2P (hD.comp .fst) .snd (hg.comp .fst)))

end tests

/-- Data and an instruction. -/
abbrev DI := Data × Instr

section di

variable {α : Type*} [Primcodable α] {h : α → DI} (H : Primrec h)

include H

theorem hD : Primrec fun a => (h a).1 := Primrec.fst.comp H

theorem hP : Primrec fun a => (h a).1.pts := d_pts.comp (hD H)

theorem hr : Primrec fun a => (h a).2.rule := i_rule.comp (Primrec.snd.comp H)

theorem hd : Primrec fun a => (h a).2.d := i_d.comp (Primrec.snd.comp H)

theorem hG : Primrec fun a => (h a).2.G := i_G.comp (Primrec.snd.comp H)

theorem hF : Primrec fun a => (h a).2.F := i_F.comp (Primrec.snd.comp H)

theorem hT : Primrec fun a => (h a).2.T := i_T.comp (Primrec.snd.comp H)

theorem hb : Primrec fun a => (h a).2.b := i_b.comp (Primrec.snd.comp H)

theorem ha : Primrec fun a => (h a).2.a := i_a.comp (Primrec.snd.comp H)

omit H in
theorem sgl {f : α → ℚ} (hf : Primrec f) : Primrec fun a => [f a] := Primrec.list_cons.comp hf (.const [])

end di

theorem incL {α : Type*} [Primcodable α] {f : α → List ℚ} (hf : Primrec f) : PrimrecPred fun a => (f a).Pairwise (· < ·) := by
  refine (all_mem (f := fun a => List.range (f a).length) (p := fun a i => ∀ j ∈ List.range i, (f a).getD j 0 < (f a).getD i 0)
    (Primrec.list_range.comp (Primrec.list_length.comp hf)) (all_mem (f := fun x : α × ℕ => List.range x.2) (p := fun x j => (f x.1).getD j 0 < (f x.1).getD x.2 0)
      (Primrec.list_range.comp Primrec.snd) (ltQ ((Primrec.list_getD 0).comp (hf.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        ((Primrec.list_getD 0).comp (hf.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))))).of_eq fun a => ?_
  rw [List.pairwise_iff_getElem]
  simp only [List.mem_range]
  constructor
  · intro h i j hi hj hij
    have := h j hj i hij
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
  · intro h j hj i hij
    have hi := hij.trans hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact h i j hi hj hij

theorem p_id : Primrec fun x : DI => x := Primrec.id

theorem p_f {β : Type*} [Primcodable β] : Primrec fun x : DI × β => x.1 := Primrec.fst

theorem p_ff {β γ : Type*} [Primcodable β] [Primcodable γ] : Primrec fun x : (DI × β) × γ => x.1.1 := Primrec.fst.comp Primrec.fst

theorem fitsT : PrimrecPred fun x : DI => ∀ t ∈ x.2.T, (∀ y ∈ t, y ∈ x.2.F ∨ y ∈ x.2.G) ∧ t.Pairwise (· ≥ ·) := by
  refine all_mem (p := fun (x : DI) t => (∀ y ∈ t, y ∈ x.2.F ∨ y ∈ x.2.G) ∧ t.Pairwise (· ≥ ·)) (hT p_id) (PrimrecPred.and ?_ (sortedL .snd))
  exact all_mem (f := fun x : DI × List ℚ => x.2) (p := fun x y => y ∈ x.1.2.F ∨ y ∈ x.1.2.G) .snd ((memL .snd (hF p_ff)).or (memL .snd (hG p_ff)))

theorem fitsP : PrimrecPred fun x : DI => x.1.Fits x.2 :=
  (all_mem (p := fun (x : DI) g => g ∈ x.1.pts) (hG p_id) (memL .snd (hP p_f))).and
    ((all_mem (p := fun (x : DI) g => g ∈ x.1.pts) (hF p_id) (memL .snd (hP p_f))).and (fitsT.and (incL (hG p_id))))

theorem below : PrimrecPred fun x : DI => ∀ y ∈ x.2.F, y < x.2.d := all_mem (p := fun (x : DI) y => y < x.2.d) (hF p_id) (ltQ .snd (hd p_f))

theorem rule0 : PrimrecPred fun x : DI => x.1.R1 x.2.d x.2.b ∧ (∀ g ∈ x.2.G, x.2.d ≤ g ∧ [g] < x.2.b) ∧ (∀ t ∈ x.2.T, t < x.2.b) ∧ ∀ y ∈ x.2.F, y < x.2.d :=
  (r1P (hD p_id) (hd p_id) (hb p_id)).and ((all_mem (p := fun (x : DI) g => x.2.d ≤ g ∧ [g] < x.2.b) (hG p_id) ((leQ (hd p_f) .snd).and (ltL (sgl .snd) (hb p_f)))).and
    ((all_mem (p := fun (x : DI) t => t < x.2.b) (hT p_id) (ltL .snd (hb p_f))).and below))

theorem srcP : PrimrecPred fun x : DI => ∀ y ∈ x.1.pts, ∀ g ∈ x.2.G, (y, x.2.d) ∈ x.1.g2 ∧ (y, g) ∈ x.1.g2 → x.1.Via x.2.F y g := by
  refine all_mem (p := fun (x : DI) y => ∀ g ∈ x.2.G, (y, x.2.d) ∈ x.1.g2 ∧ (y, g) ∈ x.1.g2 → x.1.Via x.2.F y g) (hP p_id) ?_
  refine all_mem (f := fun z : DI × ℚ => z.1.2.G) (p := fun z g => (z.2, z.1.2.d) ∈ z.1.1.g2 ∧ (z.2, g) ∈ z.1.1.g2 → z.1.1.Via z.1.2.F z.2 g) (hG p_f) ?_
  have y : Primrec fun z : (DI × ℚ) × ℚ => z.1.2 := Primrec.snd.comp .fst
  exact imp ((g2P (hD p_ff) y (hd p_ff)).and (g2P (hD p_ff) y .snd)) (viaP (hD p_ff) (hF p_ff) y .snd)

theorem rule1 : PrimrecPred fun x : DI => (x.2.d, x.2.a) ∈ x.1.g2 ∧ (∀ g ∈ x.2.G, x.2.d ≤ g ∧ g < x.2.a) ∧ (∀ y ∈ x.2.F, y < x.2.d) ∧
    ∀ y ∈ x.1.pts, ∀ g ∈ x.2.G, (y, x.2.d) ∈ x.1.g2 ∧ (y, g) ∈ x.1.g2 → x.1.Via x.2.F y g :=
  (g2P (hD p_id) (hd p_id) (ha p_id)).and ((all_mem (p := fun (x : DI) g => x.2.d ≤ g ∧ g < x.2.a) (hG p_id) ((leQ (hd p_f) .snd).and (ltQ .snd (ha p_f)))).and
    (below.and srcP))

theorem gapP : PrimrecPred fun x : DI => ∀ g ∈ x.2.G, g < x.2.a ∧ ∀ z ∈ x.2.b, z < x.2.a → z < g := by
  refine all_mem (p := fun (x : DI) g => g < x.2.a ∧ ∀ z ∈ x.2.b, z < x.2.a → z < g) (hG p_id) ((ltQ .snd (ha p_f)).and ?_)
  exact all_mem (f := fun z : DI × ℚ => z.1.2.b) (p := fun z y => y < z.1.2.a → y < z.2) (hb p_f) (imp (ltQ .snd (ha p_ff)) (ltQ .snd (Primrec.snd.comp .fst)))

theorem rule2 : PrimrecPred fun x : DI => x.2.b ∈ x.1.old ∧ x.2.a ∈ x.2.b ∧ (x.2.a, x.2.d) ∈ x.1.g2 ∧
    (∀ g ∈ x.2.G, g < x.2.a ∧ ∀ z ∈ x.2.b, z < x.2.a → z < g) ∧ ∀ y ∈ x.2.F, y ∈ x.2.b ∧ y < x.2.a :=
  (memL (hb p_id) (d_old.comp (hD p_id))).and ((memL (ha p_id) (hb p_id)).and ((g2P (hD p_id) (ha p_id) (hd p_id)).and (gapP.and
    (all_mem (p := fun (x : DI) y => y ∈ x.2.b ∧ y < x.2.a) (hF p_id) ((memL .snd (hb p_f)).and (ltQ .snd (ha p_f)))))))

theorem ruleP : PrimrecPred fun x : DI => x.1.Rule x.2 := by
  refine (((Primrec.eq.comp (hr p_id) (.const 0)).and rule0).or (((Primrec.eq.comp (hr p_id) (.const 1)).and rule1).or ((Primrec.eq.comp (hr p_id) (.const 2)).and rule2))).of_eq
    fun ⟨D, i⟩ => ?_
  obtain ⟨r, d, G, F, T, b, a⟩ := i
  match r with
  | 0 => exact ⟨fun h => (h.resolve_right fun h => h.elim (fun h => absurd h.1 (by simp)) fun h => absurd h.1 (by simp)).2, fun h => Or.inl ⟨rfl, h⟩⟩
  | 1 => exact ⟨fun h => ((h.resolve_left fun h => absurd h.1 (by simp)).resolve_right fun h => absurd h.1 (by simp)).2, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  | 2 => exact ⟨fun h => ((h.resolve_left fun h => absurd h.1 (by simp)).resolve_left fun h => absurd h.1 (by simp)).2, fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩
  | n + 3 =>
    refine ⟨fun h => ?_, fun h => h.elim⟩
    rcases h with h | h | h
    all_goals exact absurd (show n + 3 = _ from h.1) (by omega)

/-- **The test is primitive recursive.** -/
theorem canP : PrimrecPred fun x : DI => x.1.Can x.2 := fitsP.and ruleP

/-! ## The insertion -/

theorem lowP : Primrec fun x : DI => x.1.low x.2.d := by
  have h1 : Primrec fun x : DI => x.1.pts.filter (· < x.2.d) := filt (p := fun (x : DI) (y : ℚ) => y < x.2.d) (hP p_id) (ltQ .snd (hd p_f))
  have h2 : Primrec₂ fun (_ : DI) (p : ℚ × ℚ) => max p.1 p.2 := by
    refine (Primrec.ite (leQ (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).of_eq fun x => ?_
    exact (max_def _ _).symm
  exact Primrec.list_foldr h1 (predQ (hd p_id)) h2

theorem placeP {α : Type*} [Primcodable α] {h : α → DI} (H : Primrec h) {x : α → ℚ} (hx : Primrec x) : Primrec fun a => (h a).1.place (h a).2 (x a) := by
  have : Primrec fun y : DI × ℚ => y.1.1.place y.1.2 y.2 := by
    refine Primrec.ite (memL .snd (hG p_f)) ?_ .snd
    exact Primrec.nat_iterate (Primrec.succ.comp (Primrec.list_idxOf.comp .snd (hG p_f))) (lowP.comp .fst) (midQ .snd (hd p_ff))
  exact this.comp (Primrec.pair H hx)

theorem putP : Primrec fun x : DI => x.1.put x.2 := by
  have mapG : Primrec fun x : DI => x.2.G.map (x.1.place x.2) := Primrec.list_map (hG p_id) (placeP p_f .snd)
  have p1 : Primrec fun x : DI => x.1.pts ++ x.2.G.map (x.1.place x.2) := Primrec.list_append.comp (hP p_id) mapG
  have tg : Primrec fun x : DI => x.2.T ++ x.2.G.map fun h => [h] := Primrec.list_append.comp (hT p_id) (Primrec.list_map (hG p_id) (sgl .snd))
  have g : Primrec fun z : (DI × ℚ) × ℚ => z.1.2 := Primrec.snd.comp .fst
  have g1a : Primrec fun x : DI => x.2.G.flatMap fun g => ((x.2.T ++ x.2.G.map fun h => [h]).filter fun t => x.1.R1 g t).map fun t => (x.1.place x.2 g, t.map (x.1.place x.2)) := by
    refine Primrec.list_flatMap (hG p_id) ?_
    refine Primrec.list_map (f := fun y : DI × ℚ => (y.1.2.T ++ y.1.2.G.map fun h => [h]).filter fun t => y.1.1.R1 y.2 t)
      (filt (p := fun (y : DI × ℚ) t => y.1.1.R1 y.2 t) (tg.comp .fst) (r1P (hD p_ff) (Primrec.snd.comp .fst) .snd)) ?_
    exact Primrec.pair (placeP p_ff (Primrec.snd.comp .fst)) (Primrec.list_map .snd (placeP (p_ff.comp .fst) .snd))
  have g1b : Primrec fun x : DI => (x.2.G.filter fun g => x.2.rule = 1 ∧ x.1.R1 g [x.2.a]).flatMap fun g =>
      (x.1.place x.2 g, [x.2.d]) :: (x.1.g1.filter fun p => p.1 = x.2.d).map fun p => (x.1.place x.2 g, p.2) := by
    refine Primrec.list_flatMap (filt (p := fun (x : DI) g => x.2.rule = 1 ∧ x.1.R1 g [x.2.a]) (hG p_id)
      ((Primrec.eq.comp (hr p_f) (.const 1)).and (r1P (hD p_f) .snd (sgl (ha p_f))))) ?_
    refine Primrec.list_cons.comp (show Primrec fun y : DI × ℚ => (y.1.1.place y.1.2 y.2, [y.1.2.d]) from Primrec.pair (placeP p_f .snd) (sgl (hd p_f))) ?_
    refine Primrec.list_map (f := fun y : DI × ℚ => y.1.1.g1.filter fun p : ℚ × List ℚ => p.1 = y.1.2.d)
      (filt (p := fun (y : DI × ℚ) (p : ℚ × List ℚ) => p.1 = y.1.2.d) (d_g1.comp (hD p_f)) (Primrec.eq.comp (Primrec.fst.comp .snd) (hd p_ff))) ?_
    exact Primrec.pair (placeP p_ff (Primrec.snd.comp .fst)) (Primrec.snd.comp .snd)
  have g2a : Primrec fun x : DI => x.2.G.flatMap fun g => (x.1.pts.filter fun y => x.1.Via x.2.F y g).map fun y => (y, x.1.place x.2 g) := by
    refine Primrec.list_flatMap (hG p_id) ?_
    refine Primrec.list_map (f := fun y : DI × ℚ => y.1.1.pts.filter fun z => y.1.1.Via y.1.2.F z y.2)
      (filt (p := fun (y : DI × ℚ) z => y.1.1.Via y.1.2.F z y.2) (hP p_f) (viaP (hD p_ff) (hF p_ff) .snd g)) ?_
    exact Primrec.pair .snd (placeP p_ff g)
  have g2b : Primrec fun x : DI => x.2.G.flatMap fun g => (x.2.G.filter fun h => (g, h) ∈ x.1.g2).map fun h => (x.1.place x.2 g, x.1.place x.2 h) := by
    refine Primrec.list_flatMap (hG p_id) ?_
    refine Primrec.list_map (f := fun y : DI × ℚ => y.1.2.G.filter fun h => (y.2, h) ∈ y.1.1.g2)
      (filt (p := fun (y : DI × ℚ) h => (y.2, h) ∈ y.1.1.g2) (hG p_f) (g2P (hD p_ff) g .snd)) ?_
    exact Primrec.pair (placeP p_ff g) (placeP p_ff .snd)
  refine (Primrec.of_equiv_iff dataEquiv).1 ?_
  exact Primrec.pair p1 (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp (d_g1.comp (hD p_id)) g1a) g1b)
    (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp (d_g2.comp (hD p_id)) g2a) g2b) (Primrec.list_cons.comp p1 (d_old.comp (hD p_id)))))

/-! ## The stages -/

theorem chainP : Primrec Data.chain := by
  have p : Primrec fun k : ℕ => (List.range k).flatMap fun j : ℕ => (List.range j).map fun i : ℕ => ((i : ℚ), (j : ℚ)) :=
    Primrec.list_flatMap Primrec.list_range (Primrec.list_map (f := fun y : ℕ × ℕ => List.range y.2) (Primrec.list_range.comp .snd)
      (Primrec.pair (castQ.comp .snd) (castQ.comp (Primrec.snd.comp .fst))))
  have z : Primrec fun k : ℕ => (List.range k).map fun i : ℕ => (i : ℚ) := Primrec.list_map Primrec.list_range (castQ.comp .snd)
  refine (Primrec.of_equiv_iff dataEquiv).1 ?_
  exact Primrec.pair z (Primrec.pair (Primrec.list_map p (Primrec.pair (Primrec.fst.comp .snd) (sgl (Primrec.snd.comp .snd)))) (Primrec.pair p (Primrec.list_cons.comp z (.const []))))

/-- A list of instructions in which each one returns. -/
noncomputable def tl (n : ℕ) : Instr := (Encodable.decode (α := Instr) n.unpair.1).getD ⟨0, 0, [], [], [], [], 0⟩

theorem tl_often (i : Instr) (n : ℕ) : ∃ m ≥ n, tl m = i := ⟨Nat.pair (Encodable.encode i) n, Nat.right_le_pair _ n, by simp [tl]⟩

theorem tlP : Primrec tl := Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (.const _)

/-- One step of the program. -/
def stp (x : DI) : Data := if x.1.Can x.2 then x.1.put x.2 else x.1

theorem stpP : Primrec stp := Primrec.ite canP putP .fst

theorem prog_rec (k : ℕ) (e : ℕ → Instr) (n : ℕ) : prog k e n = Nat.rec (Data.chain k) (fun n D => stp (D, e n)) n := by
  induction n with
  | zero => rfl
  | succ n ih => show _ = stp (_, e n); rw [← ih]; rfl

/-- **The program is primitive recursive, uniformly in k.** -/
theorem prog_prim : Primrec fun p : ℕ × ℕ => prog p.1 tl p.2 := by
  have h : Primrec₂ fun (_ : ℕ × ℕ) (q : ℕ × Data) => stp (q.2, tl q.1) :=
    stpP.comp (Primrec.pair (Primrec.snd.comp Primrec.snd) (tlP.comp (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec' Primrec.snd (chainP.comp Primrec.fst) h).of_eq fun p => (prog_rec p.1 tl p.2).symm

/-! ## The coded orders -/

/-- The code of a list, by the coding of rational numbers above. -/
noncomputable def cd (l : List ℚ) : ℕ := @Encodable.encode _ Primcodable.toEncodable l

/-- The list with a given code. -/
noncomputable def dl (m : ℕ) : List ℚ := (@Encodable.decode (List ℚ) Primcodable.toEncodable m).getD []

theorem cdP : Primrec cd := Primrec.encode

theorem dlP : Primrec dl := Primrec.option_getD.comp Primrec.decode (.const _)

theorem dl_en (l : List ℚ) : dl (cd l) = l := by simp [dl, cd]

/-- a codes a sum of C_k^∞: a pair of the first stage that contains all its terms, and of the code of the list. -/
def Fld (k a : ℕ) : Prop := cd (dl a.unpair.2) = a.unpair.2 ∧ (dl a.unpair.2).Pairwise (· ≥ ·) ∧ (∀ x ∈ dl a.unpair.2, x ∈ (prog k tl a.unpair.1).pts) ∧
  ∀ m ∈ List.range a.unpair.1, ¬ ∀ x ∈ dl a.unpair.2, x ∈ (prog k tl m).pts

/-- The coded order. -/
def Rk (k a b : ℕ) : Prop := Fld k a ∧ Fld k b ∧ dl a.unpair.2 ≤ dl b.unpair.2

theorem fldP {α : Type*} [Primcodable α] {k a : α → ℕ} (hk : Primrec k) (ha : Primrec a) : PrimrecPred fun x => Fld (k x) (a x) := by
  have a2 : Primrec fun x => (a x).unpair.2 := Primrec.snd.comp (Primrec.unpair.comp ha)
  have a1 : Primrec fun x => (a x).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp ha)
  have l := dlP.comp a2
  have h : PrimrecPred fun y : (ℕ × ℕ) × List ℚ => ∀ x ∈ y.2, x ∈ (prog y.1.1 tl y.1.2).pts :=
    all_mem (f := fun y : (ℕ × ℕ) × List ℚ => y.2) (p := fun y x => x ∈ (prog y.1.1 tl y.1.2).pts) .snd (memL .snd (d_pts.comp (prog_prim.comp (Primrec.fst.comp .fst))))
  exact (Primrec.eq.comp (cdP.comp l) a2).and ((sortedL l).and ((h.comp (Primrec.pair (Primrec.pair hk a1) l)).and
    (all_mem (p := fun x m => ¬ ∀ y ∈ dl (a x).unpair.2, y ∈ (prog (k x) tl m).pts) (Primrec.list_range.comp a1)
      (h.comp (Primrec.pair (Primrec.pair (hk.comp .fst) .snd) (l.comp .fst))).not)))

/-- **The coded orders are primitive recursive, uniformly in k.** -/
theorem rkP : PrimrecPred fun p : ℕ × ℕ × ℕ => Rk p.1 p.2.1 p.2.2 := by
  have p1 : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have p2 : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  exact (fldP .fst p1).and ((fldP .fst p2).and (leL (dlP.comp (Primrec.snd.comp (Primrec.unpair.comp p1))) (dlP.comp (Primrec.snd.comp (Primrec.unpair.comp p2)))))

/-- The sums of the stages of the program are coded by the field of `Rk k`. -/
theorem rk_iso (k : ℕ) : ∃ e : Sums (fun n => (prog k tl n).toStage) ≃ {x // Rk k x x}, ∀ l l', l.1 ≤ l'.1 ↔ Rk k (e l) (e l') := by
  classical
  have hg := prog_gen k tl tl_often
  have ex : ∀ l : Sums (fun n => (prog k tl n).toStage), ∃ n, ∀ x ∈ l.1, x ∈ (prog k tl n).pts := fun l => by
    obtain ⟨m, hm⟩ := u_list hg l.1 fun x hx => by rw [u_E]; exact l.2.1 x hx
    exact ⟨m, hm m le_rfl⟩
  let c : Sums (fun n => (prog k tl n).toStage) → ℕ := fun l => Nat.pair (Nat.find (ex l)) (cd l.1)
  have c1 : ∀ l, (c l).unpair.1 = Nat.find (ex l) := fun l => by simp [c]
  have c2 : ∀ l, dl (c l).unpair.2 = l.1 := fun l => by simp [c, dl_en]
  have c3 : ∀ l, Fld k (c l) := fun l => by
    unfold Fld
    rw [c1, c2]
    exact ⟨by simp [c], l.2.2, Nat.find_spec (ex l), fun m hm => Nat.find_min (ex l) (List.mem_range.1 hm)⟩
  refine ⟨Equiv.ofBijective (fun l => ⟨c l, c3 l, c3 l, le_rfl⟩) ⟨fun l l' h => ?_, fun ⟨a, ha, _⟩ => ?_⟩, fun l l' => ?_⟩
  · have := congrArg (fun a : ℕ => dl a.unpair.2) (Subtype.ext_iff.1 h)
    simp only [c2] at this
    exact Subtype.ext this
  · obtain ⟨h1, h2, h3, h4⟩ := ha
    let l : Sums (fun n => (prog k tl n).toStage) := ⟨dl a.unpair.2, fun x hx => Set.mem_iUnion.2 ⟨_, h3 x hx⟩, h2⟩
    refine ⟨l, Subtype.ext ?_⟩
    show Nat.pair (Nat.find (ex l)) (cd (dl a.unpair.2)) = a
    rw [h1, (Nat.find_eq_iff (ex l)).2 ⟨h3, fun m hm => h4 m (List.mem_range.2 hm)⟩, Nat.pair_unpair]
  · show l.1 ≤ l'.1 ↔ Fld k (c l) ∧ Fld k (c l') ∧ dl (c l).unpair.2 ≤ dl (c l').unpair.2
    rw [c2, c2]
    exact ⟨fun h => ⟨c3 l, c3 l', h⟩, fun h => h.2.2⟩

end LogicUnity.CoreTwo

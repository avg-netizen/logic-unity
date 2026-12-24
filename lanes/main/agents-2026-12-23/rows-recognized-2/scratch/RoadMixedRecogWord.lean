import LogicUnity.CrossRepo.PointerCoverExactCompare

/-!
# Recognized Mixed tapes, part 1: the word of a piece as a term in which each event occurs once

The library reads the word w of a move into a `Script`: `read d w`. In `process` the exponent of a loop is written twice, so an event can occur more than once. `tm d k w` is the same reading with
one change: if a loop s^a is split, the rest of s loses the exponent a. `dr s a` records this.
* `fv ρ t`: the value with the lost exponents, `dv ρ t`: without them. Letters have the values ρ, exponents are counted with the value 1 for each letter.
* `fv_read`: with the lost exponents the value is that of the script of the library.
* **`dv_read`** (Lemma 1 for terms): without them it is the same. Reason: each lost exponent a stands under a loop with an exponent g with a + g = g (`Op`).
* `Bs d t`: outside the exponents all letters are < d (kids), in the exponents all are ≥ d (links). `bs_tm`: this holds for the legal words.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack
open Ordinal

/-- Terms: an event k with the letter p, one after the other, a loop, and a loop that has lost its exponent. -/
inductive Tm | nil | ev (k p : ℕ) | sq (s t : Tm) | ex (s a : Tm) | dr (s a : Tm) deriving DecidableEq, Repr

namespace Tm
def lv : Tm → Bool | nil => false | ev _ _ => true | sq s t => s.lv || t.lv | ex s _ => s.lv | dr s _ => s.lv
/-- The part with the letter i. -/
def sel (i : ℕ) : Tm → Tm
  | nil => nil
  | ev k p => if p = i then ev k p else nil
  | sq s t => sq (sel i s) (sel i t)
  | ex s a => ex (sel i s) a
  | dr s a => dr (sel i s) a
/-- The rest. A loop that contains the letter i loses its exponent. -/
def rst (i : ℕ) : Tm → Tm
  | nil => nil
  | ev k p => if p = i then nil else ev k p
  | sq s t => sq (rst i s) (rst i t)
  | ex s a => if (sel i s).lv then dr (rst i s) a else ex s a
  | dr s a => dr (rst i s) a
/-- x, then t, where the letter i in t names x. -/
def jn (i : ℕ) (x : Tm) : Tm → Tm
  | nil => x
  | ev k p => if p = i then ex x (ev k p) else sq x (ev k p)
  | sq s t => jn i (jn i x s) t
  | ex s a => if (sel i s).lv then ex (sq x (rst i s)) (ex (sel i s) a) else sq x (ex s a)
  | dr s a => if (sel i s).lv then ex (sq x (rst i s)) (ex (sel i s) a) else sq x (dr s a)
/-- The term of the events k, k+1, … with the letters w. -/
def tm (d : ℕ) : ℕ → List ℕ → Tm
  | _, [] => nil
  | k, p :: w => jn (d+k) (ev k p) (tm d (k+1) w)
end Tm
open Tm

/-! ### Values -/

/-- The value of a script; ρ: the values of the letters. -/
noncomputable def ov (ρ : ℕ → K) : Script → K
  | .nil => 0
  | .say p => ρ p
  | .seq s t => ov ρ s + ov ρ t
  | .loop s a => ov ρ s * ω ^ a.size
noncomputable def fv (ρ : ℕ → K) : Tm → K
  | .nil => 0
  | .ev _ p => ρ p
  | .sq s t => fv ρ s + fv ρ t
  | .ex s a => fv ρ s * ω ^ fv (fun _ => 1) a
  | .dr s a => fv ρ s * ω ^ fv (fun _ => 1) a
noncomputable def dv (ρ : ℕ → K) : Tm → K
  | .nil => 0
  | .ev _ p => ρ p
  | .sq s t => dv ρ s + dv ρ t
  | .ex s a => dv ρ s * ω ^ dv (fun _ => 1) a
  | .dr s _ => dv ρ s
/-- The number of letters, as an ordinal. -/
noncomputable abbrev sz (t : Tm) : K := fv (fun _ => 1) t

theorem ov_one : ∀ s : Script, ov (fun _ => 1) s = s.size
  | .nil => rfl
  | .say _ => rfl
  | .seq s t => by rw [ov, ov_one s, ov_one t]; rfl
  | .loop s a => by rw [ov, ov_one s]; rfl

/-! ### The term and the script -/

/-- The same reading. -/
inductive Sim : Tm → Script → Prop
  | nil : Sim .nil .nil
  | ev (k p : ℕ) : Sim (.ev k p) (.say p)
  | sq {s t : Tm} {s' t' : Script} : Sim s s' → Sim t t' → Sim (.sq s t) (.seq s' t')
  | ex {s a : Tm} {s' a' : Script} : Sim s s' → sz a = a'.size → a'.live = true → Sim (.ex s a) (.loop s' a')
  | dr {s a : Tm} {s' a' : Script} : Sim s s' → sz a = a'.size → a'.live = true → Sim (.dr s a) (.loop s' a')

namespace Sim
theorem val {t : Tm} {s : Script} (h : Sim t s) (ρ : ℕ → K) : fv ρ t = ov ρ s := by
  induction h with
  | nil | ev => rfl
  | sq _ _ i j => rw [fv, ov, i, j]
  | ex _ e _ i => rw [fv, ov, i, ← e]
  | dr _ e _ i => rw [fv, ov, i, ← e]
theorem size {t : Tm} {s : Script} (h : Sim t s) : sz t = s.size := (h.val _).trans (ov_one s)
theorem live {t : Tm} {s : Script} (h : Sim t s) : s.live = t.lv := by
  induction h with
  | nil | ev => rfl
  | sq _ _ i j => rw [Script.live, lv, i, j]
  | ex _ _ _ i => exact i
  | dr _ _ _ i => exact i
theorem sel {t : Tm} {s : Script} (i : ℕ) (h : Sim t s) : Sim (t.sel i) (s.select i true) := by
  induction h with
  | nil => exact .nil
  | ev k p => by_cases q : p = i <;> simp [Tm.sel, Script.select, q] <;> constructor
  | sq _ _ i j => exact .sq i j
  | ex _ e l i => exact .ex i e l
  | dr _ e l i => exact .dr i e l
theorem rst_dead (i : ℕ) : ∀ {t : Tm}, (t.sel i).lv = false → t.rst i = t
  | .nil, _ => rfl
  | .ev k p, h => by
    by_cases q : p = i
    · simp [Tm.sel, q, lv] at h
    · simp [Tm.rst, q]
  | .sq s t, h => by
    simp only [Tm.sel, lv, Bool.or_eq_false_iff] at h
    rw [Tm.rst, rst_dead i h.1, rst_dead i h.2]
  | .ex s a, h => by
    have h : (s.sel i).lv = false := h
    rw [Tm.rst, h]; rfl
  | .dr s a, h => by rw [Tm.rst, rst_dead i (t := s) h]
theorem rst {t : Tm} {s : Script} (i : ℕ) (h : Sim t s) : Sim (t.rst i) (s.select i false) := by
  induction h with
  | nil => exact .nil
  | ev k p => by_cases q : p = i <;> simp [Tm.rst, Script.select, q] <;> constructor
  | sq _ _ i j => exact .sq i j
  | @ex s a _ _ _ e l j =>
    rw [Tm.rst]
    cases q : (s.sel i).lv with
    | true => exact .dr j e l
    | false => rw [rst_dead i q] at j; exact .ex j e l
  | dr _ e l i => exact .dr i e l
theorem jn {t : Tm} {s : Script} (i : ℕ) (h : Sim t s) : ∀ {x : Tm} {y : Script}, Sim x y → Sim (.jn i x t) (Script.process i y s) := by
  have loop {t a : Tm} {s a' : Script} (h : Sim t s) (e : sz a = a'.size) (l : a'.live = true) {u : Tm} (hu : (t.sel i).lv = false → Sim u (.loop (s.select i false) a')) {x : Tm} {y : Script} (k : Sim x y) :
      Sim (if (t.sel i).lv then .ex (.sq x (t.rst i)) (.ex (t.sel i) a) else .sq x u) (Script.process i y (.loop s a')) := by
    rw [Script.process, if_pos l]
    simp only [(h.sel i).live]
    cases q : (t.sel i).lv with
    | true =>
      simp only [if_true]
      refine .ex (.sq k (h.rst i)) ?_ ((h.sel i).live.trans q)
      show fv _ (.ex _ _) = _
      exact congrArg₂ (fun x y => x * ω ^ y) (h.sel i).size e
    | false => simp only [Bool.false_eq_true, if_false]; exact .sq k (hu q)
  induction h with
  | nil => exact fun k => k
  | ev k p =>
    intro x y h
    by_cases q : p = i
    · simp only [Tm.jn, Script.process, q, if_true]; exact .ex h rfl rfl
    · simp only [Tm.jn, Script.process, q, if_false]; exact .sq h (.ev _ _)
  | sq _ _ i j => exact fun k => j (i k)
  | @ex s a _ _ h e l _ => exact fun k => loop h e l (fun q => .ex (by have := h.rst i; rwa [rst_dead i q] at this) e l) k
  | @dr s a _ _ h e l _ => exact fun k => loop h e l (fun q => .dr (by have := h.rst i; rwa [rst_dead i q] at this) e l) k
theorem tm (d : ℕ) : ∀ (w : List ℕ) (k : ℕ), Sim (Tm.tm d k w) (Script.read (d+k) w)
  | [], _ => .nil
  | _ :: w, k => (tm d w (k+1)).jn (d+k) (.ev _ _)
end Sim
/-- With the lost exponents the value is that of the library. -/
theorem fv_read (ρ : ℕ → K) (d k : ℕ) (w : List ℕ) : fv ρ (.tm d k w) = ov ρ (Script.read (d+k) w) := (Sim.tm d w k).val ρ

/-! ### The lost exponents do not matter -/

theorem absorb {c : K} (h : 1 ≤ c) (S : K) : S + S * ω ^ c = S * ω ^ c := by
  have : (ω : K) ≤ ω ^ c := by simpa using opow_le_opow_right omega0_pos h
  conv_lhs => rw [← mul_one S, mul_assoc, one_mul, ← mul_add, one_add_of_omega0_le this]
theorem add_le_pow {c S : K} (hS : 1 ≤ S) : S + c ≤ S * ω ^ c := by
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · rw [← absorb (Order.one_le_iff_ne_zero.mpr h) S]
    exact add_le_add_right ((right_le_opow c one_lt_omega0).trans (le_mul_of_one_le_left bot_le hS)) S

/-- Under the exponent g the lost exponents have no effect. -/
inductive Op : K → Tm → Prop
  | nil (g : K) : Op g .nil
  | ev (g : K) (k p : ℕ) : Op g (.ev k p)
  | sq {g : K} {s t : Tm} : Op g s → Op g t → Op g (.sq s t)
  | ex {g : K} {s a : Tm} : Op (sz a) s → Op 0 a → 1 ≤ sz a → Op g (.ex s a)
  | dr {g : K} {s a : Tm} : sz a + g = g → 1 ≤ sz a → Op g s → Op g (.dr s a)

theorem dv_le (ρ : ℕ → K) : ∀ t : Tm, dv ρ t ≤ fv ρ t := by
  intro t
  induction t generalizing ρ with
  | nil | ev => exact le_rfl
  | sq _ _ i j => exact add_le_add (i ρ) (j ρ)
  | ex _ _ i j => exact mul_le_mul' (i ρ) (opow_le_opow_right omega0_pos (j _))
  | dr _ _ i _ => exact (i ρ).trans (le_mul_of_one_le_right bot_le (Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero)))
theorem Op.bound {g : K} {t : Tm} (h : Op g t) : ∀ ρ, ∃ m, m + g = g ∧ fv ρ t ≤ dv ρ t * ω ^ m := by
  induction h with
  | nil g => exact fun ρ => ⟨0, zero_add _, by simp [fv]⟩
  | ev g k p => exact fun ρ => ⟨0, zero_add _, by simp [fv, dv]⟩
  | @sq g s t _ _ i j =>
    intro ρ
    obtain ⟨m, a, b⟩ := i ρ; obtain ⟨n, a', b'⟩ := j ρ
    by_cases c : 1 + g = g
    · refine ⟨m + n + 1, by rw [add_assoc, add_assoc, c, a', a], ?_⟩
      have x : fv ρ s ≤ (dv ρ s + dv ρ t) * ω ^ (m+n) := b.trans (mul_le_mul' le_self_add (opow_le_opow_right omega0_pos le_self_add))
      have y : fv ρ t ≤ (dv ρ s + dv ρ t) * ω ^ (m+n) := b'.trans (mul_le_mul' le_add_self (opow_le_opow_right omega0_pos le_add_self))
      refine (add_le_add x y).trans ?_
      rw [opow_add _ (m+n) 1, opow_one, ← mul_assoc, show ∀ X : K, X + X = X * 2 from fun X => by rw [← one_add_one_eq_two, mul_add, mul_one]]
      exact mul_le_mul' le_rfl (by exact_mod_cast (nat_lt_omega0 2).le)
    · have z {m : K} (h : m + g = g) : m = 0 := by
        by_contra q
        exact c (le_antisymm ((add_le_add_left (Order.one_le_iff_ne_zero.mpr q) g).trans h.le) le_add_self)
      obtain rfl := z a; obtain rfl := z a'
      exact ⟨0, zero_add _, by simpa [fv, dv] using add_le_add b b'⟩
  | @ex g s a _ _ _ i j =>
    intro ρ
    refine ⟨0, zero_add _, ?_⟩
    obtain ⟨m, a₁, b₁⟩ := i ρ
    obtain ⟨n, a₂, b₂⟩ := j fun _ => 1
    rw [add_zero] at a₂; subst a₂
    rw [opow_zero, mul_one] at b₂ ⊢
    have e := le_antisymm (dv_le _ _) b₂
    rw [dv, fv, e]
    refine (mul_le_mul' b₁ le_rfl).trans ?_
    rw [mul_assoc, ← opow_add, a₁]
  | @dr g s a e _ _ i =>
    intro ρ
    obtain ⟨m, a₁, b₁⟩ := i ρ
    refine ⟨m + sz a, by rw [add_assoc, e, a₁], ?_⟩
    rw [fv, dv, opow_add, ← mul_assoc]; exact mul_le_mul' b₁ le_rfl
/-- At the top the two values are the same. -/
theorem Op.eq {t : Tm} (h : Op 0 t) (ρ : ℕ → K) : fv ρ t = dv ρ t := by
  obtain ⟨m, a, b⟩ := h.bound ρ
  rw [add_zero] at a; subst a
  exact le_antisymm (by simpa using b) (dv_le _ _)
theorem Op.mono {g G : K} {t : Tm} (h : Op g t) : (∀ m, m + g = g → m + G = G) → Op G t := by
  induction h with
  | nil => exact fun _ => .nil _
  | ev => exact fun _ => .ev _ _ _
  | sq _ _ i j => exact fun q => .sq (i q) (j q)
  | ex a b c => exact fun _ => .ex a b c
  | dr a b _ i => exact fun q => .dr (q _ a) b (i q)
theorem Op.sel {g : K} {t : Tm} (i : ℕ) (h : Op g t) : Op g (t.sel i) := by
  induction h with
  | nil => exact .nil _
  | ev g k p => rw [Tm.sel]; split_ifs <;> constructor
  | sq _ _ i j => exact .sq i j
  | ex _ b c i => exact .ex i b c
  | dr a b _ i => exact .dr a b i
/-- The number of letters is below ω to this power. -/
theorem sz_lt : ∀ t : Tm, sz t < ω ^ sz t := by
  have mul {α β : K} (a : α < ω ^ α) (b : β < ω ^ β) : α * ω ^ β < ω ^ (α * ω ^ β) := by
    rcases eq_or_ne α 0 with rfl | h
    · simp
    rcases eq_or_ne β 0 with rfl | k
    · simpa using a
    have h := Order.one_le_iff_ne_zero.mpr h
    refine (mul_le_mul' a.le le_rfl).trans_lt ?_
    rw [← opow_add]
    refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
    rw [← absorb (Order.one_le_iff_ne_zero.mpr k) α]
    exact add_lt_add_right (b.trans_le (le_mul_of_one_le_left bot_le h)) α
  intro t
  induction t with
  | nil => simp [sz, fv]
  | ev => simpa [sz, fv] using one_lt_omega0
  | sq s t i j =>
    show sz s + sz t < ω ^ (sz s + sz t)
    exact isPrincipal_add_omega0_opow _ (i.trans_le (opow_le_opow_right omega0_pos le_self_add)) (j.trans_le (opow_le_opow_right omega0_pos le_add_self))
  | ex s a i j => exact mul i j
  | dr s a i j => exact mul i j
theorem lv_sz : ∀ {t : Tm}, t.lv = true → 1 ≤ sz t
  | .nil, h => by simp [lv] at h
  | .ev _ _, _ => le_rfl
  | .sq s t, h => by
    simp only [lv, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (lv_sz h).trans le_self_add
    · exact (lv_sz h).trans le_add_self
  | .ex s _, h => (lv_sz (t := s) h).trans (le_mul_of_one_le_right bot_le (Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero)))
  | .dr s _, h => (lv_sz (t := s) h).trans (le_mul_of_one_le_right bot_le (Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero)))
/-- The rest stands under a larger exponent G = σ·ω^b, with σ at least the size of the part with the letter i. -/
theorem Op.rst {g σ b G : K} {t : Tm} (i : ℕ) (hG : G = σ * ω ^ b) (hb : 1 ≤ b) (h : Op g t) : (∀ m, m + g = g → m + G = G) → sz (t.sel i) ≤ σ → Op G (t.rst i) := by
  have big {A : K} (a : A < ω ^ A) (h : ω ^ A ≤ σ) : A + G = G := by
    have : A + σ = σ := by
      conv_lhs => rw [← Ordinal.add_sub_cancel_of_le h, ← add_assoc, add_absorp a le_rfl]
      rw [Ordinal.add_sub_cancel_of_le h]
    rw [hG, ← absorb hb σ, ← add_assoc, this]
  induction h with
  | nil => exact fun _ _ => .nil _
  | ev g k p => intro _ _; rw [Tm.rst]; split_ifs <;> constructor
  | sq _ _ i j => exact fun q l => .sq (i q (le_self_add.trans l)) (j q (le_add_self.trans l))
  | @ex g s a x y z ih =>
    intro q l
    have one : (1 : K) ≤ ω ^ sz a := Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero)
    have l : sz (s.sel i) * ω ^ sz a ≤ σ := l
    rw [Tm.rst]
    split_ifs with c
    · have e := big (sz_lt a) ((le_mul_of_one_le_left bot_le (lv_sz c)).trans l)
      exact .dr e z (ih (fun m hm => by rw [← e, ← add_assoc, hm]) ((le_mul_of_one_le_right bot_le one).trans l))
    · exact .ex x y z
  | @dr g s a x y _ ih =>
    intro q l
    exact .dr (q _ x) y (ih q ((le_mul_of_one_le_right bot_le (Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero))).trans l))
theorem Op.jn {t : Tm} (i : ℕ) : ∀ {x : Tm}, Op 0 x → Op 0 t → Op 0 (.jn i x t) := by
  induction t with
  | nil => exact fun h _ => h
  | ev k p =>
    intro x h _
    rw [Tm.jn]; split_ifs
    · exact .ex (h.mono fun m e => by rw [add_zero] at e; rw [e, zero_add]) (.ev _ _ _) le_rfl
    · exact .sq h (.ev _ _ _)
  | sq s t ih jh => intro x h k; cases k with | sq a b => exact jh (ih h a) b
  | ex s a =>
    intro x h k
    rw [Tm.jn]; split_ifs with c
    · cases k with
      | ex a₁ a₂ a₃ =>
        have one : 1 ≤ sz (s.sel i) := lv_sz c
        have e : sz (.ex (s.sel i) a) = sz (s.sel i) * ω ^ sz a := rfl
        have G : sz a + sz (.ex (s.sel i) a) = sz (.ex (s.sel i) a) := by
          have p : (ω : K) ^ sz a ≤ sz (.ex (s.sel i) a) := by rw [e]; exact le_mul_of_one_le_left bot_le one
          conv_lhs => rw [← Ordinal.add_sub_cancel_of_le p, ← add_assoc, add_absorp (sz_lt a) le_rfl]
          rw [Ordinal.add_sub_cancel_of_le p]
        refine .ex (.sq (h.mono fun m q => by rw [add_zero] at q; rw [q, zero_add]) (a₁.rst i e a₃ (fun m q => by rw [← G, ← add_assoc, q]) le_rfl)) (.ex (a₁.sel i) a₂ a₃) ?_
        exact (one.trans (le_mul_of_one_le_right bot_le (Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero))))
    · exact .sq h k
  | dr s a =>
    intro x h k
    cases k with
    | dr a₁ a₂ => rw [add_zero] at a₁; rw [a₁] at a₂; exact absurd a₂ (by simp)
theorem op_tm (d : ℕ) : ∀ (w : List ℕ) (k : ℕ), Op 0 (.tm d k w)
  | [], _ => .nil _
  | _ :: w, k => Op.jn _ (.ev _ _ _) (op_tm d w (k+1))
/-- **Lemma 1 for terms**: the value of the term, without the lost exponents, is the value of the script of the library. -/
theorem dv_read (ρ : ℕ → K) (d k : ℕ) (w : List ℕ) : dv ρ (.tm d k w) = ov ρ (Script.read (d+k) w) := by
  rw [← (op_tm d w k).eq, fv_read]

/-! ### Where the kids and the links stand -/

/-- All letters are ≥ d. -/
def Ge (d : ℕ) : Tm → Prop | .nil => True | .ev _ p => d ≤ p | .sq s t => Ge d s ∧ Ge d t | .ex s a => Ge d s ∧ Ge d a | .dr s a => Ge d s ∧ Ge d a
/-- Outside the exponents all letters are < b, in the exponents all are ≥ d. -/
def Bs (d b : ℕ) : Tm → Prop | .nil => True | .ev _ p => p < b | .sq s t => Bs d b s ∧ Bs d b t | .ex s a => Bs d b s ∧ Ge d a | .dr s a => Bs d b s ∧ Ge d a
section
variable {d b i : ℕ}
theorem ge_sel (h : d ≤ i) : ∀ {t : Tm}, Bs d b t → Ge d (t.sel i)
  | .nil, _ => trivial
  | .ev k p, _ => by
    rw [Tm.sel]; split_ifs with c
    · exact h.trans c.ge
    · trivial
  | .sq _ _, a => ⟨ge_sel h a.1, ge_sel h a.2⟩
  | .ex s _, a => ⟨ge_sel h (t := s) a.1, a.2⟩
  | .dr s _, a => ⟨ge_sel h (t := s) a.1, a.2⟩
theorem bs_rst : ∀ {t : Tm}, Bs d (i+1) t → Bs d i (t.rst i)
  | .nil, _ => trivial
  | .ev k p, h => by
    rw [Tm.rst]; split_ifs with c
    · trivial
    · have h : p < i + 1 := h
      show p < i; omega
  | .sq _ _, a => ⟨bs_rst a.1, bs_rst a.2⟩
  | .ex s a, h => by
    rw [Tm.rst]; split_ifs with c
    · exact ⟨bs_rst (t := s) h.1, h.2⟩
    · have := bs_rst (t := s) h.1
      rw [Sim.rst_dead i (by simpa using c)] at this
      exact ⟨this, h.2⟩
  | .dr s _, a => ⟨bs_rst (t := s) a.1, a.2⟩
theorem bs_jn (hd : d ≤ i) : ∀ {t x : Tm}, Bs d (i+1) t → Bs d i x → Bs d i (.jn i x t)
  | .nil, _, _, h => h
  | .ev k p, x, a, h => by
    have a : p < i + 1 := a
    rw [Tm.jn]; split_ifs with c
    · exact ⟨h, hd.trans c.ge⟩
    · exact ⟨h, show p < i by omega⟩
  | .sq s t, x, a, h => show Bs d i (.jn i (.jn i x s) t) from bs_jn hd a.2 (bs_jn hd a.1 h)
  | .ex s a, _, h, k => by
    rw [Tm.jn]; split_ifs with c
    · exact ⟨⟨k, bs_rst h.1⟩, ge_sel hd h.1, h.2⟩
    · exact ⟨k, by have := bs_rst (t := s) h.1; rw [Sim.rst_dead i (by simpa using c)] at this; exact this, h.2⟩
  | .dr s a, _, h, k => by
    rw [Tm.jn]; split_ifs with c
    · exact ⟨⟨k, bs_rst h.1⟩, ge_sel hd h.1, h.2⟩
    · exact ⟨k, by have := bs_rst (t := s) h.1; rw [Sim.rst_dead i (by simpa using c)] at this; exact this, h.2⟩
theorem bs_tm : ∀ (w : List ℕ) (k : ℕ), (∀ j (h : j < w.length), w[j] < d + k + j) → Bs d (d+k) (.tm d k w)
  | [], _, _ => trivial
  | p :: w, k, h => bs_jn (Nat.le_add_right _ _) (bs_tm w (k+1) fun j hj => by have := h (j+1) (by simpa using hj); simp only [List.getElem_cons_succ] at this; omega) (h 0 (by simp))
end
#print axioms dv_read
#print axioms bs_tm
end LogicUnity.CrossRepo.MixedRecog

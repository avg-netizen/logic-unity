import LogicUnity.CrossRepo.GeminiFiniteProofS2
import LogicUnity.CrossRepo.RoadFiniteProofSec
import LogicUnity.CrossRepo.PointerCoverNormalTape

/-!
# MIXED, COST 1: the sum written by a word is not longer than the word

A word is read by elimination of its links (`Script.read`). The elimination copies parts of the script: a loop that contains both the eliminated slot and other letters
occurs afterwards twice. So no count of the symbols of the script is additive. What is additive is the following count of *chains*.

* `occ t`: the occurrences of letters in a script, each with the sum of the exponents of the loops around it.
* `cc w τ js`: the price of a chain of occurrences below the tail `τ`. The terms of an exponent that the tail absorbs cost nothing.
* `Pay w d t n`: the letters of the script `t` pay for it: `n` is a sum over its outermost parts, and for a loop with a live exponent every chain costs at most its share.
* `Pay.process`, `Pay.read`: the elimination of a link adds the two prices; the script of a word has at most the price of its letters.
* `Pay.cost`: the sorted sum of a script costs at most its price.
-/

namespace LogicUnity.CrossRepo.RoadMixedCost

open Ordinal
open scoped Ordinal
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadFiniteProof.Sec (copies_length)

/-! ### Weights of notations -/

/-- The length of the word of a notation. -/
def pl (o : ONote) : ℕ := (powerWord o).length

theorem pl_zero : pl .zero = 0 := rfl
theorem pl_oadd (a : ONote) (k : ℕ+) (b : ONote) : pl (.oadd a k b) = k * (1 + pl a) + pl b := by
  simp only [pl, powerWord, PointerCover.join, List.length_append, List.length_map, copies_length, List.length_cons, BOPath.Above.Words.rise_len]
  ring

/-- The sum of `φ g` over the terms `ω^g`. -/
def wN (φ : ONote → ℕ) : ONote → ℕ
  | .zero => 0
  | .oadd g m r => (m:ℕ) * φ g + wN φ r

theorem wN_aux (φ : ONote → ℕ) (e : ONote) (n : ℕ+) (o : ONote) : wN φ (ONote.addAux e n o) ≤ (n:ℕ) * φ e + wN φ o := by
  cases o with
  | zero => exact le_rfl
  | oadd e' n' a' =>
    unfold ONote.addAux
    dsimp only
    split
    · exact Nat.le_add_left _ _
    · next h =>
      obtain rfl := ONote.eq_of_cmp_eq h
      simp only [wN, PNat.add_coe, add_mul]
      omega
    · exact le_rfl

theorem wN_add (φ : ONote → ℕ) : ∀ a b : ONote, wN φ (a + b) ≤ wN φ a + wN φ b
  | .zero, b => by rw [show ONote.zero + b = b from rfl, wN]; omega
  | .oadd e n a, b => by
    have h := wN_aux φ e n (a + b)
    have k := wN_add φ a b
    rw [show ONote.oadd e n a + b = ONote.addAux e n (a + b) from rfl, wN]
    omega

theorem wN_mono {φ ψ : ONote → ℕ} (h : ∀ g, φ g ≤ ψ g) : ∀ a, wN φ a ≤ wN ψ a
  | .zero => le_rfl
  | .oadd g _ r => Nat.add_le_add (Nat.mul_le_mul_left _ (h g)) (wN_mono h r)

open Classical in
/-- The weight of a term: nothing if the tail absorbs it. -/
noncomputable def ph (τ : K) (g : ONote) : ℕ := if τ < ω ^ (g.repr + 1) then 1 + pl g else 0

/-- The part of the word of `e` that stays before the tail `τ`. -/
noncomputable def rd (τ : K) (e : ONote) : ℕ := wN (ph τ) e

theorem rd_zero : ∀ e, rd 0 e = pl e
  | .zero => rfl
  | .oadd g m r => by
    have : ph 0 g = 1 + pl g := if_pos (opow_pos _ omega0_pos)
    rw [rd, wN, this, pl_oadd, ← rd_zero r]; rfl

theorem rd_anti {τ σ : K} (h : τ ≤ σ) (e : ONote) : rd σ e ≤ rd τ e := by
  refine wN_mono (fun g => ?_) e
  unfold ph
  split
  · next k => rw [if_pos (h.trans_lt k)]
  · exact Nat.zero_le _

theorem rd_add (τ : K) (a b : ONote) : rd τ (a + b) ≤ rd τ a + rd τ b := wN_add _ a b

theorem rd_pow {τ : K} {g : NONote} (h : ω ^ (g.repr + 1) ≤ τ) : rd τ (pow g).1 = 0 := by
  change ((1:ℕ+):ℕ) * ph τ g.1 + 0 = 0
  have : ph τ g.1 = 0 := if_neg (not_lt.mpr h)
  rw [this]; rfl

theorem pl_pow (g : NONote) : pl (pow g).1 = 1 + pl g.1 := by
  change pl (.oadd g.1 1 0) = _
  rw [pl_oadd, show pl 0 = 0 from rfl]; simp

/-- A smaller summand does not absorb more than the tail does. -/
theorem rd_back {τ : K} {a : ONote} (ha : a.NF) (h : a.repr ≤ τ) : ∀ e : ONote, e.NF → rd τ e ≤ rd τ (e + a)
  | .zero, _ => Nat.zero_le _
  | .oadd g m r, ne => by
    have i := rd_back ha h r ne.snd
    have nr : (r + a).NF := @ONote.add_nf r a ne.snd ha
    have rr : (r + a).repr = r.repr + a.repr := @ONote.repr_add r a ne.snd ha
    rw [show ONote.oadd g m r + a = ONote.addAux g m (r + a) from rfl]
    have e0 : rd τ (.oadd g m r) = m * ph τ g + rd τ r := rfl
    rw [e0]
    revert i nr rr
    cases r + a with
    | zero => intro i _ _; change _ ≤ m * ph τ g + rd τ .zero; omega
    | oadd e' n' a' =>
      intro i nr rr
      unfold ONote.addAux
      dsimp only
      split
      · next c =>
        have := ne.fst; have := nr.fst
        have lt : g.repr < e'.repr := by
          have := ONote.cmp_compares g e'; rw [c] at this; exact ONote.lt_def.mp this
        have big : ω ^ (g.repr + 1) ≤ (ONote.oadd e' n' a').repr :=
          (opow_le_opow_right omega0_pos (Order.succ_le_of_lt lt)).trans (ONote.omega0_le_oadd _ _ _)
        have rs : r.repr < ω ^ (g.repr + 1) := (ne.snd'.repr_lt).trans_le (opow_le_opow_right omega0_pos (Order.le_succ _))
        have ab : ω ^ (g.repr + 1) ≤ a.repr := by
          by_contra q
          have := isPrincipal_add_omega0_opow (g.repr + 1) rs (not_le.mp q)
          exact absurd (big.trans rr.le) (not_le.mpr this)
        have : ph τ g = 0 := if_neg (not_lt.mpr (ab.trans h))
        rw [this]; omega
      · next c =>
        obtain rfl := ONote.eq_of_cmp_eq c
        have u : rd τ (.oadd g n' a') = n' * ph τ g + rd τ a' := rfl
        change _ ≤ ((m + n' : ℕ+) : ℕ) * ph τ g + rd τ a'
        rw [u] at i; rw [PNat.add_coe, add_mul]; omega
      · change _ ≤ m * ph τ g + rd τ _
        omega

/-- The terms before `ω^g` that stay are those that the tail `ω^g` leaves. -/
theorem rd_last (g : NONote) : ∀ e : ONote, e.NF → rd 0 (e + (pow g).1) ≤ rd (ω ^ g.repr) e + (1 + pl g.1)
  | .zero, _ => by rw [show ONote.zero + (pow g).1 = (pow g).1 from rfl, rd_zero, pl_pow]; exact Nat.le_add_left _ _
  | .oadd h m r, ne => by
    have i := rd_last g r ne.snd
    have nr : (r + (pow g).1).NF := @ONote.add_nf r _ ne.snd (pow g).2
    have rr : (r + (pow g).1).repr = r.repr + ω ^ g.repr := (@ONote.repr_add r _ ne.snd (pow g).2).trans (by rw [← repr_pow g]; rfl)
    rw [show ONote.oadd h m r + (pow g).1 = ONote.addAux h m (r + (pow g).1) from rfl]
    have e0 : rd (ω ^ g.repr) (.oadd h m r) = m * ph (ω ^ g.repr) h + rd (ω ^ g.repr) r := rfl
    have ph0 : ph 0 h = 1 + pl h := if_pos (opow_pos _ omega0_pos)
    rw [e0]
    have big : ω ^ g.repr ≤ (r + (pow g).1).repr := le_add_self.trans rr.ge
    revert i nr rr big
    cases r + (pow g).1 with
    | zero => intro _ _ _ big; exact absurd (opow_pos g.repr omega0_pos) (not_lt.mpr big)
    | oadd e' n' a' =>
      intro i nr rr big
      have low : ω ^ g.repr < ω ^ (e'.repr + 1) := big.trans_lt (nr.below_of_lt (Order.lt_succ e'.repr)).repr_lt
      have := ne.fst; have := nr.fst
      have cs := ONote.cmp_compares h e'
      unfold ONote.addAux
      dsimp only
      split
      · omega
      · next c =>
        obtain rfl := ONote.eq_of_cmp_eq c
        have p : ph (ω ^ g.repr) h = 1 + pl h := if_pos low
        have u : rd 0 (.oadd h n' a') = n' * ph 0 h + rd 0 a' := rfl
        change ((m + n' : ℕ+) : ℕ) * ph 0 h + rd 0 a' ≤ _
        rw [u] at i; rw [PNat.add_coe, add_mul, p, ph0]; rw [ph0] at i; omega
      · next c =>
        rw [c] at cs
        have lt : e'.repr < h.repr := ONote.lt_def.mp cs
        have p : ph (ω ^ g.repr) h = 1 + pl h :=
          if_pos (low.trans_le (opow_le_opow_right omega0_pos (add_le_add_left lt.le 1)))
        change m * ph 0 h + rd 0 _ ≤ _
        rw [p, ph0]; omega

/-- A notation is smaller than its power. -/
theorem lt_pow : ∀ e : ONote, e.NF → e.repr < ω ^ e.repr
  | .zero, _ => by change (0:K) < ω ^ (0:K); rw [opow_zero]; exact zero_lt_one
  | .oadd g m r, ne => by
    have i := lt_pow g ne.fst
    have a : (ONote.oadd g m r).repr < ω ^ (g.repr + 1) := by
      have := ne.below_of_lt (Order.lt_succ g.repr); exact this.repr_lt
    refine a.trans_le (opow_le_opow_right omega0_pos ?_)
    exact (Order.succ_le_of_lt i).trans (ONote.omega0_le_oadd _ _ _)

/-! ### Chains -/

abbrev Oc := ℕ × NONote

/-- The price of a chain below the tail `τ`. -/
noncomputable def cc (w : ℕ → ℕ) : K → List Oc → ℕ
  | _, [] => 0
  | τ, x :: js => w x.1 + rd τ x.2.1 + cc w (ω ^ (x.2.repr + τ)) js

variable {w : ℕ → ℕ} {d i m n : ℕ} {τ σ : K} {js : List Oc} {s t a x : Script}

theorem tail_le (e τ : K) : τ ≤ ω ^ (e + τ) :=
  (le_add_self).trans (right_le_opow _ one_lt_omega0)

theorem cc_anti (js : List Oc) : ∀ {τ σ : K}, τ ≤ σ → cc w σ js ≤ cc w τ js := by
  induction js with
  | nil => intros; exact le_rfl
  | cons x js ih =>
    intro τ σ h
    have a := rd_anti h x.2.1
    have b := ih (opow_le_opow_right omega0_pos (add_le_add_right h x.2.repr) : ω ^ (x.2.repr + τ) ≤ ω ^ (x.2.repr + σ))
    simp only [cc]; omega

theorem cc_split {A B : Oc → Prop} (js : List Oc) : ∀ {τ : K}, (∀ x ∈ js, A x ∨ B x) →
    ∃ u v : List Oc, u.Sublist js ∧ v.Sublist js ∧ (∀ x ∈ u, A x) ∧ (∀ x ∈ v, B x) ∧ cc w τ js ≤ cc w τ u + cc w τ v := by
  induction js with
  | nil => intro τ _; exact ⟨[], [], .refl _, .refl _, by simp, by simp, le_rfl⟩
  | cons x js ih =>
    intro τ h
    obtain ⟨u, v, su, sv, hu, hv, l⟩ := ih (τ := ω ^ (x.2.repr + τ)) (fun y k => h y (List.mem_cons_of_mem _ k))
    rcases h x List.mem_cons_self with k | k
    · refine ⟨x :: u, v, su.cons_cons _, sv.cons _, ?_, hv, ?_⟩
      · rintro y (_ | ⟨_, q⟩); exacts [k, hu _ q]
      · have := cc_anti (w := w) v (tail_le x.2.repr τ); simp only [cc]; omega
    · refine ⟨u, x :: v, su.cons _, sv.cons_cons _, hu, ?_, ?_⟩
      · rintro y (_ | ⟨_, q⟩); exacts [k, hv _ q]
      · have := cc_anti (w := w) u (tail_le x.2.repr τ); simp only [cc]; omega

/-- Every exponent of the chain gets the summand `a`. -/
def sft (a : NONote) (x : Oc) : Oc := (x.1, x.2 + a)

/-- Under a tail that absorbs `a`, the summand `a` is free. -/
theorem cc_free {a : NONote} (js : List Oc) : ∀ {τ : K}, a.repr + τ = τ → rd τ a.1 = 0 → cc w τ (js.map (sft a)) ≤ cc w τ js := by
  induction js with
  | nil => intros; exact le_rfl
  | cons x js ih =>
    intro τ h z
    have e : (x.2 + a).repr + τ = x.2.repr + τ := by rw [NONote.repr_add, add_assoc, h]
    have l := tail_le x.2.repr τ
    have q : a.repr + ω ^ (x.2.repr + τ) = ω ^ (x.2.repr + τ) := by
      refine (isPrincipal_add_omega0_opow _).add_eq_right (lt_of_le_of_ne ((le_self_add.trans h.le).trans l) fun c => ?_)
      have p : a.repr + a.repr ≤ a.repr := by
        have : a.repr ≤ τ := le_self_add.trans h.le
        have k : τ = a.repr := le_antisymm (l.trans c.ge) this
        rw [k] at h; exact h.le
      have p0 : a.repr = 0 := by
        have := (add_le_iff_nonpos_right a.repr).mp p; exact le_antisymm this zero_le
      rw [p0] at c
      exact (opow_pos _ omega0_pos).ne c
    have i := ih q (Nat.le_zero.mp ((rd_anti l _).trans z.le))
    have r := rd_add τ x.2.1 a.1
    simp only [List.map_cons, cc, sft] at i ⊢
    rw [e]
    change w x.1 + rd τ (x.2.1 + a.1) + _ ≤ _
    omega

theorem cc_back {a : NONote} (js : List Oc) : ∀ {τ : K}, a.repr + τ = τ → cc w τ js ≤ cc w τ (js.map (sft a)) := by
  induction js with
  | nil => intros; exact le_rfl
  | cons x js ih =>
    intro τ h
    have e : (x.2 + a).repr + τ = x.2.repr + τ := by rw [NONote.repr_add, add_assoc, h]
    have r := rd_back a.2 (le_self_add.trans h.le : a.repr ≤ τ) x.2.1 x.2.2
    have l := tail_le x.2.repr τ
    by_cases z : a.repr = 0
    · have i := ih (τ := ω ^ (x.2.repr + τ)) (by rw [z, zero_add])
      simp only [List.map_cons, cc, sft] at i ⊢
      rw [e]
      change _ ≤ w x.1 + rd τ (x.2.1 + a.1) + _
      omega
    · have q : a.repr + ω ^ (x.2.repr + τ) = ω ^ (x.2.repr + τ) := by
        refine (isPrincipal_add_omega0_opow _).add_eq_right (lt_of_le_of_ne ((le_self_add.trans h.le).trans l) fun c => ?_)
        have : a.repr ≤ τ := le_self_add.trans h.le
        have k : τ = a.repr := le_antisymm (l.trans c.ge) this
        rw [k] at h
        exact z (le_antisymm ((add_le_iff_nonpos_right a.repr).mp h.le) zero_le)
      have i := ih q
      simp only [List.map_cons, cc, sft] at i ⊢
      rw [e]
      change _ ≤ w x.1 + rd τ (x.2.1 + a.1) + _
      omega

/-- A loop with exponent `ω^g` around a chain. -/
theorem cc_loop (g : NONote) (js : List Oc) : cc w 0 (js.map (sft (pow g))) ≤ 1 + pl g.1 + cc w (ω ^ g.repr) js := by
  cases js with
  | nil => exact Nat.zero_le _
  | cons x js =>
    have pg : (pow g).repr = ω ^ g.repr := repr_pow g
    have e : (x.2 + pow g).repr + 0 = x.2.repr + ω ^ g.repr := by rw [add_zero, NONote.repr_add, pg]
    have big : ω ^ (g.repr + 1) ≤ ω ^ (x.2.repr + ω ^ g.repr) :=
      opow_le_opow_right omega0_pos ((Order.succ_le_of_lt (lt_pow g.1 g.2)).trans le_add_self)
    have q : (pow g).repr + ω ^ (x.2.repr + ω ^ g.repr) = ω ^ (x.2.repr + ω ^ g.repr) := by
      rw [pg]
      refine (isPrincipal_add_omega0_opow _).add_eq_right (lt_of_lt_of_le ?_ big)
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ _)
    have i := cc_free (w := w) js q (rd_pow big)
    have k : rd 0 (x.2.1 + (pow g).1) ≤ rd (ω ^ g.repr) x.2.1 + (1 + pl g.1) := rd_last g x.2.1 x.2.2
    simp only [List.map_cons, cc, sft] at i ⊢
    rw [e]
    change w x.1 + rd 0 (x.2.1 + (pow g).1) + _ ≤ _
    omega

/-! ### Occurrences -/

/-- The letters of a script with the sums of the exponents around them. -/
def occ : Script → List Oc
  | .nil => []
  | .say p => [(p, 0)]
  | .seq s t => occ s ++ occ t
  | .loop s a => (occ s).map (sft (cnf a))

theorem occ_loop {y : Oc} : y ∈ occ (.loop s a) ↔ ∃ x ∈ occ s, sft (cnf a) x = y := List.mem_map

theorem occ_select (i : ℕ) (b : Bool) {x : Oc} : ∀ {s : Script}, x ∈ occ (select i b s) ↔ x ∈ occ s ∧ (x.1 == i) = b := by
  intro s
  induction s generalizing x with
  | nil => simp [select, occ]
  | say p =>
    simp only [select]
    split
    · next h => simp only [occ, List.mem_singleton]; constructor
                · rintro rfl; exact ⟨rfl, h⟩
                · exact fun q => q.1
    · next h => simp only [occ, List.mem_singleton, List.not_mem_nil, false_iff]; rintro ⟨rfl, k⟩; exact h k
  | seq s t u v => simp only [select, occ, List.mem_append, u, v]; tauto
  | loop s a u _ =>
    simp only [select, occ_loop, u]
    constructor
    · rintro ⟨y, ⟨h, k⟩, rfl⟩; exact ⟨⟨y, h, rfl⟩, k⟩
    · rintro ⟨⟨y, h, rfl⟩, k⟩; exact ⟨y, ⟨h, k⟩, rfl⟩

theorem absorb_nat {x y : K} (h : x < y) (n : ℕ) : ω ^ x * n < ω ^ y :=
  (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_pos _ omega0_pos)).trans_le
    (by rw [← opow_succ]; exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt h))

/-- The size of a live script lies between a power and a multiple of it, and the exponent belongs to one of its letters. -/
theorem lead (s : Script) (h : s.live = true) : ∃ x ∈ occ s, ω ^ x.2.repr ≤ s.size ∧ ∃ n : ℕ, s.size ≤ ω ^ x.2.repr * n := by
  induction s with
  | nil => cases h
  | say p =>
    have z : (ω:K) ^ (0 : NONote).repr = 1 := by rw [show (0 : NONote).repr = 0 from rfl, opow_zero]
    exact ⟨(p, 0), List.mem_singleton_self _, z.le, 1, by rw [z]; simp [size]⟩
  | seq s t u v =>
    have comb : ∀ x y : Oc, (ω:K) ^ x.2.repr ≤ s.size → (∃ n : ℕ, s.size ≤ ω ^ x.2.repr * n) → ω ^ y.2.repr ≤ t.size →
        (∃ n : ℕ, t.size ≤ ω ^ y.2.repr * n) → ∃ z, (z = x ∨ z = y) ∧ ω ^ z.2.repr ≤ s.size + t.size ∧ ∃ n : ℕ, s.size + t.size ≤ ω ^ z.2.repr * n := by
      rintro x y l1 ⟨n1, u1⟩ l2 ⟨n2, u2⟩
      rcases lt_or_ge x.2.repr y.2.repr with c | c
      · refine ⟨y, .inr rfl, l2.trans le_add_self, n2, ?_⟩
        have : s.size + t.size = t.size := by
          have a : s.size + ω ^ y.2.repr = ω ^ y.2.repr := (isPrincipal_add_omega0_opow _).add_eq_right (u1.trans_lt (absorb_nat c n1))
          rw [← Ordinal.add_sub_cancel_of_le l2, ← add_assoc, a]
        rw [this]; exact u2
      · refine ⟨x, .inl rfl, l1.trans le_self_add, n1 + n2, ?_⟩
        rw [Nat.cast_add, mul_add]
        exact add_le_add u1 (u2.trans (mul_le_mul_left (opow_le_opow_right omega0_pos c) _))
    simp only [live, Bool.or_eq_true] at h
    have zero : ∀ z : Script, ¬ z.live = true → z.size = 0 := fun z q => (dead z).mp (by simpa using q)
    simp only [occ, List.mem_append, size]
    by_cases hs : s.live = true
    · obtain ⟨x, mx, l1, u1⟩ := u hs
      by_cases ht : t.live = true
      · obtain ⟨y, my, l2, u2⟩ := v ht
        obtain ⟨z, e, r⟩ := comb x y l1 u1 l2 u2
        exact ⟨z, by rcases e with rfl | rfl <;> tauto, r⟩
      · rw [zero t ht, add_zero]; exact ⟨x, .inl mx, l1, u1⟩
    · obtain ⟨y, my, r⟩ := v (h.resolve_left hs)
      rw [zero s hs, zero_add]; exact ⟨y, .inr my, r⟩
  | loop s a u _ =>
    obtain ⟨x, mx, l, n, k⟩ := u h
    have e : (sft (cnf a) x).2.repr = x.2.repr + a.size := by rw [← cnf_exact a]; exact NONote.repr_add _ _
    refine ⟨sft (cnf a) x, occ_loop.mpr ⟨x, mx, rfl⟩, ?_, ?_⟩
    · rw [e, opow_add]; exact mul_le_mul_left l _
    · rw [e, opow_add]
      by_cases z : a.size = 0
      · refine ⟨n, ?_⟩; simp only [size, z, opow_zero, mul_one]; exact k
      · refine ⟨1, ?_⟩
        rw [Nat.cast_one, mul_one]
        refine (mul_le_mul_left k _).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_right (?_ : (n:K) * ω ^ a.size ≤ ω ^ a.size) _
        rcases n with _ | n
        · simp
        · exact (nat_succ_mul_opow_omega (pos_iff_ne_zero.mpr z) n).le

/-- The exponent of a loop around a loop is one power. -/
theorem loop_pow (hs : s.live = true) (ha : a.live = true) : ∃ x ∈ occ s, cnf (.loop s a) = pow (x.2 + cnf a) := by
  obtain ⟨x, mx, l, n, k⟩ := lead s hs
  refine ⟨x, mx, Subtype.ext (@ONote.repr_inj _ _ (cnf _).2 (pow _).2 |>.mp ?_)⟩
  change (cnf (.loop s a)).repr = (pow (x.2 + cnf a)).repr
  have p : 0 < a.size := pos ha
  rw [cnf_exact, repr_pow, NONote.repr_add, cnf_exact, size, opow_add]
  refine le_antisymm ((mul_le_mul_left k _).trans ?_) (mul_le_mul_left l _)
  rw [mul_assoc]
  refine mul_le_mul_right (?_ : (n:K) * ω ^ a.size ≤ ω ^ a.size) _
  rcases n with _ | n
  · simp
  · exact (nat_succ_mul_opow_omega p n).le

/-! ### The price of a script -/

/-- Letters below `d` have one rank, the later slots have increasing ranks. -/
def rk (d p : ℕ) : ℕ := p + 1 - d

abbrev Chain (d : ℕ) (js : List Oc) : Prop := js.Pairwise (fun x y => rk d y.1 < rk d x.1)

/-- Every chain of the script costs at most `n`. -/
def U (w : ℕ → ℕ) (d : ℕ) (t : Script) (n : ℕ) : Prop := ∀ js, (∀ x ∈ js, x ∈ occ t) → Chain d js → cc w 0 js ≤ n

/-- The letters of the script pay for it. -/
inductive Pay (w : ℕ → ℕ) (d : ℕ) : Script → ℕ → Prop
  | nil : Pay w d .nil 0
  | say (p : ℕ) : Pay w d (.say p) (w p)
  | seq {s t : Script} {m n : ℕ} : Pay w d s m → Pay w d t n → Pay w d (.seq s t) (m + n)
  | dead {s a : Script} {n : ℕ} : a.live = false → Pay w d s n → Pay w d (.loop s a) n
  | loop {s a : Script} {n : ℕ} : a.live = true → U w d (.loop s a) n → Pay w d (.loop s a) n

theorem occ_dead (h : a.live = false) : occ (.loop s a) = occ s := by
  have : sft (cnf a) = id := by
    funext x; rw [GeminiFiniteProofS2.cnf_eq_zero_of_live_false h]; exact Prod.ext rfl (GeminiFiniteProofS2.nonote_add_zero _)
  rw [occ, this, List.map_id]

theorem U.add (h : ∀ x ∈ occ t, x ∈ occ s ∨ x ∈ occ a) (hs : U w d s m) (ha : U w d a n) : U w d t (m + n) := by
  intro js mem ch
  obtain ⟨u, v, su, sv, hu, hv, l⟩ := cc_split (w := w) (τ := 0) js (fun x k => h x (mem x k))
  have := hs u hu (ch.sublist su); have := ha v hv (ch.sublist sv)
  omega

theorem Pay.chains (h : Pay w d t n) : U w d t n := by
  induction h with
  | nil => intro js mem _; cases js with
           | nil => exact Nat.zero_le _
           | cons x _ => cases mem x List.mem_cons_self
  | say p =>
    intro js mem ch
    match js, mem, ch with
    | [], _, _ => exact Nat.zero_le _
    | [x], mem, _ =>
      have := List.mem_singleton.mp (mem x List.mem_cons_self); subst this
      change w p + rd 0 _ + 0 ≤ _
      rw [rd_zero]; exact le_rfl
    | x :: y :: _, mem, ch =>
      have a := List.mem_singleton.mp (mem x List.mem_cons_self)
      have b := List.mem_singleton.mp (mem y (List.mem_cons_of_mem _ List.mem_cons_self))
      subst a; subst b
      exact absurd ((List.pairwise_cons.mp ch).1 _ List.mem_cons_self) (lt_irrefl _)
  | seq _ _ u v => exact U.add (fun x k => List.mem_append.mp k) u v
  | dead h _ u => intro js mem; rw [occ_dead h] at mem; exact u js mem
  | loop _ u => exact u

theorem U.mono (h : ∀ x ∈ occ s, x ∈ occ t) (k : U w d t n) : U w d s n := fun js mem => k js fun x q => h x (mem x q)

/-- The main step: the copies made by the elimination of a link inside a loop. -/
theorem U.link (one : w i = 1) (hd : d ≤ i) (hl : ∀ y ∈ occ s, y.1 ≤ i) (hx : U w d x m) (ha : a.live = true)
    (hb : (select i true s).live = true) (hs : U w d (.loop s a) n) : U w d (.loop (.seq x (select i false s)) (.loop (select i true s) a)) (m + n) := by
  obtain ⟨z, mz, e⟩ := loop_pow hb ha
  obtain ⟨mz, zi⟩ := (occ_select i true).mp mz
  have zi : z.1 = i := by simpa using zi
  set g := z.2 + cnf a with hg
  intro js mem ch
  have hocc : occ (.loop (.seq x (select i false s)) (.loop (select i true s) a)) = (occ x ++ occ (select i false s)).map (sft (pow g)) := by
    rw [← e]; rfl
  rw [hocc] at mem
  obtain ⟨ks, mk, rfl⟩ : ∃ ks : List Oc, (∀ y ∈ ks, y ∈ occ x ++ occ (select i false s)) ∧ ks.map (sft (pow g)) = js := by
    clear ch
    induction js with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons y js ih =>
      obtain ⟨ks, h1, h2⟩ := ih (fun y k => mem y (List.mem_cons_of_mem _ k))
      obtain ⟨q, h3, h4⟩ := List.mem_map.mp (mem y List.mem_cons_self)
      refine ⟨q :: ks, ?_, by rw [List.map_cons, h4, h2]⟩
      rintro r (_ | ⟨_, k⟩); exacts [h3, h1 r k]
  have ck : Chain d ks := List.pairwise_map.mp ch
  have l0 := cc_loop (w := w) g ks
  obtain ⟨u, v, su, sv, hu, hv, l⟩ := cc_split (w := w) (τ := ω ^ g.repr) ks (fun y k => List.mem_append.mp (mk y k))
  have l1 := hx u hu (ck.sublist su)
  have l2 := cc_anti (w := w) u (zero_le : (0:K) ≤ ω ^ g.repr)
  have ag : (cnf a).repr ≤ g.repr := by rw [hg, NONote.repr_add]; exact le_add_self
  have ab : (cnf a).repr + ω ^ g.repr = ω ^ g.repr :=
    (isPrincipal_add_omega0_opow _).add_eq_right (ag.trans_lt (lt_pow g.1 g.2))
  have l3 := cc_back (w := w) v ab
  have l4 := hs (sft (cnf a) z :: v.map (sft (cnf a))) (by
      rintro y (_ | ⟨_, k⟩)
      · exact occ_loop.mpr ⟨z, mz, rfl⟩
      · obtain ⟨q, h1, h2⟩ := List.mem_map.mp k
        exact occ_loop.mpr ⟨q, ((occ_select i false).mp (hv q h1)).1, h2⟩) (by
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr (ck.sublist sv)⟩
      intro y k
      obtain ⟨q, h1, rfl⟩ := List.mem_map.mp k
      obtain ⟨h3, h4⟩ := (occ_select i false).mp (hv q h1)
      have : q.1 ≠ i := by simpa using h4
      have := hl q h3
      change q.1 + 1 - d < z.1 + 1 - d
      omega)
  have l5 : cc w 0 (sft (cnf a) z :: v.map (sft (cnf a))) = 1 + pl g.1 + cc w (ω ^ g.repr) (v.map (sft (cnf a))) := by
    change w z.1 + rd 0 g.1 + cc w (ω ^ (g.repr + 0)) _ = _
    rw [zi, one, rd_zero, add_zero]
  omega

theorem occ_process (i : ℕ) {y : Oc} (t : Script) : ∀ {x : Script}, y ∈ occ (process i x t) → (∃ z ∈ occ x, z.1 = y.1) ∨ ∃ z ∈ occ t, z.1 = y.1 ∧ z.1 ≠ i := by
  induction t generalizing y with
  | nil => exact fun h => .inl ⟨y, h, rfl⟩
  | say p =>
    intro x h
    simp only [process] at h
    split at h
    · obtain ⟨z, k, rfl⟩ := occ_loop.mp h; exact .inl ⟨z, k, rfl⟩
    · next q => rcases List.mem_append.mp h with k | k
                · exact .inl ⟨y, k, rfl⟩
                · exact .inr ⟨y, k, rfl, by rw [List.mem_singleton.mp k]; exact q⟩
  | seq s t u v =>
    intro x h
    rcases v h with ⟨z, k, e⟩ | ⟨z, k, e⟩
    · rcases u k with ⟨q, k, f⟩ | ⟨q, k, f, g⟩
      · exact .inl ⟨q, k, f.trans e⟩
      · exact .inr ⟨q, List.mem_append_left _ k, f.trans e, g⟩
    · exact .inr ⟨z, List.mem_append_right _ k, e⟩
  | loop s a u _ =>
    intro x h
    have sel : ∀ z ∈ occ (select i false s), ∃ q ∈ occ (.loop s a), q.1 = z.1 ∧ q.1 ≠ i := fun z k => by
      obtain ⟨k, n⟩ := (occ_select i false).mp k
      exact ⟨_, occ_loop.mpr ⟨z, k, rfl⟩, rfl, by change z.1 ≠ i; simpa using n⟩
    simp only [process] at h
    split at h
    · split at h
      · obtain ⟨z, k, rfl⟩ := occ_loop.mp h
        rcases List.mem_append.mp k with k | k
        · exact .inl ⟨z, k, rfl⟩
        · exact .inr (sel z k)
      · rcases List.mem_append.mp h with k | k
        · exact .inl ⟨y, k, rfl⟩
        · obtain ⟨z, k', e⟩ := occ_loop.mp k; subst e; exact .inr (sel z k')
    · rcases u h with k | ⟨z, k, e⟩
      · exact .inl k
      · exact .inr ⟨_, occ_loop.mpr ⟨z, k, rfl⟩, e⟩

/-- **The elimination of a link adds the prices.** -/
theorem Pay.process (one : w i = 1) (hd : d ≤ i) (ht : Pay w d t n) : ∀ {x m}, (∀ y ∈ occ x, y.1 < i) → (∀ y ∈ occ t, y.1 ≤ i) → Pay w d x m →
    Pay w d (process i x t) (m + n) := by
  induction ht with
  | nil => intro x m _ _ h; exact h
  | say p =>
    intro x m _ _ h
    simp only [Script.process]
    split
    · next e =>
      refine .loop rfl ?_
      intro js mem ch
      have e1 : cnf (.say 0) = pow 0 := GeminiFiniteProofS2.nonote_pow_zero.symm
      obtain ⟨ks, mk, rfl⟩ : ∃ ks : List Oc, (∀ y ∈ ks, y ∈ occ x) ∧ ks.map (sft (pow 0)) = js := by
        clear ch
        induction js with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons y js ih =>
          obtain ⟨ks, h1, h2⟩ := ih (fun y k => mem y (List.mem_cons_of_mem _ k))
          obtain ⟨q, h3, h4⟩ := occ_loop.mp (mem y List.mem_cons_self)
          refine ⟨q :: ks, ?_, by rw [List.map_cons, ← e1, h4, e1, h2]⟩
          rintro r (_ | ⟨_, k⟩); exacts [h3, h1 r k]
      have l0 := cc_loop (w := w) 0 ks
      have l1 := h.chains ks mk (List.pairwise_map.mp ch)
      have l2 := cc_anti (w := w) ks (zero_le : (0:K) ≤ ω ^ (0:NONote).repr)
      have l3 : pl (0:NONote).1 = 0 := rfl
      rw [e, one]; omega
    · exact .seq h (.say p)
  | seq _ _ u v =>
    intro x m lx lt h
    have a := u lx (fun y k => lt y (List.mem_append_left _ k)) h
    rw [← Nat.add_assoc]
    refine v ?_ (fun y k => lt y (List.mem_append_right _ k)) a
    intro y k
    rcases occ_process i _ k with ⟨z, k, e⟩ | ⟨z, k, e, f⟩
    · rw [← e]; exact lx z k
    · have := lt z (List.mem_append_left _ k); omega
  | dead ha _ u =>
    intro x m lx lt h
    simp only [Script.process, ha, Bool.false_eq_true, ↓reduceIte]
    rw [occ_dead ha] at lt
    exact u lx lt h
  | @loop s a n ha hs =>
    intro x m lx lt h
    have ls : ∀ y ∈ occ s, y.1 ≤ i := fun y k => lt (sft (cnf a) y) (occ_loop.mpr ⟨y, k, rfl⟩)
    simp only [Script.process, ha, ↓reduceIte]
    split
    · next hb => exact .loop (by simpa [live] using hb) (U.link one hd ls h.chains ha hb hs)
    · refine .seq h (.loop ha (hs.mono fun y k => ?_))
      obtain ⟨z, k', e⟩ := occ_loop.mp k
      exact occ_loop.mpr ⟨z, ((occ_select i false).mp k').1, e⟩

/-- **The letters of a word pay for its script.** -/
theorem Pay.read (hw : ∀ p, d ≤ p → w p = 1) : ∀ (u : RawPointerWords.Word) (i : ℕ), d ≤ i → (∀ k (h : k < u.length), u[k] < i + k) →
    Pay w d (read i u) (u.map w).sum ∧ ∀ y ∈ occ (read i u), y.1 < i := by
  intro u
  induction u with
  | nil => intro i _ _; exact ⟨.nil, fun y k => by cases k⟩
  | cons p u ih =>
    intro i hi sc
    obtain ⟨a, b⟩ := ih (i + 1) (Nat.le_succ_of_le hi) (fun k h => by
      have := sc (k + 1) (Nat.succ_lt_succ h); simp only [List.getElem_cons_succ] at this; omega)
    have hp : p < i := sc 0 (Nat.succ_pos _)
    have lp : ∀ y ∈ occ (.say p), y.1 < i := fun y k => by rw [List.mem_singleton.mp k]; exact hp
    refine ⟨?_, fun y k => ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact a.process (hw i hi) hi lp (fun y k => Nat.lt_succ_iff.mp (b y k)) (.say p)
    · rcases occ_process i _ k with ⟨z, k, e⟩ | ⟨z, k, e, f⟩
      · rw [← e]; exact lp z k
      · have := b z k; omega

/-! ### The sorted sum -/

/-- The price of a sum: `δ` for the leaf of each term, and the word of its exponent. -/
def cS (δ : Option Expr → ℕ) : Cnf → ℕ
  | [] => 0
  | (o, e) :: t => δ o + pl e.1 + cS δ t

theorem cS_onto (δ : Option Expr → ℕ) (o : Option Expr) (e : NONote) (ys : Cnf) : ∀ xs, cS δ (cnfAddOnto o e ys xs) ≤ cS δ xs + cS δ ys
  | [] => by rw [cnfAddOnto]; omega
  | (o1, e1) :: t => by
    have := cS_onto δ o e ys t
    rw [cnfAddOnto, cS]
    split
    · omega
    · rw [cS]; omega

theorem cS_add (δ : Option Expr → ℕ) (c b : Cnf) : cS δ (cnfAdd c b) ≤ cS δ c + cS δ b := by
  rcases b with _ | ⟨⟨o, e⟩, t⟩
  · exact Nat.le_add_right _ _
  · exact cS_onto δ o e _ c

/-- The leaf of a letter. -/
def lf (d : ℕ) (kids : Fin d → Expr) (p : ℕ) : Option Expr := if h : p < d then some (kids ⟨p, h⟩) else none

theorem onto_mem {o : Option Expr} {e : NONote} {ys : Cnf} {z} : ∀ {xs}, z ∈ cnfAddOnto o e ys xs → z ∈ xs ∨ z ∈ ys
  | [], h => .inr h
  | (o1, e1) :: t, h => by
    rw [cnfAddOnto] at h
    split at h
    · exact .inr h
    · rcases h with _ | ⟨_, h⟩
      · exact .inl List.mem_cons_self
      · exact (onto_mem h).imp_left (List.mem_cons_of_mem _)

theorem term_occ (kids : Fin d → Expr) (s : Script) : ∀ z ∈ scriptToCnf d kids s, ∃ y ∈ occ s, y.2 = z.2 ∧ lf d kids y.1 = z.1 := by
  induction s with
  | nil => intro z h; cases h
  | say p =>
    intro z h
    rw [scriptToCnf] at h
    split at h
    · next q => rw [List.mem_singleton.mp h]; exact ⟨(p, 0), List.mem_singleton_self _, rfl, dif_pos q⟩
    · next q => rw [List.mem_singleton.mp h]; exact ⟨(p, 0), List.mem_singleton_self _, rfl, dif_neg q⟩
  | seq s t u v =>
    intro z h
    have : z ∈ scriptToCnf d kids s ∨ z ∈ scriptToCnf d kids t := by
      rw [scriptToCnf] at h
      generalize scriptToCnf d kids t = b at h ⊢
      rcases b with _ | ⟨⟨o, e⟩, b⟩
      · exact .inl h
      · exact onto_mem h
    rcases this with h | h
    · obtain ⟨y, k, r⟩ := u z h; exact ⟨y, List.mem_append_left _ k, r⟩
    · obtain ⟨y, k, r⟩ := v z h; exact ⟨y, List.mem_append_right _ k, r⟩
  | loop s a u _ =>
    intro z h
    rw [scriptToCnf] at h
    generalize scriptToCnf d kids s = b at h u
    rcases b with _ | ⟨⟨o, e⟩, b⟩
    · cases h
    · simp only [cnfMulPow] at h
      split at h
      · rw [List.mem_singleton.mp h]
        obtain ⟨y, k, e1, e2⟩ := u (o, e) List.mem_cons_self
        exact ⟨_, occ_loop.mpr ⟨y, k, rfl⟩, by rw [sft, e1], e2⟩
      · next q =>
        obtain ⟨y, k, e1, e2⟩ := u z h
        refine ⟨_, occ_loop.mpr ⟨y, k, rfl⟩, ?_, e2⟩
        rw [sft, GeminiFiniteProofS2.nonote_eq_zero_of_not_pos q, GeminiFiniteProofS2.nonote_add_zero, e1]

/-- **The sorted sum of a script costs at most its price.** -/
theorem Pay.cost {δ : Option Expr → ℕ} (kids : Fin d → Expr) (hδ : ∀ p, δ (lf d kids p) ≤ w p) (h : Pay w d t n) : cS δ (scriptToCnf d kids t) ≤ n := by
  induction h with
  | nil => exact le_rfl
  | say p =>
    have k := hδ p
    have z : pl (0:NONote).1 = 0 := rfl
    unfold lf at k
    rw [scriptToCnf]
    split <;> rename_i q <;> simp only [q, ↓reduceDIte] at k <;> simp only [cS, z] <;> omega
  | seq _ _ u v => rw [scriptToCnf]; exact (cS_add _ _ _).trans (Nat.add_le_add u v)
  | @dead s a n ha _ u =>
    rw [scriptToCnf, GeminiFiniteProofS2.cnf_eq_zero_of_live_false ha]
    generalize scriptToCnf d kids s = b at u ⊢
    rcases b with _ | ⟨⟨o, e⟩, b⟩
    · exact u
    · rw [cnfMulPow, if_neg (lt_irrefl _)]; exact u
  | @loop s a n ha hs =>
    have m := term_occ kids (.loop s a)
    have p := (GeminiFiniteProofS2.live_iff_cnf_pos a).mp ha
    rw [scriptToCnf] at m ⊢
    generalize scriptToCnf d kids s = b at m ⊢
    rcases b with _ | ⟨⟨o, e⟩, b⟩
    · exact Nat.zero_le _
    · rw [cnfMulPow, if_pos p] at m ⊢
      obtain ⟨y, k, e1, e2⟩ := m _ (List.mem_singleton_self _)
      have c := hs [y] (fun x q => by rw [List.mem_singleton.mp q]; exact k) (List.pairwise_singleton _ _)
      have l := hδ y.1
      change w y.1 + rd 0 y.2.1 + 0 ≤ n at c
      rw [rd_zero, e1] at c
      rw [e2] at l
      simp only [cS]; dsimp only at c l; omega

#print axioms Pay.read
#print axioms Pay.cost

end LogicUnity.CrossRepo.RoadMixedCost

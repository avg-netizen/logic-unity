import LogicUnity.CrossRepo.RoadFootOrderEnds
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.PiNat
/-!
# Checking the order of ranks by finite automata: soundness, once and for all

A system whose steps are read by a finite automaton, and a proposed automaton for "rank x ≤ rank y". This module says which finite computations suffice for a proof.
The data come from a program (`foothills/Q/proveorder.py --lean`); nobody has to trust it. All checks are Boolean functions that the kernel evaluates.

Elements are read as infinite words of letters `< s` that are 0 from some place on. `run δ q w t` is the state after t letters.
* `total_of`, `trans_of`, `down_of`: closed finite sets of reachable states.
* `all_of`: "some step y exists". States carry sets of states of the automaton for y; each member has a predecessor, so y is read off backwards.
* **`wf_of`**: no infinite descent. A counter on finitely many states that never grows and drops when a new element begins. The proof takes a limit word of a descending sequence (compactness).
* **`cert`**: all together: all runs end, and the automaton reads the order of the ranks.
* `Fm`, `link_of`: linear formulas on natural numbers, and the check that an automaton reads such a formula (derivatives by binary digits).
* `rank_eq_of`: from the order to a formula for the rank.
-/
namespace LogicUnity.CrossRepo.RoadFootCert
open Ordinal Filter Topology

/-! ## Finite data -/
/-- search trees with keys and values -/
inductive T | l | n (a : T) (k v : ℕ) (b : T)
/-- 0 if the key is missing, otherwise the value plus 1 (by the recursor itself: this is faster in the kernel) -/
noncomputable def T.find (t : T) : ℕ → ℕ :=
  T.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ k v _ fa fb i => Bool.rec (Bool.rec (fb i) (fa i) (Nat.blt i k)) (v + 1) (Nat.beq i k)) t
theorem T.find_n (a b : T) (k v i : ℕ) : (T.n a k v b).find i = bif Nat.beq i k then v + 1 else bif Nat.blt i k then a.find i else b.find i := by
  show Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (b.find i) (a.find i) (Nat.blt i k)) (v + 1) (Nat.beq i k) = _
  cases Nat.beq i k <;> cases Nat.blt i k <;> rfl
def T.all : T → (ℕ → ℕ → Bool) → Bool
  | .l, _ => true
  | .n a k v b, p => p k v && (a.all p && b.all p)
theorem T.of_all {t : T} {p : ℕ → ℕ → Bool} (h : t.all p = true) {i v : ℕ} (hi : t.find i = v + 1) : p i v = true := by
  induction t with
  | l => exact absurd hi (Nat.succ_ne_zero v).symm
  | n a k w b iha ihb =>
    simp only [T.all, Bool.and_eq_true] at h
    rw [T.find_n] at hi
    cases hk : Nat.beq i k with
    | true =>
      rw [hk] at hi; simp only [cond_true] at hi
      have : i = k := Nat.eq_of_beq_eq_true hk
      have hw : w = v := by omega
      subst this; subst hw; exact h.1
    | false =>
      rw [hk] at hi; simp only [cond_false] at hi
      cases hl : Nat.blt i k with
      | true => rw [hl] at hi; exact iha h.2.1 hi
      | false => rw [hl] at hi; exact ihb h.2.2 hi
/-- a check on a tree in three parts, so that large checks can be cut into several theorems -/
theorem T.all_n {a b : T} {k v : ℕ} {p : ℕ → ℕ → Bool} (h : p k v = true) (ha : a.all p = true) (hb : b.all p = true) : (T.n a k v b).all p = true := by
  simp [T.all, h, ha, hb]
noncomputable def allB (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun n ih => Bool.rec false ih (p n)) n
theorem allB_s (n : ℕ) (p : ℕ → Bool) : allB (n + 1) p = (p n && allB n p) := by
  show Bool.rec (motive := fun _ => Bool) false (allB n p) (p n) = _
  cases p n <;> rfl
theorem of_allB {n : ℕ} {p : ℕ → Bool} (h : allB n p = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allB_s, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact ih h.2 h'
    · exact h.1
def anyB : ℕ → (ℕ → Bool) → Bool | 0, _ => false | n + 1, p => p n || anyB n p
theorem of_anyB {n : ℕ} {p : ℕ → Bool} (h : anyB n p = true) : ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyB] at h
  | succ n ih =>
    simp only [anyB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨i, hi, hp⟩ := ih h; exact ⟨i, by omega, hp⟩
/-- a table packed into one number: w bits for each entry, m entries for each state -/
def look (D w m q a : ℕ) : ℕ := (D >>> (w * (m * q + a))) % 2 ^ w

/-! ## Runs -/
def run (δ : ℕ → ℕ → ℕ) (q : ℕ) (w : ℕ → ℕ) : ℕ → ℕ | 0 => q | t + 1 => δ (run δ q w t) (w t)
theorem run_congr {δ : ℕ → ℕ → ℕ} {q : ℕ} {w w' : ℕ → ℕ} {N : ℕ} (h : ∀ t < N, w t = w' t) : ∀ t ≤ N, run δ q w t = run δ q w' t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, ih (by omega), h t (by omega)]
/-- the pair of two words as one word -/
def pw (s : ℕ) (u v : ℕ → ℕ) (t : ℕ) : ℕ := u t * s + v t

/-- an automaton: number of states, transitions, accepting states -/
structure Aut where
  m : ℕ
  δ : ℕ → ℕ → ℕ
  acc : ℕ → Bool
/-- states stay below m ≤ 256, and padding changes nothing -/
noncomputable def Aut.ok (A : Aut) (n : ℕ) : Bool := Nat.ble A.m 256 && (Nat.blt 0 A.m && allB A.m fun q => (A.acc (A.δ q 0) == A.acc q) && allB n fun a => Nat.blt (A.δ q a) A.m)

variable {s : ℕ}
def Word (s : ℕ) (u : ℕ → ℕ) : Prop := ∀ t, u t < s
def Zero (N : ℕ) (u : ℕ → ℕ) : Prop := ∀ t, N ≤ t → u t = 0
theorem Zero.mono {N M : ℕ} {u : ℕ → ℕ} (h : Zero N u) (hm : N ≤ M) : Zero M u := fun t ht => h t (hm.trans ht)
theorem pw_lt {u v : ℕ → ℕ} (hu : Word s u) (hv : Word s v) (t : ℕ) : pw s u v t < s * s := by
  have h1 := hu t; have h2 := hv t
  calc u t * s + v t < u t * s + s := by omega
    _ = (u t + 1) * s := by ring
    _ ≤ s * s := Nat.mul_le_mul_right s h1

/-- the automaton accepts the word -/
def Aut.Holds (A : Aut) (w : ℕ → ℕ) : Prop := ∃ N, Zero N w ∧ A.acc (run A.δ 0 w N) = true

section aut
variable {A : Aut} {n : ℕ} (hA : A.ok n = true)
include hA
theorem ok_acc {q : ℕ} (hq : q < A.m) : A.acc (A.δ q 0) = A.acc q := by
  simp only [Aut.ok, Bool.and_eq_true] at hA
  have := of_allB hA.2.2 hq
  simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
theorem ok_lt {q a : ℕ} (hq : q < A.m) (ha : a < n) : A.δ q a < A.m := by
  simp only [Aut.ok, Bool.and_eq_true] at hA
  have := of_allB hA.2.2 hq
  simp only [Bool.and_eq_true] at this
  exact Nat.le_of_ble_eq_true (of_allB this.2 ha)
theorem ok_pos : 0 < A.m := by
  simp only [Aut.ok, Bool.and_eq_true] at hA; exact Nat.le_of_ble_eq_true hA.2.1
theorem ok_le : A.m ≤ 256 := by
  simp only [Aut.ok, Bool.and_eq_true] at hA; exact Nat.le_of_ble_eq_true hA.1
theorem run_lt {q : ℕ} (hq : q < A.m) {w : ℕ → ℕ} (hw : ∀ t, w t < n) (t : ℕ) : run A.δ q w t < A.m := by
  induction t with
  | zero => exact hq
  | succ t ih => exact ok_lt hA ih (hw t)
theorem acc_stable {q : ℕ} (hq : q < A.m) {w : ℕ → ℕ} (hw : ∀ t, w t < n) {N t : ℕ} (hz : Zero N w) (ht : N ≤ t) :
    A.acc (run A.δ q w t) = A.acc (run A.δ q w N) := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [run, hz t ht, ok_acc hA (run_lt hA hq hw t), ih]
theorem holds_iff {w : ℕ → ℕ} (hw : ∀ t, w t < n) {N : ℕ} (hz : Zero N w) : A.Holds w ↔ A.acc (run A.δ 0 w N) = true := by
  constructor
  · rintro ⟨M, hM, h⟩
    rcases le_total N M with h' | h'
    · rwa [acc_stable hA (ok_pos hA) hw hz h'] at h
    · rwa [acc_stable hA (ok_pos hA) hw hM h']
  · intro h; exact ⟨N, hz, h⟩
end aut

theorem zero_pw {N : ℕ} {u v : ℕ → ℕ} (hu : Zero N u) (hv : Zero N v) : Zero N (pw s u v) := fun t ht => by simp [pw, hu t ht, hv t ht]

/-! ## The five checks. L reads "x ≤ y", R reads "x steps to y". -/
section checks
variable (L R : Aut) (s)

noncomputable def ckTotal (t : T) : Bool := !(Nat.beq (t.find 0) 0) && t.all fun k _ => (L.acc (k / 256) || L.acc (k % 256)) &&
  allB s fun a => allB s fun b => !(Nat.beq (t.find (L.δ (k / 256) (a * s + b) * 256 + L.δ (k % 256) (b * s + a))) 0)
noncomputable def ndTrans (t : T) (k _v : ℕ) : Bool := (!(L.acc (k / 65536) && L.acc (k / 256 % 256)) || L.acc (k % 256)) &&
  allB s fun a => allB s fun b => allB s fun c =>
    !(Nat.beq (t.find (L.δ (k / 65536) (a * s + b) * 65536 + L.δ (k / 256 % 256) (b * s + c) * 256 + L.δ (k % 256) (a * s + c))) 0)
noncomputable def ckTrans (t : T) : Bool := !(Nat.beq (t.find 0) 0) && t.all (ndTrans s L t)
noncomputable def ckDown (t : T) : Bool := !(Nat.beq (t.find 0) 0) && t.all fun k _ => !(R.acc (k / 256) && L.acc (k % 256)) &&
  allB s fun a => allB s fun b => !(Nat.beq (t.find (R.δ (k / 256) (a * s + b) * 256 + L.δ (k % 256) (a * s + b))) 0)

variable {L R s}
theorem pos_of {n : ℕ} (h : (!(Nat.beq n 0)) = true) : ∃ v, n = v + 1 := by
  rcases n with _ | n
  · simp at h
  · exact ⟨n, rfl⟩

theorem trans_parts {t : T} (h0 : (!(Nat.beq (t.find 0) 0)) = true) (h : t.all (ndTrans s L t) = true) : ckTrans s L t = true := by
  rw [ckTrans, h0, h]; rfl

theorem total_of (hL : L.ok (s * s) = true) {t : T} (h : ckTotal s L t = true) {x y : ℕ → ℕ} (hx : Word s x) (hy : Word s y) {N : ℕ} (zx : Zero N x) (zy : Zero N y) :
    L.Holds (pw s x y) ∨ L.Holds (pw s y x) := by
  simp only [ckTotal, Bool.and_eq_true] at h
  have inv : ∀ t', ∃ v, t.find (run L.δ 0 (pw s x y) t' * 256 + run L.δ 0 (pw s y x) t') = v + 1 := by
    intro t'
    induction t' with
    | zero => simpa [run] using pos_of h.1
    | succ t' ih =>
      obtain ⟨v, hv⟩ := ih
      have h1 := run_lt hL (ok_pos hL) (pw_lt hy hx) t'
      have h2 := ok_le hL
      have h3 := T.of_all h.2 hv
      simp only [Bool.and_eq_true] at h3
      have h4 := pos_of (of_allB (of_allB h3.2 (hx t')) (hy t'))
      rwa [show (run L.δ 0 (pw s x y) t' * 256 + run L.δ 0 (pw s y x) t') / 256 = run L.δ 0 (pw s x y) t' by omega,
        show (run L.δ 0 (pw s x y) t' * 256 + run L.δ 0 (pw s y x) t') % 256 = run L.δ 0 (pw s y x) t' by omega] at h4
  obtain ⟨v, hv⟩ := inv N
  have h1 := run_lt hL (ok_pos hL) (pw_lt hy hx) N
  have h2 := ok_le hL
  have h3 := T.of_all h.2 hv
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h3
  rw [holds_iff hL (pw_lt hx hy) (zero_pw zx zy), holds_iff hL (pw_lt hy hx) (zero_pw zy zx)]
  have h4 := h3.1
  rwa [show (run L.δ 0 (pw s x y) N * 256 + run L.δ 0 (pw s y x) N) / 256 = run L.δ 0 (pw s x y) N by omega,
    show (run L.δ 0 (pw s x y) N * 256 + run L.δ 0 (pw s y x) N) % 256 = run L.δ 0 (pw s y x) N by omega] at h4

theorem down_of (hL : L.ok (s * s) = true) (hR : R.ok (s * s) = true) {t : T} (h : ckDown s L R t = true) {x y : ℕ → ℕ} (hx : Word s x) (hy : Word s y) {N : ℕ}
    (zx : Zero N x) (zy : Zero N y) (hr : R.Holds (pw s x y)) : ¬ L.Holds (pw s x y) := by
  simp only [ckDown, Bool.and_eq_true] at h
  have inv : ∀ t', ∃ v, t.find (run R.δ 0 (pw s x y) t' * 256 + run L.δ 0 (pw s x y) t') = v + 1 := by
    intro t'
    induction t' with
    | zero => simpa [run] using pos_of h.1
    | succ t' ih =>
      obtain ⟨v, hv⟩ := ih
      have h1 := run_lt hL (ok_pos hL) (pw_lt hx hy) t'
      have h2 := ok_le hL
      have h3 := T.of_all h.2 hv
      simp only [Bool.and_eq_true] at h3
      have h4 := pos_of (of_allB (of_allB h3.2 (hx t')) (hy t'))
      rwa [show (run R.δ 0 (pw s x y) t' * 256 + run L.δ 0 (pw s x y) t') / 256 = run R.δ 0 (pw s x y) t' by omega,
        show (run R.δ 0 (pw s x y) t' * 256 + run L.δ 0 (pw s x y) t') % 256 = run L.δ 0 (pw s x y) t' by omega] at h4
  obtain ⟨v, hv⟩ := inv N
  have h1 := run_lt hL (ok_pos hL) (pw_lt hx hy) N
  have h2 := ok_le hL
  have h3 := T.of_all h.2 hv
  simp only [Bool.and_eq_true] at h3
  rw [holds_iff hL (pw_lt hx hy) (zero_pw zx zy)]
  rw [holds_iff hR (pw_lt hx hy) (zero_pw zx zy)] at hr
  have h4 := h3.1
  rw [show (run R.δ 0 (pw s x y) N * 256 + run L.δ 0 (pw s x y) N) / 256 = run R.δ 0 (pw s x y) N by omega,
    show (run R.δ 0 (pw s x y) N * 256 + run L.δ 0 (pw s x y) N) % 256 = run L.δ 0 (pw s x y) N by omega, hr] at h4
  simpa using h4

theorem trans_of (hL : L.ok (s * s) = true) {t : T} (h : ckTrans s L t = true) {x y z : ℕ → ℕ} (hx : Word s x) (hy : Word s y) (hz : Word s z) {N : ℕ}
    (zx : Zero N x) (zy : Zero N y) (zz : Zero N z) (h12 : L.Holds (pw s x y)) (h23 : L.Holds (pw s y z)) : L.Holds (pw s x z) := by
  simp only [ckTrans, Bool.and_eq_true] at h
  have h : _ ∧ t.all (fun k v => ndTrans s L t k v) = true := h
  simp only [ndTrans] at h
  have hm := ok_le hL
  have dec : ∀ p q r : ℕ, q < 256 → r < 256 → (p * 65536 + q * 256 + r) / 65536 = p ∧ (p * 65536 + q * 256 + r) / 256 % 256 = q ∧ (p * 65536 + q * 256 + r) % 256 = r := by
    intro p q r h1 h2; omega
  have inv : ∀ t', ∃ v, t.find (run L.δ 0 (pw s x y) t' * 65536 + run L.δ 0 (pw s y z) t' * 256 + run L.δ 0 (pw s x z) t') = v + 1 := by
    intro t'
    induction t' with
    | zero => simpa [run] using pos_of h.1
    | succ t' ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨e1, e2, e3⟩ := dec (run L.δ 0 (pw s x y) t') _ _ ((run_lt hL (ok_pos hL) (pw_lt hy hz) t').trans_le hm) ((run_lt hL (ok_pos hL) (pw_lt hx hz) t').trans_le hm)
      have h3 := T.of_all h.2 hv
      simp only [Bool.and_eq_true] at h3
      have h4 := pos_of (of_allB (of_allB (of_allB h3.2 (hx t')) (hy t')) (hz t'))
      rwa [e1, e2, e3] at h4
  obtain ⟨v, hv⟩ := inv N
  obtain ⟨e1, e2, e3⟩ := dec (run L.δ 0 (pw s x y) N) _ _ ((run_lt hL (ok_pos hL) (pw_lt hy hz) N).trans_le hm) ((run_lt hL (ok_pos hL) (pw_lt hx hz) N).trans_le hm)
  have h3 := T.of_all h.2 hv
  simp only [Bool.and_eq_true] at h3
  rw [holds_iff hL (pw_lt hx hy) (zero_pw zx zy)] at h12
  rw [holds_iff hL (pw_lt hy hz) (zero_pw zy zz)] at h23
  rw [holds_iff hL (pw_lt hx hz) (zero_pw zx zz)]
  have h4 := h3.1
  rw [e1, e2, e3, h12, h23] at h4
  simpa using h4

/-! ### Some step exists -/
/-- certificate: states i of a machine reading (z,x), with a state of L reading (x,z) and a list of codes r*256+k: r reads (x,y) in R, k reads (z,y) in L -/
structure Sub where
  m : ℕ
  δ : ℕ → ℕ → ℕ
  lab : ℕ → ℕ
  set : ℕ → List ℕ
  K : ℕ
def zeros (δ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ | 0, q => q | k + 1, q => δ (zeros δ k q) 0
variable (L R s) in
noncomputable def ckAll (S : Sub) : Bool := Nat.blt 0 S.m && (Nat.beq (S.lab 0) 0 && ((S.set 0).all (fun c => Nat.beq c 0) && allB S.m fun i =>
  (L.acc (S.lab i) || (S.set (zeros S.δ S.K i)).any fun c => R.acc (c / 256) && L.acc (c % 256)) &&
  allB s fun z => allB s fun x => Nat.blt (S.δ i (z * s + x)) S.m && (Nat.beq (S.lab (S.δ i (z * s + x))) (L.δ (S.lab i) (x * s + z)) &&
    (S.set (S.δ i (z * s + x))).all fun c => (S.set i).any fun q => anyB s fun b =>
      Nat.beq c (R.δ (q / 256) (x * s + b) * 256 + L.δ (q % 256) (z * s + b)))))

theorem all_of (hL : L.ok (s * s) = true) (hR : R.ok (s * s) = true) {S : Sub} (h : ckAll s L R S = true) {x z : ℕ → ℕ} (hx : Word s x) (hz : Word s z) {N : ℕ}
    (zx : Zero N x) (zz : Zero N z) (hn : ¬ L.Holds (pw s x z)) : ∃ y M, Word s y ∧ Zero M y ∧ R.Holds (pw s x y) ∧ L.Holds (pw s z y) := by
  simp only [ckAll, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have s0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (hx 0)
  have hm := ok_le hL
  set D := run S.δ 0 (pw s z x) with hD
  have hi : ∀ t, D t < S.m ∧ S.lab (D t) = run L.δ 0 (pw s x z) t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_of_ble_eq_true h0, Nat.eq_of_beq_eq_true h1⟩
    | succ t ih =>
      have h4 := of_allB h3 ih.1
      simp only [Bool.and_eq_true] at h4
      have h5 := of_allB (of_allB h4.2 (hz t)) (hx t)
      simp only [Bool.and_eq_true] at h5
      refine ⟨Nat.le_of_ble_eq_true h5.1, ?_⟩
      have := Nat.eq_of_beq_eq_true h5.2.1
      show S.lab (S.δ (D t) (z t * s + x t)) = L.δ (run L.δ 0 (pw s x z) t) (x t * s + z t)
      rw [this, ih.2]
  have back : ∀ t, ∀ c ∈ S.set (D t), ∃ b, Word s b ∧ Zero t b ∧ c = run R.δ 0 (pw s x b) t * 256 + run L.δ 0 (pw s z b) t := by
    intro t
    induction t with
    | zero =>
      intro c hc
      have := List.all_eq_true.1 h2 c hc
      exact ⟨fun _ => 0, fun _ => s0, fun _ _ => rfl, by simpa [run] using Nat.eq_of_beq_eq_true this⟩
    | succ t ih =>
      intro c hc
      have h4 := of_allB h3 (hi t).1
      simp only [Bool.and_eq_true] at h4
      have h5 := of_allB (of_allB h4.2 (hz t)) (hx t)
      simp only [Bool.and_eq_true] at h5
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 (List.all_eq_true.1 h5.2.2 c hc)
      obtain ⟨b0, hb0, hc0⟩ := of_anyB hq'
      obtain ⟨b, wb, zb, rfl⟩ := ih q hq
      have cl : ∀ t' < t, Function.update b t b0 t' = b t' := fun t' ht' => Function.update_of_ne (by omega) _ _
      have lt := (run_lt hL (ok_pos hL) (pw_lt hz wb) t).trans_le hm
      refine ⟨Function.update b t b0, fun t' => ?_, fun t' ht' => ?_, ?_⟩
      · rcases eq_or_ne t' t with rfl | hne
        · simpa using hb0
        · rw [Function.update_of_ne hne]; exact wb t'
      · rw [Function.update_of_ne (by omega)]; exact zb t' (by omega)
      · rw [Nat.eq_of_beq_eq_true hc0, run, run,
          run_congr (w := pw s x (Function.update b t b0)) (w' := pw s x b) (N := t) (fun t' ht' => by simp only [pw, cl t' ht']) t le_rfl,
          run_congr (w := pw s z (Function.update b t b0)) (w' := pw s z b) (N := t) (fun t' ht' => by simp only [pw, cl t' ht']) t le_rfl]
        simp only [pw, Function.update_self]
        rw [show (run R.δ 0 (pw s x b) t * 256 + run L.δ 0 (pw s z b) t) / 256 = run R.δ 0 (pw s x b) t by omega,
          show (run R.δ 0 (pw s x b) t * 256 + run L.δ 0 (pw s z b) t) % 256 = run L.δ 0 (pw s z b) t by omega]
  have zr : ∀ k, D (N + k) = zeros S.δ k (D N) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show S.δ (D (N + k)) (z (N + k) * s + x (N + k)) = _
      rw [zz _ (by omega), zx _ (by omega), ih]; simp [zeros]
  have h4 := of_allB h3 (hi N).1
  simp only [Bool.and_eq_true] at h4
  have h5 := h4.1
  rw [holds_iff hL (pw_lt hx hz) (zero_pw zx zz)] at hn
  rw [(hi N).2, Bool.eq_false_iff.2 hn, Bool.false_or, ← zr] at h5
  obtain ⟨c, hc, hc'⟩ := List.any_eq_true.1 h5
  obtain ⟨b, wb, zb, rfl⟩ := back _ c hc
  have lt := (run_lt hL (ok_pos hL) (pw_lt hz wb) (N + S.K)).trans_le hm
  rw [show (run R.δ 0 (pw s x b) (N + S.K) * 256 + run L.δ 0 (pw s z b) (N + S.K)) / 256 = run R.δ 0 (pw s x b) (N + S.K) by omega,
    show (run R.δ 0 (pw s x b) (N + S.K) * 256 + run L.δ 0 (pw s z b) (N + S.K)) % 256 = run L.δ 0 (pw s z b) (N + S.K) by omega, Bool.and_eq_true] at hc'
  exact ⟨b, N + S.K, wb, zb, (holds_iff hR (pw_lt hx wb) (zero_pw (zx.mono (by omega)) zb)).2 hc'.1, (holds_iff hL (pw_lt hz wb) (zero_pw (zz.mono (by omega)) zb)).2 hc'.2⟩

/-! ### No infinite descent -/
variable (L s) in
/-- nodes (p,o,c) with a counter: p reads (limit,limit), o reads (previous element, this element), c reads (this element, limit). `L.m` serves as "no previous element". -/
noncomputable def ckWf (δ' : ℕ → ℕ → ℕ) (t : T) : Bool := Nat.blt L.m 256 && (!(Nat.beq (t.find (L.m * 256)) 0) && (allB (L.m) (fun q => allB s fun a => Nat.beq (δ' q a) (L.δ q a)) && (allB s (fun a => Nat.beq (δ' L.m a) L.m) &&
  t.all fun k v =>
    (((L.acc (k / 256 % 256) && Nat.blt (k / 256 % 256) L.m)) || (let f := t.find (k / 65536 * 65536 + k % 256 * 256 + k / 65536); Nat.blt 0 f && Nat.ble f v)) &&
    allB s fun u => allB s fun a =>
      let f := t.find (L.δ (k / 65536) (u * s + u) * 65536 + δ' (k / 256 % 256) a * 256 + L.δ (k % 256) (a * s + u)); Nat.blt 0 f && Nat.ble f (v + 1))))

/-- a sequence of words has a limit along a subsequence -/
theorem exists_limit (f : ℕ → ℕ → ℕ) (hf : ∀ i, Word s (f i)) : ∃ (φ : ℕ → ℕ) (α : ℕ → ℕ), StrictMono φ ∧ Word s α ∧ ∀ n, ∃ i0, ∀ i ≥ i0, ∀ t < n, f (φ i) t = α t := by
  let g : ℕ → ℕ → Fin s := fun i t => ⟨f i t, hf i t⟩
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq g
  refine ⟨φ, fun t => (a t : ℕ), hφ, fun t => (a t).2, fun n => ?_⟩
  have h : ∀ t, ∀ᶠ i in atTop, g (φ i) t = a t := by
    intro t
    have h1 : Tendsto (fun i => g (φ i) t) atTop (𝓝 (a t)) := ((continuous_apply t).tendsto a).comp ha
    rwa [nhds_discrete, tendsto_pure] at h1
  have h2 : ∀ᶠ i in atTop, ∀ t ∈ Finset.range n, g (φ i) t = a t := (Finset.eventually_all _).2 fun t _ => h t
  obtain ⟨i0, h3⟩ := eventually_atTop.1 h2
  exact ⟨i0, fun i hi t ht => congrArg Fin.val (h3 i hi t (Finset.mem_range.2 ht))⟩

theorem no_descent (hL : L.ok (s * s) = true) {δ' : ℕ → ℕ → ℕ} {t : T} (h : ckWf s L δ' t = true) (f : ℕ → ℕ → ℕ) (hf : ∀ i, Word s (f i)) (hz : ∀ i, ∃ N, Zero N (f i))
    (hd : ∀ i j, i < j → ¬ L.Holds (pw s (f i) (f j))) : False := by
  simp only [ckWf, Bool.and_eq_true] at h
  obtain ⟨hm, h0, hδ, hδm, ht⟩ := h
  have hm : L.m < 256 := Nat.le_of_ble_eq_true hm
  have p0 := ok_pos hL
  obtain ⟨φ, α, hφ, wα, hα⟩ := exists_limit f hf
  choose i0 hi0 using hα
  choose ln hln using hz
  -- the elements x_k = f (φ (S k).1) and the places (S k).2 where they begin
  let nx : ℕ × ℕ → ℕ × ℕ := fun q => (max (q.1 + 1) (i0 (max q.2 (ln (φ q.1)))), max q.2 (ln (φ q.1)))
  let S : ℕ → ℕ × ℕ := fun k => nx^[k] (0, 0)
  have hS : ∀ k, S (k + 1) = nx (S k) := fun k => Function.iterate_succ_apply' nx k (0, 0)
  let X : ℕ → ℕ → ℕ := fun k => f (φ (S k).1)
  let B : ℕ → ℕ := fun k => (S k).2
  have wX : ∀ k, Word s (X k) := fun k => hf _
  have mB : ∀ k, B k ≤ B (k + 1) := fun k => by simp only [B, hS k, nx]; exact le_max_left _ _
  have zX : ∀ k, Zero (B (k + 1)) (X k) := fun k => (hln _).mono (by simp only [B, hS k, nx]; exact le_max_right _ _)
  have aX : ∀ k, ∀ t < B k, X k t = α t := by
    intro k t ht'
    rcases k with _ | k
    · exact absurd ht' (Nat.not_lt_zero _)
    · refine hi0 (B (k + 1)) _ ?_ t ht'
      show i0 (S (k + 1)).2 ≤ (S (k + 1)).1
      rw [hS k]; exact le_max_right _ _
  have dX : ∀ k, ¬ L.Holds (pw s (X k) (X (k + 1))) := by
    intro k; refine hd _ _ (hφ ?_)
    rw [hS k]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let P : ℕ → ℕ := run L.δ 0 (pw s α α)
  let C : ℕ → ℕ → ℕ := fun k => run L.δ 0 (pw s (X k) α)
  let O : ℕ → ℕ → ℕ := fun k => match k with | 0 => fun _ => L.m | k + 1 => run L.δ 0 (pw s (X k) (X (k + 1)))
  have hP : ∀ t, P t < L.m := run_lt hL p0 (pw_lt wα wα)
  have hC : ∀ k t, C k t < L.m := fun k => run_lt hL p0 (pw_lt (wX k) wα)
  have hO : ∀ k t, O k t < 256 := by
    rintro (_ | k) t
    · exact hm
    · exact (run_lt hL p0 (pw_lt (wX k) (wX (k + 1))) t).trans hm
  have dec : ∀ p q r : ℕ, q < 256 → r < 256 → (p * 65536 + q * 256 + r) / 65536 = p ∧ (p * 65536 + q * 256 + r) / 256 % 256 = q ∧ (p * 65536 + q * 256 + r) % 256 = r := by
    intro p q r h1 h2; omega
  have seg : ∀ k v, T.find t (P (B k) * 65536 + O k (B k) * 256 + C k (B k)) = v + 1 → ∀ t', B k ≤ t' →
      ∃ v' ≤ v, T.find t (P t' * 65536 + O k t' * 256 + C k t') = v' + 1 := by
    intro k v hv t' ht'
    induction t', ht' using Nat.le_induction with
    | base => exact ⟨v, le_rfl, hv⟩
    | succ t' ht' ih =>
      obtain ⟨v', hv', hf'⟩ := ih
      obtain ⟨e1, e2, e3⟩ := dec (P t') _ _ (hO k t') ((hC k t').trans hm)
      have h3 := T.of_all ht hf'
      simp only [Bool.and_eq_true] at h3
      have h4 := of_allB (of_allB h3.2 (wα t')) (wX k t')
      simp only [e1, e2, e3, Bool.and_eq_true] at h4
      have ho : δ' (O k t') (X k t') = O k (t' + 1) := by
        rcases k with _ | k
        · exact Nat.eq_of_beq_eq_true (of_allB hδm (wX 0 t'))
        · have h5 := Nat.eq_of_beq_eq_true (of_allB (of_allB hδ (run_lt hL p0 (pw_lt (wX k) (wX (k + 1))) t')) (wX (k + 1) t'))
          show δ' (run L.δ 0 (pw s (X k) (X (k + 1))) t') _ = L.δ (run L.δ 0 (pw s (X k) (X (k + 1))) t') (X k t' * s + X (k + 1) t')
          rw [h5, zX k t' ht', Nat.zero_mul, Nat.zero_add]
      rw [ho] at h4
      have h6 := Nat.le_of_ble_eq_true h4.1
      have h7 := Nat.le_of_ble_eq_true h4.2
      obtain ⟨v'', hv''⟩ : ∃ v'', T.find t (P (t' + 1) * 65536 + O k (t' + 1) * 256 + C k (t' + 1)) = v'' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h6).symm⟩
      refine ⟨v'', ?_, hv''⟩
      have h8 : T.find t (P (t' + 1) * 65536 + O k (t' + 1) * 256 + C k (t' + 1)) ≤ v' + 1 := h7
      omega
  obtain ⟨v0, hv0⟩ := pos_of h0
  have main : ∀ k, ∃ v, v + k ≤ v0 ∧ T.find t (P (B k) * 65536 + O k (B k) * 256 + C k (B k)) = v + 1 := by
    intro k
    induction k with
    | zero => exact ⟨v0, le_rfl, by simpa [P, O, C, B, S, run] using hv0⟩
    | succ k ih =>
      obtain ⟨v, hv, hf'⟩ := ih
      obtain ⟨v', hv', hf''⟩ := seg k v hf' (B (k + 1)) (mB k)
      obtain ⟨e1, e2, e3⟩ := dec (P (B (k + 1))) _ _ (hO k (B (k + 1))) ((hC k (B (k + 1))).trans hm)
      have h3 := T.of_all ht hf''
      simp only [e1, e2, e3, Bool.and_eq_true, Bool.or_eq_true] at h3
      have na : ¬ (L.acc (O k (B (k + 1))) = true ∧ Nat.blt (O k (B (k + 1))) L.m = true) := by
        rintro ⟨h4, h5⟩
        rcases k with _ | k
        · exact absurd (Nat.le_of_ble_eq_true h5) (Nat.not_succ_le_self _)
        · exact dX k ((holds_iff hL (pw_lt (wX k) (wX (k + 1))) (zero_pw ((zX k).mono (mB (k + 1))) (zX (k + 1)))).2 h4)
      rcases h3.1 with h4 | h4
      · exact absurd h4 na
      have e4 : C k (B (k + 1)) = O (k + 1) (B (k + 1)) :=
        run_congr (fun t' ht' => by simp only [pw, aX (k + 1) t' ht']) _ le_rfl
      have e5 : P (B (k + 1)) = C (k + 1) (B (k + 1)) :=
        run_congr (fun t' ht' => by simp only [pw, aX (k + 1) t' ht']) _ le_rfl
      have h6 := Nat.le_of_ble_eq_true h4.1
      have h7 := Nat.le_of_ble_eq_true h4.2
      rw [e4] at h6 h7
      nth_rewrite 2 [e5] at h6
      nth_rewrite 2 [e5] at h7
      obtain ⟨v'', hv''⟩ : ∃ v'', T.find t (P (B (k + 1)) * 65536 + O (k + 1) (B (k + 1)) * 256 + C (k + 1) (B (k + 1))) = v'' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h6).symm⟩
      exact ⟨v'', by omega, hv''⟩
  obtain ⟨v, hv, -⟩ := main (v0 + 1)
  omega
end checks

/-! ## Tuples of natural numbers -/
/-- the t-th binary digits of all components, as one letter below 2^n -/
def dig {n : ℕ} (x : Fin n → ℕ) (t : ℕ) : ℕ := Nat.ofBits fun j : Fin n => (x j).testBit t
theorem dig_word {n : ℕ} (x : Fin n → ℕ) : Word (2 ^ n) (dig x) := fun _ => Nat.ofBits_lt_two_pow _
theorem bound {n : ℕ} (x : Fin n → ℕ) : ∃ N, ∀ j, x j < 2 ^ N :=
  ⟨Finset.univ.sup x, fun j => (Finset.le_sup (Finset.mem_univ j)).trans_lt Nat.lt_two_pow_self⟩
theorem dig_zero {n : ℕ} {x : Fin n → ℕ} {N : ℕ} (h : ∀ j, x j < 2 ^ N) : Zero N (dig x) := by
  intro t ht
  have : (fun j : Fin n => (x j).testBit t) = fun j : Fin n => (0 : ℕ).testBit j := by
    funext j; rw [Nat.testBit_lt_two_pow ((h j).trans_le (Nat.pow_le_pow_right two_pos ht))]; simp
  rw [dig, this, Nat.ofBits_testBit, Nat.zero_mod]
theorem dig_onto {n : ℕ} {b : ℕ → ℕ} (hb : Word (2 ^ n) b) {N : ℕ} (hz : Zero N b) : ∃ y : Fin n → ℕ, dig y = b := by
  refine ⟨fun j => Nat.ofBits fun t : Fin N => (b t).testBit j, ?_⟩
  funext t
  have : (fun j : Fin n => (Nat.ofBits fun t : Fin N => (b t).testBit j).testBit t) = fun j : Fin n => (b t).testBit j := by
    funext j
    rcases lt_or_ge t N with h | h
    · rw [Nat.testBit_ofBits_lt _ _ h]
    · rw [Nat.testBit_ofBits_ge _ _ h, hz t h, Nat.zero_testBit]
  rw [dig, this, Nat.ofBits_testBit, Nat.mod_eq_of_lt (hb t)]

/-! ## Linear formulas and their derivatives by digits -/
def dot : List ℤ → (ℕ → ℕ) → ℤ | [], _ => 0 | c :: l, v => c * v 0 + dot l fun i => v (i + 1)
/-- variables 0..n-1 are x, n..2n-1 are y -/
inductive Fm | ff | le (c : List ℤ) (k : ℤ) | eq (c : List ℤ) (k : ℤ) | md (c : List ℤ) (m r : ℤ) | and (a b : Fm) | or (a b : Fm) | not (a : Fm)
def Fm.eval : Fm → (ℕ → ℕ) → Prop
  | .ff, _ => False
  | .le c k, v => dot c v ≤ k
  | .eq c k, v => dot c v = k
  | .md c m r, v => m ∣ dot c v - r
  | .and a b, v => a.eval v ∧ b.eval v
  | .or a b, v => a.eval v ∨ b.eval v
  | .not a, v => ¬ a.eval v
/-- the value at 0, 0, 0, … -/
def Fm.at0 : Fm → Bool
  | .ff => false
  | .le _ k => decide (0 ≤ k)
  | .eq _ k => decide (0 = k)
  | .md _ m r => decide (m ∣ 0 - r)
  | .and a b => a.at0 && b.at0
  | .or a b => a.at0 || b.at0
  | .not a => !a.at0
def Fm.der (b : ℕ → ℕ) : Fm → Fm
  | .ff => .ff
  | .le c k => .le c ((k - dot c b) / 2)
  | .eq c k => if (k - dot c b) % 2 = 0 then .eq c ((k - dot c b) / 2) else .ff
  | .md c m r => .md (c.map fun x => 2 * x % m) m ((r - dot c b) % m)
  | .and p q => .and (p.der b) (q.der b)
  | .or p q => .or (p.der b) (q.der b)
  | .not p => .not (p.der b)
theorem dot_zero (c : List ℤ) : dot c (fun _ => 0) = 0 := by
  induction c with
  | nil => rfl
  | cons a l ih => simp [dot, ih]
theorem dot_split (c : List ℤ) (v b : ℕ → ℕ) : dot c (fun i => 2 * v i + b i) = 2 * dot c v + dot c b := by
  induction c generalizing v b with
  | nil => rfl
  | cons a l ih => simp only [dot]; rw [ih (fun i => v (i + 1)) fun i => b (i + 1)]; push_cast; ring
theorem dot_mod (m : ℤ) (c : List ℤ) (v : ℕ → ℕ) : m ∣ dot (c.map fun x => 2 * x % m) v - 2 * dot c v := by
  induction c generalizing v with
  | nil => simp [dot]
  | cons a l ih =>
    simp only [List.map, dot]
    have h1 := ih fun i => v (i + 1)
    have h2 : m ∣ (2 * a % m - 2 * a) := by rw [← dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod
    refine (dvd_add (h2.mul_right (v 0 : ℤ)) h1).trans (dvd_of_eq ?_)
    ring
theorem Fm.eval_der (φ : Fm) (v b : ℕ → ℕ) : (φ.der b).eval v ↔ φ.eval fun i => 2 * v i + b i := by
  induction φ with
  | ff => rfl
  | le c k => simp only [der, eval, dot_split]; constructor <;> intro h <;> omega
  | eq c k =>
    simp only [der]
    split_ifs with h
    · simp only [eval, dot_split]; omega
    · simp only [eval, dot_split, false_iff]; omega
  | md c m r =>
    simp only [der, eval, dot_split]
    have h1 := dot_mod m c v
    have h2 : m ∣ (r - dot c b) % m - (r - dot c b) := by rw [← dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod
    have h3 := dvd_sub h1 h2
    have key : 2 * dot c v + dot c b - r = (dot (c.map fun x => 2 * x % m) v - (r - dot c b) % m) -
        (dot (c.map fun x => 2 * x % m) v - 2 * dot c v - ((r - dot c b) % m - (r - dot c b))) := by ring
    rw [key]; exact (dvd_sub_left h3).symm
  | and p q hp hq => simp only [der, eval, hp, hq]
  | or p q hp hq => simp only [der, eval, hp, hq]
  | not p hp => simp only [der, eval, hp]
theorem Fm.eval_zero (φ : Fm) : φ.eval (fun _ => 0) ↔ φ.at0 = true := by
  induction φ with
  | ff => simp [eval, at0]
  | le c k => simp [eval, at0, dot_zero]
  | eq c k => simp [eval, at0, dot_zero]
  | md c m r => simp [eval, at0, dot_zero]
  | and p q hp hq => simp [eval, at0, hp, hq]
  | or p q hp hq => simp [eval, at0, hp, hq]
  | not p hp => simp [eval, at0, hp]

/-- x and y as one list of variables -/
def jn {n : ℕ} (x y : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then x ⟨i, h⟩ else if h : i - n < n then y ⟨i - n, h⟩ else 0
def bits (n a b i : ℕ) : ℕ := if i < n then (a.testBit i).toNat else (b.testBit (i - n)).toNat
theorem bits_dig {n : ℕ} (x y : Fin n → ℕ) (t i : ℕ) : bits n (dig x t) (dig y t) i = jn x y i / 2 ^ t % 2 := by
  unfold bits jn dig
  split_ifs with h1 h2
  · rw [Nat.testBit_ofBits_lt _ _ h1, Nat.toNat_testBit]
  · rw [Nat.testBit_ofBits_lt _ _ h2, Nat.toNat_testBit]
  · rw [Nat.testBit_ofBits_ge _ _ (by omega)]; simp
def eqI : ℤ → ℤ → Bool | .ofNat a, .ofNat b => Nat.beq a b | .negSucc a, .negSucc b => Nat.beq a b | _, _ => false
def eqL : List ℤ → List ℤ → Bool | [], [] => true | a :: l, b :: m => eqI a b && eqL l m | _, _ => false
def Fm.beq : Fm → Fm → Bool
  | .ff, .ff => true
  | .le c k, .le c' k' => eqI k k' && eqL c c'
  | .eq c k, .eq c' k' => eqI k k' && eqL c c'
  | .md c m r, .md c' m' r' => eqI r r' && (eqI m m' && eqL c c')
  | .and a b, .and a' b' => a.beq a' && b.beq b'
  | .or a b, .or a' b' => a.beq a' && b.beq b'
  | .not a, .not a' => a.beq a'
  | _, _ => false
theorem eqI_eq {a b : ℤ} (h : eqI a b = true) : a = b := by
  cases a <;> cases b <;> simp only [eqI, Bool.false_eq_true] at h
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
theorem eqL_eq {a b : List ℤ} (h : eqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => simp [eqL] at h
  | cons x l ih => cases b with
    | nil => simp [eqL] at h
    | cons y m => simp only [eqL, Bool.and_eq_true] at h; rw [eqI_eq h.1, ih h.2]
theorem Fm.beq_eq {a b : Fm} (h : a.beq b = true) : a = b := by
  induction a generalizing b with
  | ff => cases b <;> simp [Fm.beq] at h ⊢
  | le c k => cases b <;> simp only [Fm.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [eqI_eq h.1, eqL_eq h.2]
  | eq c k => cases b <;> simp only [Fm.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [eqI_eq h.1, eqL_eq h.2]
  | md c m r => cases b <;> simp only [Fm.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [eqI_eq h.1, eqI_eq h.2.1, eqL_eq h.2.2]
  | and p q hp hq => cases b <;> simp only [Fm.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [hp h.1, hq h.2]
  | or p q hp hq => cases b <;> simp only [Fm.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [hp h.1, hq h.2]
  | not p hp => cases b <;> simp only [Fm.beq, Bool.false_eq_true] at h; rw [hp h]
/-- certificate that an automaton reads a formula: numbered pairs (derivative, state), and a table that says which pair comes next -/
structure Link where
  m : ℕ
  δ : ℕ → ℕ → ℕ
  fm : ℕ → Fm
  st : ℕ → ℕ
noncomputable def ndLink (n : ℕ) (A : Aut) (K : Link) (i : ℕ) : Bool := ((K.fm i).at0 == A.acc (K.st i)) &&
  allB (2 ^ n) fun a => allB (2 ^ n) fun b => Nat.blt (K.δ i (a * 2 ^ n + b)) K.m && (Nat.beq (K.st (K.δ i (a * 2 ^ n + b))) (A.δ (K.st i) (a * 2 ^ n + b)) &&
    ((K.fm i).der (bits n a b)).beq (K.fm (K.δ i (a * 2 ^ n + b))))
noncomputable def ckLink (n : ℕ) (A : Aut) (φ : Fm) (K : Link) : Bool := Nat.blt 0 K.m && (φ.beq (K.fm 0) && (Nat.beq (K.st 0) 0 && allB K.m (ndLink n A K)))
theorem link_of {n : ℕ} {A : Aut} (hA : A.ok (2 ^ n * 2 ^ n) = true) {φ : Fm} {K : Link} (h : ckLink n A φ K = true) (x y : Fin n → ℕ) :
    φ.eval (jn x y) ↔ A.Holds (pw (2 ^ n) (dig x) (dig y)) := by
  simp only [ckLink, Bool.and_eq_true] at h
  obtain ⟨p0, p1, p2, p3⟩ := h
  have inv : ∀ t, ∃ i < K.m, K.st i = run A.δ 0 (pw (2 ^ n) (dig x) (dig y)) t ∧ ((K.fm i).eval (fun i => jn x y i / 2 ^ t) ↔ φ.eval (jn x y)) := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.le_of_ble_eq_true p0, Nat.eq_of_beq_eq_true p2, by rw [← Fm.beq_eq p1]; simp⟩
    | succ t ih =>
      obtain ⟨i, hi, h1, h2⟩ := ih
      have h3 := of_allB p3 hi
      simp only [ndLink, Bool.and_eq_true] at h3
      have h4 := of_allB (of_allB h3.2 (dig_word x t)) (dig_word y t)
      simp only [Bool.and_eq_true] at h4
      refine ⟨_, Nat.le_of_ble_eq_true h4.1, ?_, ?_⟩
      · rw [Nat.eq_of_beq_eq_true h4.2.1, h1]; rfl
      rw [← Fm.beq_eq h4.2.2, Fm.eval_der, ← h2]
      have : (fun i => 2 * (jn x y i / 2 ^ (t + 1)) + bits n (dig x t) (dig y t) i) = fun i => jn x y i / 2 ^ t := by
        funext i; rw [bits_dig, pow_succ, ← Nat.div_div_eq_div_mul]; omega
      rw [this]
  obtain ⟨N, hN⟩ := bound x
  obtain ⟨M, hM⟩ := bound y
  have h1 : ∀ i, jn x y i < 2 ^ (N + M) := by
    intro i
    unfold jn
    split_ifs with h1 h2
    · exact (hN _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    · exact (hM _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    · positivity
  obtain ⟨i, hi, h2, h3⟩ := inv (N + M)
  rw [show (fun i => jn x y i / 2 ^ (N + M)) = fun _ => 0 from funext fun i => Nat.div_eq_of_lt (h1 i), Fm.eval_zero] at h3
  rw [← h3, holds_iff hA (pw_lt (dig_word x) (dig_word y)) (zero_pw ((dig_zero hN).mono (Nat.le_add_right N M)) ((dig_zero hM).mono (Nat.le_add_left M N)))]
  have h4 := of_allB p3 hi
  simp only [ndLink, Bool.and_eq_true] at h4
  rw [beq_iff_eq.1 h4.1, h2]

/-! ## All together -/
/-- the steps x → y given by the formula -/
def Step {n : ℕ} (φ : Fm) (y x : Fin n → ℕ) : Prop := φ.eval (jn x y)
/-- the proposed order, read by L -/
def RankLe {n : ℕ} (L : Aut) (x y : Fin n → ℕ) : Prop := L.Holds (pw (2 ^ n) (dig x) (dig y))

theorem cert {n : ℕ} {φ : Fm} {L R : Aut} {lk : Link} {t1 t2 t3 t4 : T} {S : Sub} {δ' : ℕ → ℕ → ℕ}
    (hL : L.ok (2 ^ n * 2 ^ n) = true) (hR : R.ok (2 ^ n * 2 ^ n) = true) (h0 : ckLink n R φ lk = true)
    (h1 : ckTotal (2 ^ n) L t1 = true) (h2 : ckTrans (2 ^ n) L t2 = true) (h3 : ckDown (2 ^ n) L R t3 = true)
    (h4 : ckAll (2 ^ n) L R S = true) (h5 : ckWf (2 ^ n) L δ' t4 = true) :
    ∃ _ : IsWellFounded (Fin n → ℕ) (Step φ), ∀ x y : Fin n → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step φ) x ≤ IsWellFounded.rank (Step φ) y := by
  have big : ∀ x y z : Fin n → ℕ, ∃ N, Zero N (dig x) ∧ Zero N (dig y) ∧ Zero N (dig z) := by
    intro x y z
    obtain ⟨a, ha⟩ := bound x; obtain ⟨b, hb⟩ := bound y; obtain ⟨c, hc⟩ := bound z
    exact ⟨a + b + c, (dig_zero ha).mono (by omega), (dig_zero hb).mono (by omega), (dig_zero hc).mono (by omega)⟩
  have tot : ∀ x y : Fin n → ℕ, RankLe L x y ∨ RankLe L y x := fun x y => by
    obtain ⟨N, a, b, -⟩ := big x y x; exact total_of hL h1 (dig_word x) (dig_word y) a b
  have tr : ∀ x y z : Fin n → ℕ, RankLe L x y → RankLe L y z → RankLe L x z := fun x y z => by
    obtain ⟨N, a, b, c⟩ := big x y z; exact trans_of hL h2 (dig_word x) (dig_word y) (dig_word z) a b c
  refine RoadFootOrderEnds.order_of_checks tr (fun y x hy => ?_) (fun z x hz => ?_) ?_
  · obtain ⟨N, a, b, -⟩ := big x y x
    exact down_of hL hR h3 (dig_word x) (dig_word y) a b ((link_of hR h0 x y).1 hy)
  · obtain ⟨N, a, b, -⟩ := big x z x
    obtain ⟨b', M, wb, zb, r1, r2⟩ := all_of hL hR h4 (dig_word x) (dig_word z) a b hz
    obtain ⟨y, rfl⟩ := dig_onto wb zb
    exact ⟨y, (link_of hR h0 x y).2 r1, r2⟩
  · refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
    have hs : ∀ a b c : Fin n → ℕ, ¬ RankLe L a b → ¬ RankLe L b c → ¬ RankLe L a c := by
      intro a b c hab hbc hac
      exact hab (tr _ _ _ hac ((tot b c).resolve_left hbc))
    have hd : ∀ i j, i < j → ¬ RankLe L (f i) (f j) := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact hf i
      | succ j _ ih => exact hs _ _ _ ih (hf j)
    exact no_descent hL h5 (fun i => dig (f i)) (fun i => dig_word _) (fun i => (bound (f i)).imp fun _ h => dig_zero h) hd

/-- **A formula for the rank** from the order: r has the same order and its values form an initial segment. -/
theorem rank_eq_of {α : Type} {Rel : α → α → Prop} [IsWellFounded α Rel] {le : α → α → Prop}
    (H : ∀ x y, le x y ↔ IsWellFounded.rank Rel x ≤ IsWellFounded.rank Rel y) (r : α → Ordinal.{0}) (hr : ∀ x y, le x y ↔ r x ≤ r y)
    (init : ∀ x, ∀ a < r x, ∃ y, r y = a) (x : α) : IsWellFounded.rank Rel x = r x := by
  have lt : ∀ x y, IsWellFounded.rank Rel x < IsWellFounded.rank Rel y ↔ r x < r y := fun x y => by rw [← not_le, ← not_le, ← H, ← hr]
  induction x using IsWellFounded.induction Rel with
  | _ x ih =>
    apply le_antisymm
    · rw [RoadFootOrder.rank_le_iff]
      intro y hy; rw [ih y hy]; exact (lt y x).1 (IsWellFounded.rank_lt_of_rel hy)
    · refine le_of_forall_lt fun a ha => ?_
      obtain ⟨z, rfl⟩ := init x a ha
      have h1 : ¬ IsWellFounded.rank Rel x ≤ IsWellFounded.rank Rel z := not_le.2 ((lt z x).2 ha)
      rw [RoadFootOrder.rank_le_iff] at h1
      push Not at h1
      obtain ⟨y, hy, hzy⟩ := h1
      have h2 : r z ≤ r y := (hr _ _).1 ((H _ _).2 hzy)
      rw [← ih y hy] at h2
      exact h2.trans_lt (IsWellFounded.rank_lt_of_rel hy)

#print axioms cert
#print axioms rank_eq_of
end LogicUnity.CrossRepo.RoadFootCert

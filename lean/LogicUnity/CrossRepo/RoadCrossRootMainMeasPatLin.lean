import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Small vectors with given comparisons of sums

`small_vec`: below every vector v of natural numbers there is a vector v' with entries at most `vb n` in which all comparisons
of v_a + v_b with v_c, and of the entries with 0 and 1, come out the same. The bound depends only on the length n.

Proof: the comparisons are linear equations with slack variables. A solution of such a system is a sum of solutions with
bounded entries (`gens`), by induction on the number of equations: a list of integers of absolute value at most D with
sum 0 falls into parts of length at most 2D + 1 with sum 0 (`split`).
-/

namespace LogicUnity.CrossRepo.MainMeasPat

set_option autoImplicit false

universe u

variable {α : Type u}

/-- A multiset with sum −s can be put in an order in which all partial sums stay small. -/
theorem arrange (f : α → ℤ) (D : ℤ) (n : ℕ) : ∀ G : Multiset α, G.card = n → (∀ a ∈ G, |f a| ≤ D) → ∀ s : ℤ, |s| ≤ D →
    s + (G.map f).sum = 0 → ∃ l : List α, (l : Multiset α) = G ∧ ∀ i, |s + ((l.take i).map f).sum| ≤ D := by
  induction n with
  | zero =>
    intro G hG _ s hs _
    exact ⟨[], (Multiset.card_eq_zero.mp hG).symm, fun i => by simpa using hs⟩
  | succ n ih =>
    intro G hG hf s hs e
    have ex : ∃ a ∈ G, |s + f a| ≤ D := by
      by_contra no
      push Not at no
      rcases lt_or_ge 0 s with p | p
      · have : 0 ≤ (G.map f).sum := Multiset.sum_nonneg fun x hx => by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          have h1 := abs_le.mp (hf a ha)
          have h2 := abs_le.mp hs
          by_contra c
          exact absurd (no a ha) (not_lt.mpr (abs_le.mpr ⟨by omega, by omega⟩))
        omega
      · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < G.card)
        have all : ∀ b ∈ G, f b ≤ -1 := fun b hb => by
          have h1 := abs_le.mp (hf b hb)
          have h2 := abs_le.mp hs
          by_contra c
          exact absurd (no b hb) (not_lt.mpr (abs_le.mpr ⟨by omega, by omega⟩))
        obtain ⟨G', rfl⟩ := Multiset.exists_cons_of_mem ha
        have : (G'.map f).sum ≤ 0 := by
          have : 0 ≤ (G'.map fun x => - f x).sum := Multiset.sum_nonneg fun x hx => by
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
            have := all b (Multiset.mem_cons_of_mem hb)
            omega
          have neg : ∀ H : Multiset α, (H.map fun x => - f x).sum = - (H.map f).sum := fun H => by
            induction H using Multiset.induction_on with
            | empty => simp
            | cons b H ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; ring
          rw [neg] at this
          omega
        rw [Multiset.map_cons, Multiset.sum_cons] at e
        have := all a (Multiset.mem_cons_self _ _)
        omega
    obtain ⟨a, ha, hs'⟩ := ex
    obtain ⟨G', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, Multiset.sum_cons] at e
    obtain ⟨l, hl, H⟩ := ih G' (by simpa using hG) (fun b hb => hf b (Multiset.mem_cons_of_mem hb)) _ hs' (by omega)
    refine ⟨a :: l, by rw [← hl]; rfl, fun i => ?_⟩
    cases i with
    | zero => simpa using hs
    | succ i =>
      have := H i
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, ← add_assoc]
      exact this

/-- A multiset with sum 0 falls into short parts with sum 0. -/
theorem split (f : α → ℤ) (D : ℕ) (n : ℕ) : ∀ G : Multiset α, G.card ≤ n → (∀ a ∈ G, |f a| ≤ D) → (G.map f).sum = 0 →
    ∃ P : Multiset (Multiset α), P.sum = G ∧ ∀ p ∈ P, p.card ≤ 2 * D + 1 ∧ (p.map f).sum = 0 := by
  induction n with
  | zero =>
    intro G hG _ e
    exact ⟨{G}, by simp, fun p hp => by rw [Multiset.mem_singleton.mp hp]; exact ⟨by omega, e⟩⟩
  | succ n ih =>
    intro G hG hf e
    by_cases c : G.card ≤ 2 * D + 1
    · exact ⟨{G}, by simp, fun p hp => by rw [Multiset.mem_singleton.mp hp]; exact ⟨c, e⟩⟩
    obtain ⟨l, rfl, H⟩ := arrange f D _ G rfl hf 0 (by simp) (by rw [e, add_zero])
    have len : (l : Multiset α).card = l.length := Multiset.coe_card l
    rw [len] at c hG
    let S : ℕ → ℤ := fun i => ((l.take i).map f).sum
    obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range l.length)
      (t := Finset.Icc (-(D : ℤ)) D) (f := S) (by rw [Int.card_Icc, Finset.card_range]; omega)
      (fun i _ => by have := H i; rw [zero_add] at this; exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp this)))
    rw [Finset.mem_range] at hi hj
    wlog l' : i < j generalizing i j
    · exact this j hj i hi ne.symm eq.symm (by omega)
    let A := (l.take j).drop i
    let R := l.take i ++ l.drop j
    have h1 : l.take j = l.take i ++ A := by
      conv_lhs => rw [← List.take_append_drop i (l.take j), List.take_take, min_eq_left l'.le]
    have sA : (A.map f).sum = 0 := by
      have : S j = S i + (A.map f).sum := by simp only [S, h1, List.map_append, List.sum_append]
      omega
    have h2 : (l : Multiset α) = (A : Multiset α) + (R : Multiset α) := by
      conv_lhs => rw [← List.take_append_drop j l, h1]
      rw [Multiset.coe_add, Multiset.coe_eq_coe, List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    have cA : A.length = j - i := by simp [A]; omega
    have cR : R.length + (j - i) = l.length := by simp [R]; omega
    have sR : ((R : Multiset α).map f).sum = 0 := by
      have := e
      rw [h2, Multiset.map_add, Multiset.sum_add] at this
      have sA : ((A : Multiset α).map f).sum = 0 := by simpa using sA
      omega
    obtain ⟨P, hP, p1⟩ := ih A (by simp only [Multiset.coe_card]; omega) (fun a ha => hf a (h2 ▸ Multiset.mem_add.mpr (.inl ha)))
      (by simpa using sA)
    obtain ⟨Q, hQ, q1⟩ := ih R (by simp only [Multiset.coe_card]; omega) (fun a ha => hf a (h2 ▸ Multiset.mem_add.mpr (.inr ha))) sR
    refine ⟨P + Q, by rw [Multiset.sum_add, hP, hQ, ← h2], fun p hp => ?_⟩
    rcases Multiset.mem_add.mp hp with hp | hp
    exacts [p1 p hp, q1 p hp]

/-- The bound for m equations with coefficients of total size c. -/
def bd (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (2 * (c * bd c m) + 1) * bd c m

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **Solutions of linear equations in natural numbers are sums of small solutions.** -/
theorem gens (c : ℕ) : ∀ L : List ((K → ℕ) →+ ℤ), (∀ l ∈ L, ∀ (B : ℕ) (x : K → ℕ), (∀ k, x k ≤ B) → |l x| ≤ (c * B : ℕ)) →
    ∀ x : K → ℕ, (∀ l ∈ L, l x = 0) → ∃ G : Multiset (K → ℕ), G.sum = x ∧
      ∀ g ∈ G, (∀ l ∈ L, l g = 0) ∧ ∀ k, g k ≤ bd c L.length
  | [], _, x, _ => by
    refine ⟨(Finset.univ : Finset K).val.bind fun k => Multiset.replicate (x k) (Pi.single k 1), ?_, fun g hg => ?_⟩
    · rw [Multiset.sum_bind]
      simp only [Multiset.sum_replicate]
      change ∑ k : K, x k • (Pi.single k 1 : K → ℕ) = x
      funext j
      simp [Pi.single_apply]
    · obtain ⟨k, -, hk⟩ := Multiset.mem_bind.mp hg
      rw [Multiset.eq_of_mem_replicate hk]
      refine ⟨by simp, fun j => ?_⟩
      by_cases e : j = k
      · subst e; simp [bd]
      · simp [e]
  | l :: L, hc, x, hx => by
    obtain ⟨G, hG, H⟩ := gens c L (fun l' h' => hc l' (List.mem_cons_of_mem _ h')) x fun l' h' => hx l' (List.mem_cons_of_mem _ h')
    set B := bd c L.length
    obtain ⟨P, hP, H'⟩ := split l (c * B) _ G le_rfl (fun g hg => hc l List.mem_cons_self B g (H g hg).2) (by
      rw [← hx l List.mem_cons_self, ← hG, map_multiset_sum])
    refine ⟨P.map Multiset.sum, ?_, fun g hg => ?_⟩
    · rw [← hG, ← hP]
      exact (map_multiset_sum (Multiset.sumAddMonoidHom : Multiset (K → ℕ) →+ (K → ℕ)) P).symm
    · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hg
      have sub : ∀ g ∈ p, g ∈ G := fun g hg => by
        rw [← hP]
        exact Multiset.mem_of_le (Multiset.single_le_sum (fun _ _ => Multiset.zero_le _) p hp) hg
      refine ⟨fun l' h' => ?_, fun k => ?_⟩
      · rw [map_multiset_sum]
        rcases List.mem_cons.mp h' with rfl | h'
        · exact (H' p hp).2
        · refine Multiset.sum_eq_zero fun y hy => ?_
          obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hy
          exact (H g (sub g hg)).1 l' h'
      · have e : p.sum k = (p.map fun g => g k).sum := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : K => ℕ) k) p
        rw [e]
        refine (Multiset.sum_le_card_nsmul _ B fun y hy => ?_).trans ?_
        · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hy
          exact (H g (sub g hg)).2 k
        · rw [Multiset.card_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (H' p hp).1

/-! ### Comparisons of sums -/

/-- The entries of v, with 0 and 1 added. -/
def ext0 {n : ℕ} (v : Fin n → ℕ) : Option (Option (Fin n)) → ℕ
  | none => 0
  | some none => 1
  | some (some a) => v a

/-- All comparisons of a sum of two entries with an entry come out the same. -/
def Alike {A : Type} (w w' : A → ℕ) : Prop :=
  ∀ a b c, (w a + w b < w c ↔ w' a + w' b < w' c) ∧ (w a + w b = w c ↔ w' a + w' b = w' c)

/-- The bound for vectors of length n. -/
def vb (n : ℕ) : ℕ := bd 5 ((n+2) * ((n+2) * (n+2)))

theorem small_of {A : Type} [Fintype A] [DecidableEq A] (w : A → ℕ) (o : A) (ho : w o = 1) :
    ∃ w' : A → ℕ, (∀ a, w' a ≤ w a) ∧ w' o = 1 ∧ Alike w w' ∧ ∀ a, w' a ≤ bd 5 (Fintype.card (A × A × A)) := by
  classical
  let K := A ⊕ (A × A × A)
  let e : K → (K → ℕ) →+ ℤ := fun k => (Nat.castAddMonoidHom ℤ).comp (Pi.evalAddMonoidHom (fun _ : K => ℕ) k)
  have he (k : K) (x : K → ℕ) : e k x = (x k : ℤ) := rfl
  let l : A × A × A → (K → ℕ) →+ ℤ := fun t =>
    if w t.1 + w t.2.1 < w t.2.2 then e (.inl t.1) + e (.inl t.2.1) + e (.inl o) + e (.inr t) - e (.inl t.2.2)
    else if w t.1 + w t.2.1 = w t.2.2 then e (.inl t.1) + e (.inl t.2.1) - e (.inl t.2.2)
    else e (.inl t.2.2) + e (.inl o) + e (.inr t) - e (.inl t.1) - e (.inl t.2.1)
  let x : K → ℕ := Sum.elim w fun t => if w t.1 + w t.2.1 < w t.2.2 then w t.2.2 - (w t.1 + w t.2.1) - 1
    else w t.1 + w t.2.1 - w t.2.2 - 1
  let L := (Finset.univ : Finset (A × A × A)).toList.map l
  have len : L.length = Fintype.card (A × A × A) := by simp [L, Finset.card_univ]
  have mem (t) : l t ∈ L := List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ t))
  obtain ⟨G, hG, H⟩ := gens 5 L (fun l' h' B y hy => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp h'
    have h1 := hy (.inl t.1); have h2 := hy (.inl t.2.1); have h3 := hy (.inl t.2.2); have h4 := hy (.inl o)
    have h5 := hy (.inr t)
    refine abs_le.mpr ?_
    simp only [l]
    split_ifs <;> simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, he] <;> push_cast <;> constructor <;> omega) x
    (fun l' h' => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp h'
      simp only [l]
      split_ifs with c1 c2 <;> simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, he, x, Sum.elim_inl, Sum.elim_inr, ho, c1,
        if_true, if_false] <;> omega)
  -- the generator with value 1 at o
  have so : (G.map fun g => g (.inl o)).sum = 1 := by
    have : (G.sum : K → ℕ) (.inl o) = (G.map fun g => g (.inl o)).sum :=
      map_multiset_sum (Pi.evalAddMonoidHom (fun _ : K => ℕ) (.inl o)) G
    rw [← this, hG]; exact ho
  obtain ⟨g, hg, go⟩ : ∃ g ∈ G, g (.inl o) ≠ 0 := by
    by_contra no
    push Not at no
    rw [Multiset.sum_eq_zero fun y hy => by obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hy; exact no g hg] at so
    exact zero_ne_one so
  have le : ∀ k, g k ≤ x k := fun k => by
    have e : (G.sum : K → ℕ) k = (G.map fun g => g k).sum := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : K => ℕ) k) G
    rw [← hG, e]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hg)
  have g1 : g (.inl o) = 1 := le_antisymm ((le (.inl o)).trans_eq ho) (Nat.one_le_iff_ne_zero.mpr go)
  refine ⟨fun a => g (.inl a), fun a => le (.inl a), g1, fun a b c => ?_, fun a => len ▸ (H g hg).2 (.inl a)⟩
  have E := (H g hg).1 _ (mem (a, b, c))
  change (w a + w b < w c ↔ g (.inl a) + g (.inl b) < g (.inl c)) ∧ (w a + w b = w c ↔ g (.inl a) + g (.inl b) = g (.inl c))
  simp only [l] at E
  split_ifs at E with c1 c2 <;> simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, he, g1] at E
  · constructor <;> constructor <;> intro _ <;> omega
  · constructor <;> constructor <;> intro _ <;> omega
  · constructor <;> constructor <;> intro _ <;> omega

/-- **Small vectors.** -/
theorem small_vec {n : ℕ} (v : Fin n → ℕ) : ∃ v' : Fin n → ℕ, (∀ a, v' a ≤ v a) ∧ Alike (ext0 v) (ext0 v') ∧ ∀ a, v' a ≤ vb n := by
  obtain ⟨w, h1, h2, h3, h4⟩ := small_of (ext0 v) (some none) rfl
  have e : w = ext0 fun a => w (some (some a)) := by
    funext x
    match x with
    | none => exact Nat.le_zero.mp (h1 none)
    | some none => exact h2
    | some (some a) => rfl
  refine ⟨fun a => w (some (some a)), fun a => h1 _, by rw [← e]; exact h3, fun a => (h4 _).trans_eq ?_⟩
  simp [vb, Fintype.card_prod]

end LogicUnity.CrossRepo.MainMeasPat

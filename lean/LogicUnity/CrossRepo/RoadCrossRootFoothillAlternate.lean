import LogicUnity.CrossRepo.RoadCrossRootFoothillBare
import LogicUnity.CrossRepo.RoadCrossRootFoothillMeasure

/-!
# Alternating chains and all chains

J. Van Name (*Generalizations of Laver tables*, arXiv 1812.02761) calls a left distributive
system *permutative* if the left identities form a left ideal and each sequence
`y, x, x * y, (x * y) * x, …`, every term the product of the two before it, reaches a left
identity. Problem 10.6 there asks whether then every chain in a finitely generated subsystem
reaches a left identity; he conjectures that this can fail.

* `Bare.alternate`: the laws on critical points and `Kills` give the condition on alternating
  sequences.
* `permutative_of_not_total`: if Laver's function is not total, then the inverse limit of the
  dyadic Laver tables is permutative, and the left powers of its generator never reach a left
  identity. So a proof that permutative systems have no such chain proves that Laver's function
  is total.
-/

namespace LogicUnity.FoothillAlternate

open FoothillChain FoothillBare FoothillModel FoothillMeasure

section Abstract

variable {A K : Type*} [LinearOrder K] [OrderTop K] (L : Bare A K)

private theorem start (t : ℕ → A) (ht : ∀ n, t (n + 2) = L.op (t (n + 1)) (t n)) :
    ∃ m, L.crit (t (m + 1)) ≤ L.crit (t m) := by
  rcases le_or_gt (L.crit (t 1)) (L.crit (t 0)) with h | h
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    rw [ht 0, L.crit_op, L.act_lt _ _ h]
    exact h.le

/-- Every alternating sequence reaches a trivial element. -/
theorem alternate (hk : L.Kills) (t : ℕ → A) (ht : ∀ n, t (n + 2) = L.op (t (n + 1)) (t n)) :
    ∃ n, L.crit (t n) = ⊤ := by
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ := start L t ht
  set v := t (m + 1) with hv
  have hP : ∀ z n, L.op (t (n + 1)) (L.op (t n) z) = L.op (t 1) (L.op (t 0) z) := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ht n, ← L.ld]
  have hstep : ∀ k, L.crit (t (m + 2 * k + 1)) = L.crit v ∧
      L.crit v ≤ L.crit (t (m + 2 * k)) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hm⟩
    | succ k ih =>
      have e1 : t (m + 2 * (k + 1)) = L.op (t (m + 2 * k + 1)) (t (m + 2 * k)) := ht (m + 2 * k)
      have e2 : t (m + 2 * (k + 1) + 1) =
          L.op (t (m + 2 * (k + 1))) (t (m + 2 * k + 1)) := ht (m + 2 * k + 1)
      have hlt : L.crit (t (m + 2 * k)) < L.crit (t (m + 2 * (k + 1))) := by
        rw [e1, L.crit_op]
        exact L.lt_act _ _ (ih.1.le.trans ih.2) (lt_of_le_of_ne le_top (hc _))
      refine ⟨?_, ih.2.trans hlt.le⟩
      rw [e2, L.crit_op, ih.1]
      exact L.act_lt _ _ (ih.2.trans_lt hlt)
  have hlt : ∀ k, L.crit (t (m + 2 * k)) < L.crit (t (m + 2 * (k + 1))) := by
    intro k
    have e1 : t (m + 2 * (k + 1)) = L.op (t (m + 2 * k + 1)) (t (m + 2 * k)) := ht (m + 2 * k)
    rw [e1, L.crit_op]
    exact L.lt_act _ _ ((hstep k).1.le.trans (hstep k).2) (lt_of_le_of_ne le_top (hc _))
  have hgrow : ∀ k, L.act v (L.crit (t (m + 2 * k))) ≤ L.crit (t (m + 2 * (k + 2))) := by
    intro k
    have e1 : t (m + 2 * (k + 2)) = L.op (t (m + 2 * (k + 1) + 1)) (t (m + 2 * (k + 1))) :=
      ht (m + 2 * (k + 1))
    have h1 : L.crit (L.op (t (m + 2 * (k + 1))) (t (m + 2 * k))) = L.crit (t (m + 2 * k)) := by
      rw [L.crit_op, L.act_lt _ _ (hlt k)]
    calc L.act v (L.crit (t (m + 2 * k)))
        ≤ L.act v (L.crit (L.op (t m) (t (m + 2 * k)))) := by
          refine L.act_mono_crit hk v ?_
          rw [L.crit_op]; exact L.le_act _ _
      _ = L.crit (L.op (t (m + 2 * (k + 1) + 1))
            (L.op (t (m + 2 * (k + 1))) (t (m + 2 * k)))) := by
          rw [hP, ← hP _ m, L.crit_op v]
      _ = L.act (t (m + 2 * (k + 1) + 1)) (L.crit (t (m + 2 * k))) := by rw [L.crit_op, h1]
      _ ≤ L.act (t (m + 2 * (k + 1) + 1)) (L.crit (t (m + 2 * (k + 1)))) :=
          L.act_mono_crit hk _ (hlt k).le
      _ = _ := by rw [e1, L.crit_op]
  have hall : ∀ j, L.crit (L.it v j (t m)) ≤ L.crit (t (m + 2 * (2 * j))) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [L.it_succ, L.crit_op]
      exact (L.act_mono_crit hk v ih).trans (hgrow (2 * j))
  obtain ⟨n, hn⟩ := hk v (t m) hm
  exact hc _ (top_le_iff.1 (hn ▸ hall n))

end Abstract

/-- Left identities. -/
def LeftId {X : Type*} (op : X → X → X) (e : X) : Prop := ∀ x, op e x = x

/-- Permutative left distributive systems (Van Name, Definition 2.7). -/
def Permutative {X : Type*} (op : X → X → X) : Prop :=
  (∀ a b c, op a (op b c) = op (op a b) (op a c)) ∧
  (∀ x e, LeftId op e → LeftId op (op x e)) ∧
  ∀ t : ℕ → X, (∀ n, t (n + 2) = op (t (n + 1)) (t n)) → ∃ n, LeftId op (t n)

theorem leftId_iff (e : Seq) : LeftId op e ↔ crit e = ⊤ := by
  constructor
  · intro h
    by_contra hc
    have h1 := lt_act e (crit e) le_rfl (lt_of_le_of_ne le_top hc)
    rw [← crit_op, h e] at h1
    exact lt_irrefl _ h1
  · intro h x
    exact Subtype.ext (funext fun m => laws.coherent ⊤ e x h.ge m (pt_lt_top m))

/-- The model without its agreement relation. -/
noncomputable def bare : Bare Seq K where
  op := op
  act a γ := if γ < crit a then γ else act a γ
  crit := crit
  ld := laws.ld
  act_lt _ _ h := if_pos h
  lt_act a γ h ht := by rw [if_neg (not_lt.mpr h)]; exact lt_act a γ h ht
  act_top a := by rw [if_neg (not_lt.mpr le_top), act_top]
  crit_op a b := by
    rw [crit_op]
    split_ifs with h
    · exact laws.act_lt a b h
    · rfl

theorem kills (hT : ¬ Total) : bare.Kills := by
  intro r x h
  change crit r ≤ crit x at h
  by_contra hc
  push Not at hc
  have hlt : ∀ n, crit (bare.it r n x) < crit (bare.it r (n + 1) x) := by
    intro n
    rw [bare.it_succ]
    change _ < crit (op r _)
    rw [crit_op]
    exact lt_act _ _ (h.trans (bare.le_crit_it r x n)) (lt_of_le_of_ne le_top (hc n))
  have hom : ∀ n, crit (bare.it r n x) < om := by
    intro n
    rcases crit_cases (bare.it r n x) with ⟨k, hk⟩ | hk
    · rw [hk]; exact pt_lt_om k
    · exact absurd hk (hc n)
  have hbig : ∀ n, pt n ≤ crit (bare.it r n x) := by
    intro n
    induction n with
    | zero =>
      rcases crit_cases (bare.it r 0 x) with ⟨k, hk⟩ | hk
      · rw [hk]; exact not_lt.mp fun hh => by rw [pt_lt] at hh; omega
      · rw [hk]; exact le_top
    | succ n ih =>
      have h1 := ih.trans_lt (hlt n)
      rcases crit_cases (bare.it r (n + 1) x) with ⟨k, hk⟩ | hk
      · rw [hk, pt_lt] at h1
        rw [hk]; exact not_lt.mp fun hh => by rw [pt_lt] at hh; omega
      · rw [hk]; exact le_top
  refine hT (total_of_closed r (h.trans_lt (hom 0)) fun n => ?_)
  refine (act_mono r (hbig n)).trans_lt ?_
  rw [← crit_op]
  have := hom (n + 1)
  rw [bare.it_succ] at this
  exact this

/-- If Laver's function is not total, there is a permutative system with an element `g` whose left
powers `g, g * g, (g * g) * g, …` never reach a left identity. -/
theorem permutative_of_not_total (hT : ¬ Total) :
    Permutative op ∧ ∃ a : ℕ → Seq, (∀ n, a (n + 1) = op (a n) (a 0)) ∧ ∀ n, ¬ LeftId op (a n) := by
  refine ⟨⟨laws.ld, fun x e he => ?_, fun t ht => ?_⟩, fun n => nat (n + 1),
    fun n => nat_step _ (Nat.succ_pos n), fun n h => ?_⟩
  · rw [leftId_iff] at he ⊢
    rw [crit_op, he, act_top]
  · obtain ⟨n, hn⟩ := alternate bare (kills hT) t ht
    exact ⟨n, (leftId_iff _).2 hn⟩
  · have := (crit_eq_top _).1 ((leftId_iff _).1 h) (n + 1)
    change Proofs.III25.PositiveResidue (2 ^ (n + 1)) (n + 1) = 2 ^ (n + 1) at this
    rw [Proofs.III25.positiveResidue_identity (Nat.succ_pos n) Nat.lt_two_pow_self.le] at this
    exact Nat.lt_two_pow_self.ne this

/-- If in every permutative system the left powers of each element reach a left identity, then
Laver's function is total. -/
theorem total_of_permutative
    (H : ∀ (X : Type) (op : X → X → X), Permutative op →
      ∀ a : ℕ → X, (∀ n, a (n + 1) = op (a n) (a 0)) → ∃ n, LeftId op (a n)) : Total := by
  by_contra hT
  obtain ⟨hP, a, ha, hn⟩ := permutative_of_not_total hT
  obtain ⟨n, h⟩ := H _ _ hP a ha
  exact hn n h

end LogicUnity.FoothillAlternate

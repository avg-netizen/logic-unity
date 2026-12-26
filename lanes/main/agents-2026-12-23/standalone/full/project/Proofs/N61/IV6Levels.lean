-- Origin: logic-lineages, module Proofs.N61.IV6Levels; 100 of 126 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.FixedPoint
import Proofs.N27.Presents
import Proofs.N61.Reflection

/-! # IV6Levels

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`one_block_up`, `rowOne_between`, `iv6_intersection_unbounded`, `iv6_intersection_min`,
`epsilonIntersectionMin`, `iv6_exact_remaining`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

theorem one_block_up {R : Rows} {A : ℕ → Prop} {additive : Bool} {a b : Ord} (hab : a ≤ b)
    (p : Matrix) (ks : List ℕ) (hks : ks.length ≤ 1) (v : ℕ → Ord) :
    sigma R A additive a p ks v → sigma R A additive b p ks v := by
  rcases ks with (_ | ⟨k,(_ | ⟨l,ls⟩)⟩)
  · exact id
  · rintro ⟨w,hw,h⟩
    exact ⟨w,fun i => (hw i).trans_le hab,h⟩
  · simp at hks

/-- Exact right convexity of the source row one (no analogous claim for higher rows). -/
theorem rowOne_between {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) (hA : A 1) {a b c : Ord}
    (hab : a ≤ b) (hbc : b ≤ c) (h : R 1 a c) : R 1 a b := by
  have ht := ((hR.2 1 Nat.one_pos hA a c).mp h).2
  refine (hR.2 1 Nat.one_pos hA a b).mpr ⟨hab,fun ks hks n p hp v hv => ?_⟩
  exact ⟨one_block_up hab p ks hks v,fun h => (ht ks hks n p hp v hv).mpr
    (one_block_up hbc p ks hks v h)⟩

noncomputable def epsilonAbove (a : Ord) : Ord := Ordinal.nfp ((ω : Ord) ^ ·) (Order.succ a)

theorem epsilonAbove_lt (a : Ord) : a < epsilonAbove a :=
  (Order.lt_succ a).trans_le (Ordinal.le_nfp _ _)

theorem epsilonAbove_fp (a : Ord) : (ω : Ord) ^ epsilonAbove a = epsilonAbove a :=
  Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) _

noncomputable def epsilonGrowth (R : Rows) (A : ℕ → Prop) (additive : Bool) (a : Ord) : ℕ → Ord
  | 0 => epsilonAbove a
  | n+1 => epsilonAbove (nextBound R A additive (epsilonGrowth R A additive a n))

theorem epsilonGrowth_mono (R : Rows) (A : ℕ → Prop) (additive : Bool) (a : Ord) :
    StrictMono (epsilonGrowth R A additive a) :=
  strictMono_nat_of_lt_succ fun n => (lt_nextBound R A additive (epsilonGrowth R A additive a n)).trans
    (epsilonAbove_lt _)

theorem epsilonGrowth_fp (R : Rows) (A : ℕ → Prop) (additive : Bool) (a : Ord) :
    ∀ n, (ω : Ord) ^ epsilonGrowth R A additive a n = epsilonGrowth R A additive a n
  | 0 => epsilonAbove_fp a
  | _+1 => epsilonAbove_fp _

theorem epsilon_reflects_above (R : Rows) (A : ℕ → Prop) (additive : Bool) (a : Ord) :
    ∃ b, a < b ∧ (ω : Ord) ^ b = b ∧ WitnessClosed R A additive b := by
  let g := epsilonGrowth R A additive a
  let b := ⨆ n, g n
  have hm := epsilonGrowth_mono R A additive a
  have hB (n : ℕ) := Ordinal.le_iSup g n
  refine ⟨b,(epsilonAbove_lt a).trans_le (hB 0),?_,?_⟩
  · change ((ω : Ord) ^ (⨆ n, g n)) = ⨆ n, g n
    rw [Order.IsNormal.map_iSup (Ordinal.isNormal_opow Ordinal.one_lt_omega0) (Ordinal.bddAbove_of_small (s := Set.range g))]
    exact congrArg iSup (funext (epsilonGrowth_fp R A additive a))
  · intro p k ks n v hp hv ht
    have h (i : Fin n) : ∃ s : ℕ, v i < g s := Ordinal.lt_iSup_iff.mp (hv i i.isLt)
    choose s hs using h
    let u := Finset.univ.sup s
    have H (i : ℕ) (hi : i < n) : v i < g u :=
      (hs ⟨i,hi⟩).trans_le (hm.monotone (Finset.le_sup (f := s) (Finset.mem_univ (⟨i,hi⟩ : Fin n))))
    let q : Request (g u) := ⟨p,k,ks,n,fun i => Ordinal.ToType.mk ⟨v i,H i i.isLt⟩⟩
    have hEnv (i : ℕ) (hi : i<n) : v i = q.env i := by
      change v i = if h : i<n then (Ordinal.ToType.mk (o := g u) ⟨v i,H i h⟩).toOrd.val else 0
      rw [dif_pos hi]
      exact (congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply (⟨v i,H i hi⟩ : Set.Iio (g u)))).symm
    have h₁ := selected_correct (q := q) ((whole_env p (k::ks) n v q.env hp hEnv).mp ht)
    let w := q.selected R A additive
    refine ⟨w,fun i => ((selected_below_next R A additive q i).trans_le (epsilonAbove_lt _).le).trans_le (hB (u+1)),fun h₂ => h₁ ?_⟩
    have e : ks.sum+(k+n) = (k::ks).sum+n := by simp only [List.sum_cons]; omega
    exact (whole_env p ks (k+n) _ _ (e.symm ▸ hp) (prepend_env w hEnv)).mp h₂

theorem reflecting_eps_in_level {R : Rows} {A : ℕ → Prop}
    (hR : presents A true R) (hA : A 1) :
    ∀ n (a : Ord), (ω : Ord) ^ a = a → WitnessClosed R A true a → a ∈ level R n
  | 0, _, h, _ => h
  | n+1, a, ha, hc => by
    have h₁ := reflecting_eps_in_level hR hA n a ha hc
    obtain ⟨b,hab,hb,hcb⟩ := epsilon_reflects_above R A true a
    have h₂ := reflecting_eps_in_level hR hA n b hb hcb
    let E := level R n ∩ Set.Ioi a
    obtain ⟨c,hc',hMin⟩ := wellFounded_lt.has_min E ⟨b,h₂,hab⟩
    have hm : IsLeast E c := ⟨hc',fun x hx => not_lt.mp (hMin x hx)⟩
    have hr : R 1 a b := presenting_row_of_closed hR hab.le hc hcb Nat.one_pos hA
    exact ⟨h₁,c,hm,rowOne_between hR hA hc'.2.le (hm.2 ⟨h₂,hab⟩) hr⟩

theorem iv6_intersection_unbounded {R : Rows} {A : ℕ → Prop}
    (hR : presents A true R) (hA : A 1) (a : Ord) :
    ∃ b, a < b ∧ ∀ n, b ∈ level R n := by
  obtain ⟨b,hab,hb,hc⟩ := epsilon_reflects_above R A true a
  exact ⟨b,hab,fun n => reflecting_eps_in_level hR hA n b hb hc⟩

theorem iv6_intersection_min {R : Rows} {A : ℕ → Prop} (hR : presents A true R) (hA : A 1) :
    ∃ a, IsLeast {b | ∀ n, b ∈ level R n} a := by
  obtain ⟨b,_,hb⟩ := iv6_intersection_unbounded hR hA 0
  obtain ⟨c,hc,hm⟩ := wellFounded_lt.has_min {b | ∀ n, b ∈ level R n} ⟨b,hb⟩
  exact ⟨c,hc,fun x hx => not_lt.mp (hm x hx)⟩

noncomputable def epsilonIntersectionMin : Ord :=
  (iv6_intersection_min (presents_canon (· ≤ 1) true) le_rfl).choose

theorem level_congr {R S : Rows} (h : ∀ a b, R 1 a b ↔ S 1 a b) : ∀ n, level R n = level S n
  | 0 => rfl
  | n+1 => by
    ext x
    simp only [level, level_congr h n, Set.mem_setOf_eq, h]

theorem iv6_exact_remaining (a : Ord) : iv6 a ↔ a = epsilonIntersectionMin := by
  have hM : IsLeast {b | ∀ n, b ∈ level (canon (· ≤ 1) true) n} epsilonIntersectionMin :=
    (iv6_intersection_min (presents_canon (· ≤ 1) true) le_rfl).choose_spec
  constructor
  · rintro ⟨R,hR,ha⟩
    have hE := level_congr (fun a b => presents_unique hR (presents_canon (· ≤ 1) true) b 1 (Or.inr le_rfl) a)
    have e : {b | ∀ n, b ∈ level R n} = {b | ∀ n, b ∈ level (canon (· ≤ 1) true) n} := by
      simp only [hE]
    rw [e] at ha
    exact le_antisymm (ha.2 hM.1) (hM.2 ha.1)
  · rintro rfl
    exact ⟨_,presents_canon _ _,hM⟩

end Proofs.N61

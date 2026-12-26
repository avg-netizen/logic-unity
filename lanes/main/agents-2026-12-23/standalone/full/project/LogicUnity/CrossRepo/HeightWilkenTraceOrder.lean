-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceOrder; 88 of 135 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceScore

/-! # HeightWilkenTraceOrder

16 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`call_suffix`, `call_suffix_lt`, `call_cases`, `Low`, `Low.rest`, `Low.inner`, `Low.inside`, `Low.eq`,
`Low.mass_of_le`, `Low.from_lt`, `low_or_last`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open ConeBuchholzNCardinal hiding O

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (Principal)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

open ConeWilkenCompare (suffix_lt)

variable {h : Bool}

theorem Occ.embed (g : Occ j a h t) (p : Occ i s false a) (ij : i ≤ j) :
    Occ i s false t := by
  induction g with
  | here => exact p.inner ij
  | rest _ ih => exact ih.rest
  | inner jk _ ih => exact ih.inner (ij.trans jk)

theorem Occ.previous (g : Occ j a h t) (N : ℕ) :
    peak N j false a ≤ peak N j false t :=
  peak_le fun _ p => (g.embed p le_rfl).le_peak _

theorem suffix_le (p : u < v + ω ^ y) (q : x ≤ y) : u + ω ^ x ≤ v + ω ^ y := by
  have xy := (isNormal_opow one_lt_omega0).monotone q
  rcases le_total u v with l|l
  · exact add_le_add l xy
  · have e := Ordinal.add_sub_cancel_of_le l
    have t : u-v < ω ^ y := (add_lt_add_iff_left v).mp (e.trans_lt p)
    calc
      u + ω ^ x ≤ u + ω ^ y := add_le_add le_rfl xy
      _ = v + ω ^ y := by
        nth_rw 1 [← e]
        rw [add_assoc, (isPrincipal_add_omega0_opow y).add_eq_right t]

theorem suffix_exponent (p : u ≤ v) (q : v + ω ^ y ≤ u + ω ^ x) : y ≤ x := by
  apply le_of_not_gt
  intro h
  exact q.not_gt ((add_le_add p le_rfl).trans_lt
    ((add_lt_add_iff_left _).mpr ((isNormal_opow one_lt_omega0).strictMono h)))

theorem call_decompose (N j : ℕ) (t : Trace) :
    ∃ u x, u ≤ peak N j false t ∧ mass N t ≤ x ∧ call N j t = u + ω ^ x := by
  induction n : width t using Nat.strong_induction_on generalizing t with
  | h m ih =>
    rcases le_total (peak N j true t) (peak N j false t + ω ^ mass N t) with l|l
    · exact ⟨_, _, le_rfl, le_rfl, max_eq_left l⟩
    · have eq : call N j t = peak N j true t := max_eq_right l
      rcases peak_mem N j true t with z|⟨a, g, z⟩
      · exact ((call_pos N j t).ne' (eq.trans z)).elim
      obtain ⟨u, x, p, _, q⟩ := ih _ (g.short.trans_eq n) a rfl
      have le := p.trans (g.previous N)
      exact ⟨u, x, le, suffix_exponent le (l.trans_eq (z.trans q)), eq.trans (z.trans q)⟩

theorem call_suffix (p : u < call N j t) (q : x ≤ mass N t) :
    u + ω ^ x ≤ call N j t := by
  obtain ⟨v, y, _, l, e⟩ := call_decompose N j t
  rw [e] at p ⊢
  exact suffix_le p (q.trans l)

theorem call_suffix_lt (p : u < call N j t) (q : x < mass N t) :
    u + ω ^ x < call N j t := by
  obtain ⟨v, y, _, l, e⟩ := call_decompose N j t
  rw [e] at p ⊢
  exact suffix_lt p (q.trans_le l)

theorem call_cases (p : call N j s < call N j t) :
    mass N s < mass N t ∨
    (∃ a, Occ j a false t ∧ call N j s ≤ call N j a) ∨
    ∃ a, Occ j a true t ∧ call N j s < call N j a := by
  by_contra! e
  have u := peak_lt (call_pos N j s) e.2.1
  exact p.not_ge (max_le (call_suffix u e.1) (peak_le e.2.2))

def Low (N j : ℕ) (x : O) (t : Trace) : Prop :=
  ∀ a, Exposed j a t → call N j a < x

theorem Low.rest (g : Low N j x (.cons k a r)) : Low N j x r :=
  fun _ p => g _ p.rest

theorem Low.inner (g : Low N j x (.cons k a r)) (jk : j ≤ k) : Low N j x a :=
  fun _ p => g _ (p.inner jk)

theorem Low.inside (g : Low N j x t) (p : Occ k a h t) (jk : j ≤ k) : Low N j x a := by
  induction p with
  | here => exact g.inner jk
  | rest _ ih => exact ih g.rest
  | inner kl _ ih => exact ih (g.inner (jk.trans kl))

theorem Low.eq (g : Low N j (call N j t) t) :
    call N j t = peak N j false t + ω ^ mass N t := by
  have ht := peak_lt (h := true) (call_pos N j t) (fun _ h => g _ h.exposed)
  exact max_eq_left (le_of_not_gt fun l => ht.not_ge (max_eq_right l.le).le)

theorem Low.mass_of_le (l : Low N k (call N j t) s) (h : call N j t ≤ call N k s) :
    mass N t ≤ mass N s := by
  by_contra! b
  have p : peak N k false s < call N j t :=
    peak_lt (call_pos ..) fun _ a => l _ a.exposed
  exact h.not_gt (max_lt (call_suffix_lt p b)
    (peak_lt (call_pos ..) fun _ a => l _ a.exposed))

theorem Low.from_lt (g : call N j s < call N j t) : Low N j (call N j t) s :=
  fun _ p => (p.le_call N).trans_lt g

theorem low_or_last (N j : ℕ) (t : Trace) :
    Low N j (call N j t) t ∨ ∃ a, Occ j a true t ∧ call N j t = call N j a := by
  by_cases h : Low N j (call N j t) t
  · exact .inl h
  · unfold Low at h
    push Not at h
    obtain ⟨a, ⟨f, g⟩, ge⟩ := h
    cases f
    · exact (ge.not_gt (g.lt_call N)).elim
    · exact .inr ⟨_, g, le_antisymm ge (g.le_call N)⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

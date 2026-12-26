-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenCompareSums; 76 of 106 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeWilkenCompareParameter

/-! # ConeWilkenCompareSums

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenCompare:
`LetterOK.unique`, `Word.unique`, `Word.head_bound`, `Word.compare_of_letters`, `suffix_lt`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare

open Ordinal Wilken2021 ConeBuchholzNCardinal

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem parts_injective parts_ex head_le_sumL sumL_lt_of)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {N i j k n m : ℕ} {a b d x y : O}

variable {F : Frame}

variable {p q : Letter} {xs ys : List Letter}

theorem Word.unique_of_letters (vx : Word F N n xs) (vy : Word F N m ys)
    (u : ∀ p q, LetterOK F N n p → LetterOK F N m q → p.src = q.src → p = q)
    (e : source xs = source ys) : xs = ys := by
  have eq := parts_injective vx.1 vy.1 vx.heads vy.heads e
  clear e
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at eq
  | cons p xs ih =>
    cases ys with
    | nil => simp at eq
    | cons q ys =>
      obtain ⟨r, s⟩ := List.cons.inj eq
      exact congr (congrArg List.cons (u p q (vx.2 _ List.mem_cons_self)
        (vy.2 _ List.mem_cons_self) r)) (ih vx.tail vy.tail s)

theorem LetterOK.unique (vp : LetterOK F N n p) (vq : LetterOK F N m q) (e : p.src = q.src) :
    p = q := by
  induction n generalizing m p q with
  | zero => exact False.elim vp
  | succ n ih =>
    cases m with
    | zero => exact False.elim vq
    | succ m =>
      obtain ⟨j, xs, hj, vx, _, rfl⟩ := vp.unfold
      obtain ⟨k, ys, hk, vy, _, rfl⟩ := vq.unfold
      obtain ⟨rfl, h⟩ := theta_unique hj hk (vx.collapses hj) (vy.collapses hk) e
      exact congrArg _ (vx.unique_of_letters vy (fun _ _ => ih) h)

theorem Word.unique (vx : Word F N n xs) (vy : Word F N m ys) (e : source xs = source ys) :
    xs = ys :=
  vx.unique_of_letters vy (fun _ _ => LetterOK.unique) e

theorem Word.head_bound (v : Word F N n (p::xs)) (h : q ∈ p::xs) : q.src ≤ p.src := by
  rcases List.mem_cons.mp h with rfl|hq
  · exact le_rfl
  · exact (List.pairwise_cons.mp v.1).1 _ (List.mem_map_of_mem hq)

theorem Word.compare_of_letters (vx : Word F N n xs) (vy : Word F N m ys)
    (u : ∀ p q, LetterOK F N n p → LetterOK F N m q → p.src < q.src → p.dst < q.dst)
    (e : source xs < source ys) : target xs < target ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (lt_irrefl _ e).elim
    | cons q ys => exact (ep (vy.2 q List.mem_cons_self).image).trans_le le_self_add
  | cons p xs ih =>
    cases ys with
    | nil => exact (not_lt_of_ge zero_le e).elim
    | cons q ys =>
      have vp := vx.2 p List.mem_cons_self
      have vq := vy.2 q List.mem_cons_self
      rcases lt_trichotomy p.src q.src with l|l|l
      · refine lt_of_lt_of_le (b := q.dst) ?_ le_self_add
        apply sumL_lt_of ⟨ep vq.image, plus vq.image⟩
        intro a ha
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        exact u r q (vx.2 r hr) vq ((vx.head_bound hr).trans_lt l)
      · obtain rfl := vp.unique vq l
        rw [source_cons, source_cons, add_lt_add_iff_left] at e
        exact (add_lt_add_iff_left _).mpr (ih vx.tail vy.tail e)
      · have z : source (q::ys) < p.src := by
          apply sumL_lt_of vp.principal
          intro a ha
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
          exact (vy.head_bound hr).trans_lt l
        exact (lt_asymm e (z.trans_le le_self_add)).elim

/-- Any lower prefix can be extended by a smaller principal suffix. -/
theorem suffix_lt (h : a < b + ω^y) (l : x < y) : a + ω^x < b + ω^y := by
  have u := (isNormal_opow one_lt_omega0).strictMono l
  rcases le_total a b with ab|ba
  · exact (add_le_add ab le_rfl).trans_lt ((add_lt_add_iff_left _).mpr u)
  · have e := Ordinal.add_sub_cancel_of_le ba
    have t : a-b < ω^y := (add_lt_add_iff_left b).mp (e.trans_lt h)
    calc
      a + ω^x = b + (a-b + ω^x) := by rw [← add_assoc, e]
      _ < b + ω^y := (add_lt_add_iff_left b).mpr (isPrincipal_add_omega0_opow y t u)

end LogicUnity.CrossRepo.ConeWilkenCompare

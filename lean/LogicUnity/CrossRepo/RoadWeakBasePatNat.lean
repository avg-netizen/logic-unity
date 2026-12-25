import LogicUnity.CrossRepo.RoadWeakBasePatSen
import LogicUnity.CrossRepo.RoadWeakBaseFinSourceStd

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 9: what `patSent` says on ℕ

**`pat_std`**: on ℕ the sentence `patSent` says: for each sequence of pure patterns of resemblance of order 2 (`Pat`, part 1) with ≤₂-height at most 1 and at most two <₂-successors for each point, some pattern is covered by a later one.
So the words of `Lw` are all patterns of this kind (`code_of`), and only these (`pat_of`).
-/

namespace LogicUnity.CrossRepo.WeakBase.PatN
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Uni PatR WeakBase.Std
open LogicUnity.CrossRepo.WeakBase.PatM (An Bn Cn tr Lw CovM Cv)

set_option autoImplicit false
set_option linter.unusedVariables false

/-- The three numbers of a letter and the length, as natural numbers. -/
noncomputable def a1 (w i : ℕ) : ℕ := An (𝔐 := standard) w i
noncomputable def b1 (w i : ℕ) : ℕ := Bn (𝔐 := standard) w i
noncomputable def c1 (w i : ℕ) : ℕ := Cn (𝔐 := standard) w i
noncomputable def ln (w : ℕ) : ℕ := leng (𝔐 := standard) w
/-- ≤₁ and ≤₂ of a word on ℕ. -/
def S1 (w i j : ℕ) : Prop := i ≤ j ∧ j < i + a1 w i
def S2 (w i j : ℕ) : Prop := j = i ∨ (¬ b1 w i = 0 ∧ j = i + b1 w i) ∨ (¬ c1 w i = 0 ∧ j = i + c1 w i)
/-- The conditions at one point, on ℕ. -/
def Q (w k n : ℕ) : Prop := 0 < a1 w k ∧ k + a1 w k ≤ n ∧ (∀ j, j < a1 w k → j + a1 w (k + j) ≤ a1 w k) ∧ (b1 w k < a1 w k ∧ c1 w k < a1 w k) ∧
  (¬ b1 w k = 0 → b1 w (k + b1 w k) = 0 ∧ c1 w (k + b1 w k) = 0) ∧ (¬ c1 w k = 0 → b1 w (k + c1 w k) = 0 ∧ c1 w (k + c1 w k) = 0) ∧
  (∀ j, j < b1 w k → 0 < j → ¬ j = c1 w k → j + a1 w (k + j) ≤ b1 w k) ∧ ∀ j, j < c1 w k → 0 < j → ¬ j = b1 w k → j + a1 w (k + j) ≤ c1 w k
theorem lw_nat (w : ℕ) : Lw (𝔐 := standard) w ↔ ∀ k, k < ln w → Q w k (ln w) :=
  forall_congr' fun k => imp_congr Iff.rfl <| and_congr Iff.rfl <| and_congr (le_std _ _) <| and_congr (forall_congr' fun j => imp_congr Iff.rfl (le_std _ _)) <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr (forall_congr' fun j => imp_congr Iff.rfl <| imp_congr Iff.rfl <| imp_congr Iff.rfl (le_std _ _)) (forall_congr' fun j => imp_congr Iff.rfl <| imp_congr Iff.rfl <| imp_congr Iff.rfl (le_std _ _))
theorem r1_nat (w i j : ℕ) : PatM.R1 (𝔐 := standard) w i j ↔ S1 w i j := and_congr (le_std _ _) Iff.rfl

/-- The word w is the pattern P. -/
def Codes {n : ℕ} (w : ℕ) (P : PatR.Pat n) : Prop := ln w = n ∧ ∀ x y : Fin n, (P.r1 x y ↔ S1 w x y) ∧ (P.r2 x y ↔ S2 w x y)

/-- **Each lawful word is a pattern of the kind described.** -/
theorem pat_of (w : ℕ) (o : ∀ k, k < ln w → Q w k (ln w)) : ∃ P : PatR.Pat (ln w), Small P ∧ Codes w P := by
  refine ⟨{ r1 := fun x y => S1 w x y, r2 := fun x y => S2 w x y, po1 := ?_, po2 := ?_, sub1 := fun x y h => h.1, resp1 := fun x y z a b h => ⟨a, lt_of_le_of_lt b h.2⟩, sub2 := fun x y h => ?_, resp2 := fun x y z a b h => ?_ }, ⟨?_, ?_⟩, rfl, fun x y => ⟨Iff.rfl, Iff.rfl⟩⟩
  · exact { refl := fun x => ⟨le_rfl, by have := (o x x.2).1; omega⟩
            trans := fun x y z h k => by
              obtain ⟨a, b⟩ := h; obtain ⟨c, d⟩ := k
              have := (o x x.2).2.2.1 (y - x) (by omega)
              rw [show (x : ℕ) + (y - x) = y by omega] at this
              exact ⟨by omega, by omega⟩
            antisymm := fun x y h k => Fin.ext (le_antisymm h.1 k.1) }
  · exact { refl := fun x => .inl rfl
            trans := fun x y z h k => by
              obtain ⟨-, -, -, -, f1, f2, -⟩ := o x x.2
              rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
              · rwa [Fin.ext h] at k
              · have e := f1 h0; rw [← h] at e
                rcases k with k | ⟨k0, k⟩ | ⟨k0, k⟩
                exacts [by rw [Fin.ext k]; exact .inr (.inl ⟨h0, h⟩), absurd e.1 k0, absurd e.2 k0]
              · have e := f2 h0; rw [← h] at e
                rcases k with k | ⟨k0, k⟩ | ⟨k0, k⟩
                exacts [by rw [Fin.ext k]; exact .inr (.inr ⟨h0, h⟩), absurd e.1 k0, absurd e.2 k0]
            antisymm := fun x y h k => Fin.ext (by unfold S2 at h k; omega) }
  · have a := (o x x.2).1; have b := (o x x.2).2.2.2.1
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨by omega, by omega⟩
  · obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    obtain ⟨-, -, -, -, -, -, f1, f2⟩ := o x x.2
    by_cases e : (y : ℕ) = x
    · exact .inl e
    rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
    · omega
    · by_cases e' : (y : ℕ) = z
      · exact .inr (.inl ⟨h0, by omega⟩)
      by_cases e2 : (y : ℕ) - x = c1 w x
      · exact .inr (.inr ⟨by omega, by omega⟩)
      · have := f1 (y - x) (by omega) (by omega) e2
        rw [show (x : ℕ) + (y - x) = y by omega] at this; omega
    · by_cases e' : (y : ℕ) = z
      · exact .inr (.inr ⟨h0, by omega⟩)
      by_cases e2 : (y : ℕ) - x = PatN.b1 w x
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · have := f2 (y - x) (by omega) (by omega) e2
        rw [show (x : ℕ) + (y - x) = y by omega] at this; omega
  · intro x y z h k
    obtain ⟨-, -, -, -, f1, f2, -⟩ := o x x.2
    rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
    · exact .inl (Fin.ext h.symm)
    · have e := f1 h0; rw [← h] at e
      rcases k with k | ⟨k0, -⟩ | ⟨k0, -⟩
      exacts [.inr (Fin.ext k.symm), absurd e.1 k0, absurd e.2 k0]
    · have e := f2 h0; rw [← h] at e
      rcases k with k | ⟨k0, -⟩ | ⟨k0, -⟩
      exacts [.inr (Fin.ext k.symm), absurd e.1 k0, absurd e.2 k0]
  · intro x y₁ y₂ y₃ h1 h2 h3
    simp only [Fin.ext_iff]
    unfold S2 at h1 h2 h3; omega

/-- The ≤₁-block of a point. -/
theorem blk {n : ℕ} (P : PatR.Pat n) (x : Fin n) : ∃ a, 0 < a ∧ (x : ℕ) + a ≤ n ∧ ∀ y : Fin n, P.r1 x y ↔ (x : ℕ) ≤ y ∧ (y : ℕ) < x + a := by
  classical
  have := P.po1
  have ex : ∃ a, 0 < a ∧ ∀ h : (x : ℕ) + a < n, ¬ P.r1 x ⟨x + a, h⟩ := ⟨n, by have := x.2; omega, fun h => by omega⟩
  obtain ⟨a0, ha⟩ := Nat.find_spec ex
  have mn := fun b => Nat.find_min ex (m := b)
  generalize Nat.find ex = a at a0 ha mn
  have low (j : ℕ) (h : j < a) : ∃ l : (x : ℕ) + j < n, P.r1 x ⟨x + j, l⟩ := by
    by_cases j0 : j = 0
    · subst j0; exact ⟨x.2, _root_.Std.Refl.refl (r := P.r1) x⟩
    · have := mn j h; push Not at this; exact this (by omega)
  refine ⟨a, a0, ?_, fun y => ⟨fun h => ⟨P.sub1 _ _ h, ?_⟩, fun h => ?_⟩⟩
  · obtain ⟨l, -⟩ := low (a - 1) (by omega); omega
  · by_contra c
    have l : (x : ℕ) + a < n := by have := y.2; omega
    exact ha l (P.resp1 x ⟨x + a, l⟩ y (Fin.mk_le_mk.mpr (by simp) : (⟨x, x.2⟩ : Fin n) ≤ _) (Fin.mk_le_mk.mpr (by omega) : _ ≤ (⟨y, y.2⟩ : Fin n)) h)
  · obtain ⟨l, r⟩ := low (y - x) (by omega)
    rwa [show (⟨(x : ℕ) + (y - x), l⟩ : Fin n) = y from Fin.ext (by simp only; omega)] at r
/-- The at most two <₂-successors of a point. -/
theorem two {n : ℕ} {P : PatR.Pat n} (s : Small P) (x : Fin n) : ∃ b c : ℕ, (x : ℕ) + b < n ∧ (x : ℕ) + c < n ∧ ∀ y : Fin n, P.r2 x y ↔ (y : ℕ) = x ∨ (¬ b = 0 ∧ (y : ℕ) = x + b) ∨ (¬ c = 0 ∧ (y : ℕ) = x + c) := by
  have := P.po2
  have rf : P.r2 x x := _root_.Std.Refl.refl (r := P.r2) x
  have up (y : Fin n) (h : P.r2 x y) : (x : ℕ) ≤ y := P.sub1 _ _ (P.sub2 _ _ h)
  by_cases h1 : ∃ y, P.r2 x y ∧ y ≠ x
  swap
  · push Not at h1
    exact ⟨0, 0, x.2, x.2, fun y => ⟨fun h => .inl (congrArg Fin.val (h1 y h)), fun h => by rw [show y = x from Fin.ext (by omega)]; exact rf⟩⟩
  obtain ⟨y, hy, yx⟩ := h1
  have uy := up y hy
  have ny : (y : ℕ) ≠ x := fun h => yx (Fin.ext h)
  by_cases h2 : ∃ z, P.r2 x z ∧ z ≠ x ∧ z ≠ y
  swap
  · push Not at h2
    refine ⟨y - x, 0, by have := y.2; omega, x.2, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_cases zx : z = x
      · exact .inl (congrArg Fin.val zx)
      · have := congrArg Fin.val (h2 z h zx); exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases h with h | h | h
      · rw [show z = x from Fin.ext h]; exact rf
      · rw [show z = y from Fin.ext (by omega)]; exact hy
      · exact absurd rfl h.1
  obtain ⟨z, hz, zx, zy⟩ := h2
  have uz := up z hz
  have nz : (z : ℕ) ≠ x := fun h => zx (Fin.ext h)
  refine ⟨y - x, z - x, by have := y.2; omega, by have := z.2; omega, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases s.2 x y z v hy hz h with e | e | e | e | e | e
    · exact absurd e.symm yx
    · exact absurd e.symm zx
    · exact .inl (congrArg Fin.val e.symm)
    · exact absurd e.symm zy
    · exact .inr (.inl ⟨by omega, by rw [← e]; omega⟩)
    · exact .inr (.inr ⟨by omega, by rw [← e]; omega⟩)
  · rcases h with h | h | h
    · rw [show v = x from Fin.ext h]; exact rf
    · rw [show v = y from Fin.ext (by omega)]; exact hy
    · rw [show v = z from Fin.ext (by omega)]; exact hz

/-- **Each pattern of the kind described is a lawful word.** -/
theorem code_of {n : ℕ} (P : PatR.Pat n) (s : Small P) : ∃ w : ℕ, (∀ k, k < ln w → Q w k (ln w)) ∧ Codes w P := by
  have := P.po1
  choose a a0 an ha using blk P
  choose b c bn cn hbc using two s
  let l : List ℕ := List.ofFn fun x : Fin n => (tr (𝔐 := standard) (a x) (b x) (c x) : ℕ)
  let w : ℕ := cl l
  have hl : l.length = n := List.length_ofFn
  have hw : ln w = n := (leng_std l).trans hl
  have hn (x : Fin n) : nth (𝔐 := standard) w (x : ℕ) = tr (𝔐 := standard) (a x) (b x) (c x) := (nth_std l x (lt_of_lt_of_eq x.2 hl.symm)).trans (List.getElem_ofFn _)
  have A (x : Fin n) : a1 w x = a x := (PatM.abc (hn x)).1
  have B (x : Fin n) : b1 w x = b x := (PatM.abc (hn x)).2.1
  have C (x : Fin n) : c1 w x = c x := (PatM.abc (hn x)).2.2
  have r1 (x y : Fin n) : P.r1 x y ↔ S1 w x y := by unfold S1; rw [A]; exact ha x y
  have r2 (x y : Fin n) : P.r2 x y ↔ S2 w x y := by unfold S2; rw [B, C]; exact hbc x y
  have ba (x : Fin n) : b x < a x := by
    by_cases h : b x = 0
    · rw [h]; exact a0 x
    · have := ((ha x _).mp (P.sub2 _ _ ((hbc x ⟨x + b x, bn x⟩).mpr (.inr (.inl ⟨h, rfl⟩))))).2; simp only at this; omega
  have ca (x : Fin n) : c x < a x := by
    by_cases h : c x = 0
    · rw [h]; exact a0 x
    · have := ((ha x _).mp (P.sub2 _ _ ((hbc x ⟨x + c x, cn x⟩).mpr (.inr (.inr ⟨h, rfl⟩))))).2; simp only at this; omega
  -- a successor has no successor
  have fl (x y : Fin n) (h : P.r2 x y) (xy : x ≠ y) : b y = 0 ∧ c y = 0 := by
    constructor
    · by_contra h'
      rcases s.1 x y _ h ((hbc y ⟨y + b y, bn y⟩).mpr (.inr (.inl ⟨h', rfl⟩))) with e | e
      · exact xy e
      · have := congrArg Fin.val e; simp only at this; omega
    · by_contra h'
      rcases s.1 x y _ h ((hbc y ⟨y + c y, cn y⟩).mpr (.inr (.inr ⟨h', rfl⟩))) with e | e
      · exact xy e
      · have := congrArg Fin.val e; simp only at this; omega
  -- a point between x and a successor t, no successor itself: its block ends before t
  have re (x y t : Fin n) (xy : (x : ℕ) < y) (yt : (y : ℕ) < t) (h : P.r2 x t) (hy : ¬ P.r2 x y) : (y : ℕ) + a y ≤ t := by
    by_contra q
    have r : P.r1 y t := (ha y t).mpr ⟨yt.le, by omega⟩
    have r' : P.r1 x y := P.resp1 x y t (Fin.le_def.mpr xy.le) (Fin.le_def.mpr yt.le) (P.sub2 _ _ h)
    exact hy (P.resp2 x y t r' r h)
  refine ⟨w, fun k hk => ?_, hw, fun x y => ⟨r1 x y, r2 x y⟩⟩
  rw [hw] at hk ⊢
  obtain ⟨x, rfl⟩ : ∃ x : Fin n, (x : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
  have ab := ba x; have ac := ca x; have an' := an x
  unfold Q; rw [A, B, C]
  have at' (j : ℕ) (h : (x : ℕ) + j < n) : a1 w (x + j) = a ⟨x + j, h⟩ := A ⟨x + j, h⟩
  refine ⟨a0 x, an x, fun j hj => ?_, ⟨ab, ac⟩, fun h => ?_, fun h => ?_, fun j hj j0 jc => ?_, fun j hj j0 jb => ?_⟩
  · rw [at' j (by omega)]
    let y : Fin n := ⟨x + j, by omega⟩
    have p := a0 y; have q := an y
    have r : P.r1 x y := (ha x y).mpr ⟨by simp [y], by simp only [y]; omega⟩
    have r' : P.r1 y ⟨y + a y - 1, by omega⟩ := (ha y _).mpr ⟨by simp only; omega, by simp only; omega⟩
    have := ((ha x _).mp (IsTrans.trans (r := P.r1) _ _ _ r r')).2
    simp only [y] at this p ⊢; omega
  · have := fl x ⟨x + b x, bn x⟩ ((hbc x _).mpr (.inr (.inl ⟨h, rfl⟩))) fun e => by have := congrArg Fin.val e; simp only at this; omega
    exact ⟨(B ⟨x + b x, bn x⟩).trans this.1, (C ⟨x + b x, bn x⟩).trans this.2⟩
  · have := fl x ⟨x + c x, cn x⟩ ((hbc x _).mpr (.inr (.inr ⟨h, rfl⟩))) fun e => by have := congrArg Fin.val e; simp only at this; omega
    exact ⟨(B ⟨x + c x, cn x⟩).trans this.1, (C ⟨x + c x, cn x⟩).trans this.2⟩
  · rw [at' j (by omega)]
    have := re x ⟨x + j, by omega⟩ ⟨x + b x, bn x⟩ (by simp only; omega) (by simp only; omega) ((hbc x _).mpr (.inr (.inl ⟨by omega, rfl⟩))) fun q => by have := (hbc x _).mp q; simp only at this; omega
    simp only at this; omega
  · rw [at' j (by omega)]
    have := re x ⟨x + j, by omega⟩ ⟨x + c x, cn x⟩ (by simp only; omega) (by simp only; omega) ((hbc x _).mpr (.inr (.inr ⟨by omega, rfl⟩))) fun q => by have := (hbc x _).mp q; simp only at this; omega
    simp only at this; omega

noncomputable def en (w i : ℕ) : ℕ := nth (𝔐 := standard) w i
theorem cov_nat (w v : ℕ) : CovM (𝔐 := standard) w v ↔ ∃ H : ℕ, (∀ i j : ℕ, i < j → j < ln w → en H i < en H j) ∧ (∀ i : ℕ, i < ln w → en H i < ln v) ∧
    (∀ i j : ℕ, i < ln w → j < ln w → S1 w i j → S1 v (en H i) (en H j)) ∧ ∀ i j : ℕ, i < ln w → j < ln w → S2 w i j → S2 v (en H i) (en H j) :=
  exists_congr fun H => and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr (forall_congr' fun i => forall_congr' fun j => imp_congr Iff.rfl <| imp_congr Iff.rfl <| imp_congr (r1_nat _ _ _) (r1_nat _ _ _)) Iff.rfl
/-- **Covering of words is covering of patterns.** -/
theorem cov_iff {n m : ℕ} {P : PatR.Pat n} {R : PatR.Pat m} {w v : ℕ} (hw : Codes w P) (hv : Codes v R) : CovM (𝔐 := standard) w v ↔ PatR.Cov P R := by
  rw [cov_nat]
  obtain ⟨rfl, hw⟩ := hw; obtain ⟨rfl, hv⟩ := hv
  constructor
  · rintro ⟨H, a, b, c, d⟩
    have mo : ∀ x y : Fin (ln w), x < y → en H x < en H y := fun x y l => a x y l y.2
    refine ⟨fun x => ⟨en H x, b x x.2⟩, fun x y e => ?_, fun x y l => ?_, fun x y r => ?_, fun x y r => ?_⟩
    · have e := congrArg Fin.val e
      rcases lt_trichotomy x y with l | l | l
      · exact absurd e (mo x y l).ne
      · exact l
      · exact absurd e (mo y x l).ne'
    · rcases l.lt_or_eq with l | rfl
      · exact Fin.le_def.mpr (mo x y l).le
      · exact le_rfl
    · exact (hv _ _).1.mpr (c x y x.2 y.2 ((hw x y).1.mp r))
    · exact (hv _ _).2.mpr (d x y x.2 y.2 ((hw x y).2.mp r))
  · rintro ⟨h, inj, a, c, d⟩
    let l : List ℕ := List.ofFn fun x : Fin (ln w) => (h x : ℕ)
    have hl : l.length = ln w := List.length_ofFn
    have hn (i : ℕ) (hi : i < ln w) : en (cl l) i = (h ⟨i, hi⟩ : ℕ) := (nth_std l i (lt_of_lt_of_eq hi hl.symm)).trans (List.getElem_ofFn _)
    refine ⟨cl l, fun i j ij hj => ?_, fun i hi => ?_, fun i j hi hj r => ?_, fun i j hi hj r => ?_⟩
    · have hi : i < ln w := lt_trans ij hj
      rw [hn i hi, hn j hj]
      exact lt_of_le_of_ne (Fin.le_def.mp (a ⟨i, hi⟩ ⟨j, hj⟩ (Fin.le_def.mpr ij.le))) fun e => ij.ne (congrArg Fin.val (inj (Fin.ext e)))
    · rw [hn i hi]; exact (h _).2
    · rw [hn i hi, hn j hj]; exact (hv _ _).1.mp (c ⟨i, hi⟩ ⟨j, hj⟩ ((hw ⟨i, hi⟩ ⟨j, hj⟩).1.mpr r))
    · rw [hn i hi, hn j hj]; exact (hv _ _).2.mp (d ⟨i, hi⟩ ⟨j, hj⟩ ((hw ⟨i, hi⟩ ⟨j, hj⟩).2.mpr r))

/-- **What `patSent` says on ℕ**, with the patterns and coverings of part 1. -/
theorem pat_std : Tru standard PatM.patSent ↔ ∀ (n : ℕ → ℕ) (P : ∀ i, PatR.Pat (n i)), (∀ i, Small (P i)) → ∃ i j, i < j ∧ PatR.Cov (P i) (P j) := by
  rw [PatM.tru_patSent]
  constructor
  · intro W n P s
    choose w o k using fun i => code_of (P i) (s i)
    have g : IsFun (𝔐 := standard) (relSet fun (n : ℕ) y => y = w n) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (n : ℕ) : g.val n = w n := g.val_eq.mpr (mem_relSet.mpr rfl)
    obtain ⟨i, j, l, e⟩ := W _ g fun n => by rw [v]; exact (lw_nat _).mpr (o n)
    rw [v, v] at e
    exact ⟨i, j, l, (cov_iff (k i) (k j)).mp e⟩
  · intro W G g d
    choose P s k using fun i => pat_of (g.val i) ((lw_nat _).mp (d i))
    obtain ⟨i, j, l, e⟩ := W _ P s
    exact ⟨i, j, l, (cov_iff (k i) (k j)).mpr e⟩
end LogicUnity.CrossRepo.WeakBase.PatN

import LogicUnity.CrossRepo.SubtleIneffable
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Baumgartner's `n`-subtle → smaller `(n-1)`-ineffable hierarchy

This module connects `SubtleIneffable.Ineffable` (used in A-R1233) with
Baumgartner's `n`-subtle cardinals:

* `Subtle κ N` (full `(N+1)`-point homogeneity on every club for regressive
  assignments on increasing `N`-tuples) and the weaker `ShiftSubtle κ N`
  (agreement between the left and right `N`-prefixes of an `(N+1)`-tuple).
* `Ineffable κ N → Subtle κ N` and `Subtle κ N → ShiftSubtle κ N` for all `N`.
* `Subtle κ (N + 1) → Subtle κ N` for all `N`.
* `stationary_regular_of_shiftSubtle`: every `1`-shift-subtle cardinal has a
  stationary set of uncountable regular cardinals below it.
* `stationary_ineffable1_of_shiftSubtle2` (Baumgartner): every `2`-shift-subtle
  (hence every `2`-subtle) cardinal has a stationary set of `1`-ineffable
  (ineffable) cardinals below it.
* Scope note: the general step `Subtle κ (N + 1) → stationary {α | Ineffable α N}`
  for `N ≥ 2` is not proved here; see the accompanying memo.
-/

namespace LogicUnity.CrossRepo.SubtleBaumgartnerIneffable

open LogicUnity.CrossRepo.SubtleReflection
open Cardinal Order

universe u

/-- A subset of `Pt κ` is stationary if it meets every club. -/
def IsStationary {κ : Cardinal.{u}} (A : Set (Pt κ)) : Prop :=
  ∀ C : Set (Pt κ), IsClub C → (A ∩ C).Nonempty

/-- `N`-subtlety: on every club `C`, every assignment `S` to increasing `N`-tuples
has an increasing `(N+1)`-tuple `u` in `C` all of whose length-`N` sublists agree
below their smaller head. -/
structure Subtle (κ : Cardinal.{u}) (N : ℕ) : Prop where
  regular : κ.IsRegular
  uncountable : ℵ₀ < κ
  homogeneous : ∀ (C : Set (Pt κ)), IsClub C →
    ∀ S : List (Pt κ) → Set (Pt κ), ∃ u : List (Pt κ),
      u.Pairwise (· < ·) ∧ u.length = N + 1 ∧ (∀ x ∈ u, x ∈ C) ∧
      ∀ s t : List (Pt κ), s.Sublist u → t.Sublist u →
        s.length = N → t.length = N →
        ∀ a b, s.head? = some a → t.head? = some b → a ≤ b →
          ∀ δ < a, (δ ∈ S s ↔ δ ∈ S t)

/-- Weak (shifted) `N`-subtlety: only requires `u.take N` and `u.drop 1` to agree
below the head of `u.take N`. -/
structure ShiftSubtle (κ : Cardinal.{u}) (N : ℕ) : Prop where
  regular : κ.IsRegular
  uncountable : ℵ₀ < κ
  homogeneous : ∀ (C : Set (Pt κ)), IsClub C →
    ∀ S : List (Pt κ) → Set (Pt κ), ∃ u : List (Pt κ),
      u.Pairwise (· < ·) ∧ u.length = N + 1 ∧ (∀ x ∈ u, x ∈ C) ∧
      ∀ a b, (u.take N).head? = some a → (u.drop 1).head? = some b → a ≤ b →
        ∀ δ < a, (δ ∈ S (u.take N) ↔ δ ∈ S (u.drop 1))

/-! ## Basic hierarchy implications -/

theorem shiftSubtle_of_subtle {κ : Cardinal.{u}} {N : ℕ} (h : Subtle κ N) :
    ShiftSubtle κ N := by
  refine ⟨h.regular, h.uncountable, fun C hC S => ?_⟩
  obtain ⟨u, inc, len, inC, hom⟩ := h.homogeneous C hC S
  refine ⟨u, inc, len, inC, fun a b ha hb ab δ hδ => ?_⟩
  exact hom (u.take N) (u.drop 1) (List.take_sublist N u) (List.drop_sublist 1 u)
    (by simp [len]) (by simp [len]) a b ha hb ab δ hδ

theorem subtle_of_ineffable {κ : Cardinal.{u}} {N : ℕ} (h : Ineffable κ N) :
    Subtle κ N := by
  refine ⟨h.regular, h.uncountable, fun C hC S => ?_⟩
  obtain ⟨H, stat, hom⟩ := h.homogeneous S
  have pick (a : Pt κ) : ∃ b : Pt κ, a < b ∧ b ∈ H ∧ b ∈ C := by
    obtain ⟨b, bH, bC, ab⟩ := stat _ (above_club h.regular h.uncountable hC a)
    exact ⟨b, ab, bH, bC⟩
  choose nx up inH inC using pick
  let z : Pt κ := ⟨0, ord_pos.mpr (aleph0_pos.trans h.uncountable)⟩
  let X : ℕ → Pt κ := fun n => nx^[n + 1] z
  have X_succ (n : ℕ) : X (n + 1) = nx (X n) := Function.iterate_succ_apply' _ _ _
  have mono : StrictMono X := strictMono_nat_of_lt_succ (fun n => X_succ n ▸ up _)
  have XH (n : ℕ) : X n ∈ H := by
    change nx^[n + 1] z ∈ H
    rw [Function.iterate_succ_apply']
    exact inH _
  have XC (n : ℕ) : X n ∈ C := by
    change nx^[n + 1] z ∈ C
    rw [Function.iterate_succ_apply']
    exact inC _
  let u := (List.range (N + 1)).map X
  have pinc : u.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => mono h) List.pairwise_lt_range
  refine ⟨u, pinc, by simp [u], ?_, ?_⟩
  · intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact XC n
  · intro s t hs ht ls lt a b ha hb ab δ hδ
    have sH : ∀ x ∈ s, x ∈ H := fun x hx => by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp (hs.subset hx)
      exact XH n
    have tH : ∀ x ∈ t, x ∈ H := fun x hx => by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp (ht.subset hx)
      exact XH n
    exact hom s t (pinc.sublist hs) (pinc.sublist ht) ls lt sH tH a b ha hb ab δ hδ

private lemma list_split_last {α : Type*} (u : List α) {k : ℕ} (len : u.length = k + 1) :
    ∃ (w : List α) (top : α), w.length = k ∧ u = w ++ [top] := by
  have hd : (u.drop k).length = 1 := by simp [len]
  cases hdrop : u.drop k with
  | nil => simp [hdrop] at hd
  | cons x xs =>
    simp [hdrop] at hd
    refine ⟨u.take k, x, by simp [len], ?_⟩
    have := List.take_append_drop k u
    rw [hdrop, hd] at this
    exact this.symm

theorem subtle_mono {κ : Cardinal.{u}} {N : ℕ} (h : Subtle κ (N + 1)) :
    Subtle κ N := by
  refine ⟨h.regular, h.uncountable, fun C hC S => ?_⟩
  obtain ⟨u, inc, len, inC, hom⟩ := h.homogeneous C hC (fun s => S (s.take N))
  obtain ⟨w, top, hw_len, u_split⟩ := list_split_last u len
  have w_sub : w.Sublist u := by
    rw [u_split]
    exact List.sublist_append_left w [top]
  refine ⟨w, inc.sublist w_sub, hw_len, fun x hx => inC x (w_sub.subset hx), ?_⟩
  intro s t hs ht ls lt a b ha hb ab δ hδ
  have s_sub : (s ++ [top]).Sublist u := by
    rw [u_split]
    exact hs.append (List.Sublist.refl [top])
  have t_sub : (t ++ [top]).Sublist u := by
    rw [u_split]
    exact ht.append (List.Sublist.refl [top])
  cases N with
  | zero =>
    simp [List.eq_nil_of_length_eq_zero ls] at ha
  | succ M =>
    have sne : s ≠ [] := by intro he; simp [he] at ls
    have tne : t ≠ [] := by intro he; simp [he] at lt
    have res := hom (s ++ [top]) (t ++ [top]) s_sub t_sub
      (by simp [ls]) (by simp [lt]) a b
      (by rwa [List.head?_append_of_ne_nil _ sne])
      (by rwa [List.head?_append_of_ne_nil _ tne])
      ab δ hδ
    have ht1 : (s ++ [top]).take (M + 1) = s := by
      rw [List.take_append_of_le_length (le_of_eq ls.symm), ← ls, List.take_length]
    have ht2 : (t ++ [top]).take (M + 1) = t := by
      rw [List.take_append_of_le_length (le_of_eq lt.symm), ← lt, List.take_length]
    rw [ht1, ht2] at res
    exact res

/-! ## Club helpers on `Pt κ` -/

theorem isClub_inter {κ : Cardinal.{u}} (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    {C D : Set (Pt κ)} (hC : IsClub C) (hD : IsClub D) : IsClub (C ∩ D) := by
  constructor
  · intro d hd ne dir b lub
    exact ⟨hC.dirSupClosed (fun x hx => (hd hx).1) ne dir lub,
      hD.dirSupClosed (fun x hx => (hd hx).2) ne dir lub⟩
  · intro a
    have stepC (x : Pt κ) : ∃ y : Pt κ, x < y ∧ y ∈ C := by
      obtain ⟨b, hb⟩ := above reg unc x
      obtain ⟨y, yC, by'⟩ := hC.isCofinal b
      exact ⟨y, hb.trans_le by', yC⟩
    have stepD (x : Pt κ) : ∃ y : Pt κ, x < y ∧ y ∈ D := by
      obtain ⟨b, hb⟩ := above reg unc x
      obtain ⟨y, yD, by'⟩ := hD.isCofinal b
      exact ⟨y, hb.trans_le by', yD⟩
    choose nextC ltC memC using stepC
    choose nextD ltD memD using stepD
    let s : ℕ → Pt κ := fun n => Nat.rec a (fun k x => if k % 2 = 0 then nextC x else nextD x) n
    have s_lt (n : ℕ) : s n < s (n + 1) := by
      change s n < if n % 2 = 0 then nextC (s n) else nextD (s n)
      split_ifs <;> [exact ltC _; exact ltD _]
    have s_mono : StrictMono s := strictMono_nat_of_lt_succ s_lt
    have s_even (k : ℕ) : s (2 * k + 1) ∈ C := by
      change (if (2 * k) % 2 = 0 then nextC (s (2 * k)) else nextD (s (2 * k))) ∈ C
      simp [memC]
    have s_odd (k : ℕ) : s (2 * k + 2) ∈ D := by
      change (if (2 * k + 1) % 2 = 0 then nextC (s (2 * k + 1)) else nextD (s (2 * k + 1))) ∈ D
      simp [memD]
    have ne : {b : Pt κ | ∀ n, s n < b}.Nonempty := bounded_nat reg unc s
    let m := wellFounded_lt.min _ ne
    have hm : ∀ n, s n < m := wellFounded_lt.min_mem _ ne
    have is_lub (f : ℕ → Pt κ) (hf : ∀ n, ∃ j, n < j ∧ f n = s j) :
        IsLUB (Set.range f) m := by
      constructor
      · rintro _ ⟨n, rfl⟩
        obtain ⟨j, _, hj⟩ := hf n
        rw [hj]
        exact (hm j).le
      · intro b hb
        by_contra! mb
        have all_lt : ∀ n, s n < b := by
          intro n
          obtain ⟨j, hnj, hj⟩ := hf n
          exact (s_mono hnj).trans_le (hj ▸ hb ⟨n, rfl⟩)
        exact wellFounded_lt.not_lt_min {b : Pt κ | ∀ n, s n < b} all_lt mb
    have dir_of (f : ℕ → Pt κ) (hfm : Monotone f) : DirectedOn (· ≤ ·) (Set.range f) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨f (max i j), ⟨max i j, rfl⟩, hfm (le_max_left i j), hfm (le_max_right i j)⟩
    refine ⟨m, ⟨?_, ?_⟩, (hm 0).le⟩
    · exact hC.dirSupClosed (by rintro _ ⟨k, rfl⟩; exact s_even k)
        (Set.range_nonempty _)
        (dir_of (fun k => s (2 * k + 1)) (fun i j hij => s_mono.monotone (show 2 * i + 1 ≤ 2 * j + 1 by omega)))
        (is_lub (fun k => s (2 * k + 1)) (fun n => ⟨2 * n + 1, by omega, rfl⟩))
    · exact hD.dirSupClosed (by rintro _ ⟨k, rfl⟩; exact s_odd k)
        (Set.range_nonempty _)
        (dir_of (fun k => s (2 * k + 2)) (fun i j hij => s_mono.monotone (show 2 * i + 2 ≤ 2 * j + 2 by omega)))
        (is_lub (fun k => s (2 * k + 2)) (fun n => ⟨2 * n + 2, by omega, rfl⟩))

theorem isClub_gt_omega {κ : Cardinal.{u}} (reg : κ.IsRegular) (unc : ℵ₀ < κ) :
    IsClub {α : Pt κ | Ordinal.omega0 < α.val} := by
  constructor
  · intro d hd ne _ b lub
    obtain ⟨t, ht⟩ := ne
    change Ordinal.omega0 < b.val
    have ht' : Ordinal.omega0 < t.val := hd ht
    exact ht'.trans_le (lub.1 ht)
  · intro a
    have hω : Ordinal.omega0 < κ.ord := by
      have : (ℵ₀ : Cardinal.{u}).ord < κ.ord := ord_lt_ord.mpr unc
      simpa [Cardinal.ord_aleph0] using this
    obtain ⟨b, hb⟩ := above reg unc (max a ⟨Ordinal.omega0, hω⟩)
    exact ⟨b, (le_max_right _ _).trans_lt hb, ((le_max_left _ _).trans_lt hb).le⟩

theorem isClub_isSuccLimit {κ : Cardinal.{u}} (reg : κ.IsRegular) (unc : ℵ₀ < κ) :
    IsClub {α : Pt κ | Order.IsSuccLimit α.val} := by
  constructor
  · intro d hd ne _ b lub
    change Order.IsSuccLimit b.val
    refine ⟨?_, ?_⟩
    · intro hmin
      obtain ⟨t, ht⟩ := ne
      have htb : t.val = b.val := le_antisymm (lub.1 ht) (hmin (lub.1 ht))
      exact (hd ht).not_isMin (htb.symm ▸ hmin)
    · intro c hc
      have hcb : (⟨c, hc.lt.trans b.prop⟩ : Pt κ) < b := hc.lt
      obtain ⟨t, ht, ct⟩ := (lt_isLUB_iff lub).mp hcb
      have htb : t.val < b.val := lt_of_le_of_ne (lub.1 ht) (fun heq =>
        (hd ht).isSuccPrelimit c (heq.symm ▸ hc))
      have hle : b.val ≤ t.val := hc.ge_of_gt ct
      exact htb.not_ge hle
  · intro a
    have step (x : Pt κ) : ∃ y : Pt κ, x < y := above reg unc x
    choose nx up using step
    let s : ℕ → Pt κ := fun n => nx^[n] a
    have s_lt (n : ℕ) : s n < s (n + 1) := by
      change nx^[n] a < nx^[n + 1] a
      rw [Function.iterate_succ_apply']
      exact up _
    have ne : {b : Pt κ | ∀ n, s n < b}.Nonempty := bounded_nat reg unc s
    let m := wellFounded_lt.min _ ne
    have hm : ∀ n, s n < m := wellFounded_lt.min_mem _ ne
    refine ⟨m, ?_, (hm 0).le⟩
    refine ⟨fun hmin => (hm 0).not_ge (hmin (hm 0).le), fun c hc => ?_⟩
    have cm : (⟨c, hc.lt.trans m.prop⟩ : Pt κ) < m := hc.lt
    have : ∃ n, (⟨c, hc.lt.trans m.prop⟩ : Pt κ) < s n := by
      by_contra! no
      have all : ∀ n, s n < (⟨c, hc.lt.trans m.prop⟩ : Pt κ) :=
        fun n => (s_lt n).trans_le (no (n + 1))
      exact wellFounded_lt.not_lt_min {b : Pt κ | ∀ n, s n < b} all cm
    obtain ⟨n, hcn⟩ := this
    exact (hm n).not_ge (hc.ge_of_gt hcn)

/-! ## Regular cardinals are stationary below a `1`-shift-subtle cardinal -/

/-- Cofinality of an ordinal as a `Cardinal.{u}`. -/
noncomputable abbrev ocof (α : Ordinal.{u}) : Cardinal.{u} := Ordinal.cof α

/-- If `α` is an uncountable limit ordinal with `(ocof α).ord = α`, then
`α.card` is regular, uncountable, and `α.card.ord = α`. -/
theorem card_isRegular_of_cof_ord_eq {α : Ordinal.{u}} (hω : Ordinal.omega0 < α)
    (hcof : (ocof α).ord = α) :
    α.card.ord = α ∧ α.card.IsRegular ∧ ℵ₀ < α.card := by
  have hle1 : α.card.ord ≤ α := Cardinal.ord_card_le α
  have hle2 : α ≤ α.card.ord := by
    have h1 : (ocof α).ord ≤ α.card.ord :=
      Cardinal.ord_le_ord.mpr (Ordinal.cof_le_card α)
    rwa [hcof] at h1
  have hord : α.card.ord = α := le_antisymm hle1 hle2
  have hunc : ℵ₀ < α.card := by
    have : (ℵ₀ : Cardinal.{u}).ord < α.card.ord := by
      rw [hord]
      simpa [Cardinal.ord_aleph0] using hω
    exact ord_lt_ord.mp this
  have hreg : α.card.IsRegular := by
    refine ⟨hunc.le, ?_⟩
    have hc : ocof α = α.card := by
      have := congrArg Ordinal.card hcof
      simpa using this
    change ocof α.card.ord ≥ α.card
    rw [hord, hc]
  exact ⟨hord, hreg, hunc⟩

/-- A singular limit ordinal `α` admits a strictly increasing continuous cofinal map
from `Set.Iio (ocof α).ord` into `Set.Iio α`. -/
structure SingularClub (α : Ordinal.{u}) where
  h : Ordinal.{u} → Ordinal.{u}
  lt_alpha : ∀ ξ < (ocof α).ord, h ξ < α
  strictMono : ∀ ξ η, ξ < η → η < (ocof α).ord → h ξ < h η
  cofinal : ∀ x < α, ∃ ξ < (ocof α).ord, x < h ξ
  cont : ∀ ξ < (ocof α).ord, Order.IsSuccLimit ξ →
    IsLUB (h '' Set.Iio ξ) (h ξ)

/-- The range of a `SingularClub` below `α`. -/
def SingularClub.set {α : Ordinal.{u}} (d : SingularClub α) : Set Ordinal.{u} :=
  d.h '' Set.Iio (ocof α).ord

theorem SingularClub.mem_of_unbounded {α β : Ordinal.{u}} (d : SingularClub β)
    (h0 : 0 < α) (hαβ : α < β) (unb : ∀ x < α, ∃ y ∈ d.set, x < y ∧ y < α) :
    α ∈ d.set := by
  by_contra hnot
  have ne : {ξ : Ordinal.{u} | ξ < (ocof β).ord ∧ α ≤ d.h ξ}.Nonempty := by
    obtain ⟨ξ, hξ, hαξ⟩ := d.cofinal α hαβ
    exact ⟨ξ, hξ, hαξ.le⟩
  let ξ₀ := wellFounded_lt.min _ ne
  have hξ₀ : ξ₀ < (ocof β).ord ∧ α ≤ d.h ξ₀ := wellFounded_lt.min_mem _ ne
  have hgt : α < d.h ξ₀ := lt_of_le_of_ne hξ₀.2 (fun heq => hnot ⟨ξ₀, hξ₀.1, heq.symm⟩)
  have hbefore : ∀ η < ξ₀, d.h η < α := by
    intro η hη
    by_contra! hle
    exact wellFounded_lt.not_lt_min {ξ : Ordinal.{u} | ξ < (ocof β).ord ∧ α ≤ d.h ξ}
      ⟨hη.trans hξ₀.1, hle⟩ hη
  by_cases hlim : Order.IsSuccLimit ξ₀
  · have hlub := d.cont ξ₀ hξ₀.1 hlim
    have hupper : ∀ z ∈ d.h '' Set.Iio ξ₀, z ≤ α := by
      rintro _ ⟨η, hη, rfl⟩
      exact (hbefore η hη).le
    exact hgt.not_ge (hlub.2 hupper)
  · by_cases hzero : ξ₀ = 0
    · obtain ⟨y, ⟨η, hη, rfl⟩, _, hy2⟩ := unb 0 h0
      have hge : d.h ξ₀ ≤ d.h η := by
        rw [hzero]
        rcases (bot_le : (0 : Ordinal.{u}) ≤ η).eq_or_lt with he | hlt
        · rw [show (0 : Ordinal.{u}) = η from he]
        · exact (d.strictMono 0 η hlt hη).le
      exact hgt.not_ge (hge.trans hy2.le)
    · have hcov : ∃ η, η ⋖ ξ₀ := by
        have hnotpre : ¬ Order.IsSuccPrelimit ξ₀ := fun hp =>
          hlim ⟨by
            intro hmin
            exact hzero (le_antisymm (hmin (bot_le : (0 : Ordinal.{u}) ≤ ξ₀)) bot_le), hp⟩
        simpa [Order.IsSuccPrelimit] using hnotpre
      obtain ⟨η, hcov⟩ := hcov
      have hηlt : η < ξ₀ := hcov.lt
      obtain ⟨y, ⟨ζ, hζ, rfl⟩, hy1, hy2⟩ := unb (d.h η) (hbefore η hηlt)
      have hζlt : ζ < ξ₀ := by
        by_contra! hge
        have : α ≤ d.h ζ := by
          rcases hge.eq_or_lt with rfl | hlt
          · exact hξ₀.2
          · exact hξ₀.2.trans (d.strictMono ξ₀ ζ hlt hζ).le
        exact hy2.not_ge this
      have hζle : ζ ≤ η := by
        by_contra! hgt'
        exact hcov.2 hgt' hζlt
      rcases hζle.eq_or_lt with rfl | hlt
      · exact hy1.false
      · exact lt_asymm hy1 (d.strictMono ζ η hlt (hηlt.trans hξ₀.1))

theorem SingularClub.no_initial_segment {α β : Ordinal.{u}} (dα : SingularClub α)
    (dβ : SingularClub β) (h0 : 0 < α) (hαβ : α < β) (hcof : ocof α = ocof β)
    (hinter : ∀ x < α, x ∈ dα.set ↔ x ∈ dβ.set) : False := by
  have unb : ∀ x < α, ∃ y ∈ dβ.set, x < y ∧ y < α := by
    intro x hx
    obtain ⟨ξ, hξ, hxξ⟩ := dα.cofinal x hx
    exact ⟨dα.h ξ, (hinter _ (dα.lt_alpha ξ hξ)).mp ⟨ξ, hξ, rfl⟩, hxξ, dα.lt_alpha ξ hξ⟩
  obtain ⟨ξ₀, hξ₀, heq⟩ := dβ.mem_of_unbounded h0 hαβ unb
  have hsub : ∀ ξ < (ocof α).ord, ∃ η < ξ₀, dα.h ξ = dβ.h η := by
    intro ξ hξ
    have hltα : dα.h ξ < α := dα.lt_alpha ξ hξ
    obtain ⟨η, hη, hηeq⟩ := (hinter _ hltα).mp ⟨ξ, hξ, rfl⟩
    refine ⟨η, ?_, hηeq.symm⟩
    by_contra! hge
    have : α ≤ dβ.h η := by
      rw [← heq]
      rcases hge.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (dβ.strictMono ξ₀ η hlt hη).le
    exact (hηeq ▸ hltα).not_ge this
  -- A strictly increasing map `φ : Iio (ocof α).ord → Iio ξ₀` satisfies `ξ ≤ φ ξ` for all `ξ`,
  -- contradicting `φ ξ < ξ₀ < (ocof β).ord = (ocof α).ord` at `ξ = ξ₀`.
  have hle_φ : ∀ ξ (hξ : ξ < (ocof α).ord), ξ ≤ (hsub ξ hξ).choose := fun ξ =>
    (wellFounded_lt (α := Ordinal.{u})).induction
      (C := fun ξ => ∀ hξ : ξ < (ocof α).ord, ξ ≤ (hsub ξ hξ).choose) ξ fun ξ ih hξ => by
    by_contra! hlt
    have hlt_α : (hsub ξ hξ).choose < (ocof α).ord :=
      (hsub ξ hξ).choose_spec.1.trans (hcof ▸ hξ₀)
    have hle_prev : (hsub ξ hξ).choose ≤ (hsub _ hlt_α).choose := ih _ hlt hlt_α
    have h1 := (hsub ξ hξ).choose_spec.2
    have h2 := (hsub _ hlt_α).choose_spec.2
    have hlt_dα : dα.h (hsub ξ hξ).choose < dα.h ξ := dα.strictMono _ _ hlt hξ
    have hlt_dβ : dβ.h (hsub _ hlt_α).choose < dβ.h (hsub ξ hξ).choose := by
      rwa [← h2, ← h1]
    have hle_dβ : dβ.h (hsub ξ hξ).choose ≤ dβ.h (hsub _ hlt_α).choose := by
      rcases hle_prev.eq_or_lt with he | hlt'
      · exact (congrArg dβ.h he).le
      · exact (dβ.strictMono _ _ hlt' ((hsub _ hlt_α).choose_spec.1.trans hξ₀)).le
    exact hlt_dβ.not_ge hle_dβ
  have hξ₀_lt : ξ₀ < (ocof α).ord := hcof ▸ hξ₀
  have h1 := hle_φ ξ₀ hξ₀_lt
  have h2 := (hsub ξ₀ hξ₀_lt).choose_spec.1
  exact h2.not_ge h1

theorem exists_singularClub {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α)
    (_hsing : (ocof α).ord < α) : Nonempty (SingularClub α) := by
  let γ := (ocof α).ord
  haveI : Nonempty {s : Set (Set.Iio α) // IsCofinal s} :=
    ⟨⟨Set.univ, fun x => ⟨x, trivial, le_rfl⟩⟩⟩
  obtain ⟨⟨S, hScof⟩, hScard⟩ :=
    ciInf_mem (fun s : {s : Set (Set.Iio α) // IsCofinal s} => #s.val)
  change #S = Order.cof (Set.Iio α) at hScard
  have hS_le : #S ≤ #(Set.Iio γ) := by
    rw [hScard, Ordinal.cof_Iio, Cardinal.mk_Iio_ordinal, card_ord]
    simp
  have hSne : S.Nonempty := by
    obtain ⟨y, hy, _⟩ := hScof ⟨0, hlim.pos⟩
    exact ⟨y, hy⟩
  haveI : Nonempty S := hSne.to_subtype
  have hsurj : ∃ f : Set.Iio γ → Ordinal.{u},
      (∀ ξ, f ξ < α) ∧ (∀ x < α, ∃ ξ, x ≤ f ξ) := by
    obtain ⟨i⟩ := (Cardinal.le_def S (Set.Iio γ)).mp hS_le
    let g : Set.Iio γ → S := Function.invFun i
    have hg : Function.Surjective g := fun y =>
      ⟨i y, Function.leftInverse_invFun i.injective y⟩
    refine ⟨fun ξ => (g ξ).val.val, fun ξ => (g ξ).val.prop, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hScof ⟨x, hx⟩
    obtain ⟨ξ, hξ⟩ := hg ⟨y, hy⟩
    exact ⟨ξ, by dsimp; rw [show (g ξ).val = y from congrArg Subtype.val hξ]; exact hxy⟩
  obtain ⟨f, hf_lt, hf_cof⟩ := hsurj
  have hγ_pos : (0 : Ordinal.{u}) < γ := by
    change 0 < (ocof α).ord
    apply ord_pos.mpr
    have : 0 < #S := pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero S)
    rw [hScard, Ordinal.cof_Iio, ← Ordinal.lift_cof] at this
    have : Cardinal.lift.{u+1, u} 0 < Cardinal.lift.{u+1, u} (ocof α) := by simpa using this
    exact Cardinal.lift_lt.mp this
  let h : Ordinal.{u} → Ordinal.{u} := fun ξ =>
    Ordinal.limitRecOn ξ
      (if h0 : 0 < γ then f ⟨0, h0⟩ else 0)
      (fun η prev => if hη : η < γ then max (Order.succ prev) (f ⟨η, hη⟩) else prev)
      (fun η _ ih => ⨆ (ζ : Set.Iio η), ih ζ.val ζ.prop)
  have h_zero : h 0 = f ⟨0, hγ_pos⟩ := by simp [h, hγ_pos]
  have h_succ (η : Ordinal.{u}) (hη : η < γ) :
      h (Order.succ η) = max (Order.succ (h η)) (f ⟨η, hη⟩) := by
    simp [h, hη]
  have h_lim (η : Ordinal.{u}) (hl : Order.IsSuccLimit η) :
      h η = ⨆ (ζ : Set.Iio η), h ζ.val := by
    simp [h, Ordinal.limitRecOn_limit _ _ _ _ hl]
  have h_lt : ∀ ξ, ξ < γ → h ξ < α := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [h_zero]
      exact hf_lt ⟨0, hγ_pos⟩
    | add_one η ih =>
      intro hη
      have hη' : η < γ := (Order.lt_succ η).trans hη
      change h (Order.succ η) < α
      rw [h_succ η hη']
      exact max_lt (hlim.succ_lt (ih hη')) (hf_lt ⟨η, hη'⟩)
    | limit η hl ih =>
      intro hη
      rw [h_lim η hl]
      have hsmall : #(Set.Iio η) < Cardinal.lift.{u+1} (ocof α) := by
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
        exact lt_ord.mp hη
      have hbnd : ¬ IsCofinal (Set.range (fun ζ : Set.Iio η =>
          (⟨h ζ.val, ih ζ.val ζ.prop (ζ.prop.trans hη)⟩ : Set.Iio α))) := by
        intro hc
        have hle := (Order.cof_le hc).trans Cardinal.mk_range_le
        rw [Ordinal.cof_Iio, ← Ordinal.lift_cof] at hle
        exact hsmall.not_ge hle
      haveI : Nonempty (Set.Iio η) := ⟨⟨0, hl.pos⟩⟩
      obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hbnd
      exact lt_of_le_of_lt (ciSup_le (fun ζ => (hb _ ⟨ζ, rfl⟩).le)) b.prop
  have h_mono : ∀ ξ η, ξ < η → η < γ → h ξ < h η := by
    intro ξ η hlt hη
    induction η using Ordinal.limitRecOn with
    | zero => exact (hlt.not_ge bot_le).elim
    | add_one ζ ih =>
      have hζlt : ζ < γ := (Order.lt_succ ζ).trans hη
      change h ξ < h (Order.succ ζ)
      rw [h_succ ζ hζlt]
      have hle : h ξ ≤ h ζ := by
        rcases (Order.lt_succ_iff.mp hlt).eq_or_lt with rfl | hlt'
        · exact le_rfl
        · exact (ih hlt' hζlt).le
      exact (hle.trans_lt (Order.lt_succ (h ζ))).trans_le (le_max_left _ _)
    | limit ζ hl ih =>
      rw [h_lim ζ hl]
      have hsucc : Order.succ ξ < ζ := hl.succ_lt hlt
      have hlt1 : h ξ < h (Order.succ ξ) := by
        rw [h_succ ξ ((Order.lt_succ ξ).trans (hsucc.trans hη))]
        exact (Order.lt_succ (h ξ)).trans_le (le_max_left _ _)
      have hbdd : BddAbove (Set.range fun z : Set.Iio ζ => h z.val) :=
        ⟨α, by rintro _ ⟨z, rfl⟩; exact (h_lt z.val (z.prop.trans hη)).le⟩
      exact hlt1.trans_le (le_ciSup hbdd ⟨Order.succ ξ, hsucc⟩)
  refine ⟨⟨h, h_lt, h_mono, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨ξ, hξ⟩ := hf_cof x hx
    have h1_lt : 1 < ocof α := by
      by_contra! hle
      have hsub : S.Subsingleton := by
        rw [← Cardinal.mk_le_one_iff_set_subsingleton, hScard, Ordinal.cof_Iio,
            ← Ordinal.lift_cof]
        exact (Cardinal.lift_le.mpr hle).trans_eq (by simp)
      obtain ⟨y, hy, _⟩ := hScof ⟨0, hlim.pos⟩
      obtain ⟨z, hz, hzy⟩ := hScof ⟨Order.succ y.val, hlim.succ_lt y.prop⟩
      have heq : z = y := hsub hz hy
      exact (Order.lt_succ y.val).not_ge (heq ▸ hzy)
    have hγ_lim : Order.IsSuccLimit γ :=
      Cardinal.isSuccLimit_ord (Ordinal.aleph0_le_cof_iff.mpr h1_lt)
    have hsucc : Order.succ ξ.val < γ := hγ_lim.succ_lt ξ.prop
    have hfh : f ξ ≤ h (Order.succ ξ.val) := by
      rw [h_succ ξ.val ξ.prop]
      exact le_max_right _ _
    have hsucc2 : Order.succ (Order.succ ξ.val) < γ := hγ_lim.succ_lt hsucc
    exact ⟨Order.succ (Order.succ ξ.val), hsucc2,
      hξ.trans_lt (hfh.trans_lt (h_mono _ _ (Order.lt_succ _) hsucc2))⟩
  · intro ξ hξ hl
    rw [h_lim ξ hl]
    haveI : Nonempty (Set.Iio ξ) := ⟨⟨0, hl.pos⟩⟩
    have hbdd : BddAbove (Set.range fun z : Set.Iio ξ => h z.val) :=
      ⟨α, by rintro _ ⟨z, rfl⟩; exact (h_lt z.val (z.prop.trans hξ)).le⟩
    have : h '' Set.Iio ξ = Set.range fun z : Set.Iio ξ => h z.val := by
      ext y; simp
    rw [this]
    exact isLUB_ciSup hbdd

/-- Every `1`-shift-subtle cardinal has a stationary set of uncountable regular cardinals
(represented as ordinals `α` with `α.card.ord = α`, `α.card.IsRegular`, `ℵ₀ < α.card`). -/
theorem stationary_regular_of_shiftSubtle {κ : Cardinal.{u}} (hs : ShiftSubtle κ 1) :
    IsStationary (κ := κ) {α : Pt κ |
      α.val.card.ord = α.val ∧ α.val.card.IsRegular ∧ ℵ₀ < α.val.card} := by
  intro C hC
  by_contra hne
  have hno : ∀ α ∈ C, ¬ (α.val.card.ord = α.val ∧ α.val.card.IsRegular ∧ ℵ₀ < α.val.card) := by
    intro α hα h
    exact hne ⟨α, h, hα⟩
  obtain ⟨e, inj⟩ := exists_code hs.regular
  let C' : Set (Pt κ) :=
    C ∩ {α : Pt κ | Ordinal.omega0 < α.val} ∩
      {α : Pt κ | Order.IsSuccLimit α.val} ∩ closedUnder e
  have hC' : IsClub C' :=
    isClub_inter hs.regular hs.uncountable
      (isClub_inter hs.regular hs.uncountable
        (isClub_inter hs.regular hs.uncountable hC (isClub_gt_omega hs.regular hs.uncountable))
        (isClub_isSuccLimit hs.regular hs.uncountable))
      (closedUnder_club hs.regular hs.uncountable e)
  have singClub (α : Pt κ) (hα : α ∈ C') : SingularClub α.val := by
    have hαC : α ∈ C := hα.1.1.1
    have hω : Ordinal.omega0 < α.val := hα.1.1.2
    have hlim : Order.IsSuccLimit α.val := hα.1.2
    have hlt : (ocof α.val).ord < α.val := by
      have hle : (ocof α.val).ord ≤ α.val := Ordinal.ord_cof_le α.val
      rcases hle.eq_or_lt with heq | hlt
      · exact (hno α hαC (card_isRegular_of_cof_ord_eq hω heq)).elim
      · exact hlt
    exact (exists_singularClub hlim hlt).some
  classical
  let S : List (Pt κ) → Set (Pt κ) := fun s =>
    match s with
    | [α] =>
      if hα : α ∈ C' then
        let d := singClub α hα
        {e ([⟨(ocof α.val).ord, (Ordinal.ord_cof_le α.val).trans_lt α.prop⟩], 0)} ∪
          {δ : Pt κ | ∃ x : Pt κ, x.val < α.val ∧ x.val ∈ d.set ∧ δ = e ([x], 1)}
      else ∅
    | _ => ∅
  obtain ⟨u, inc, len, inC', hom⟩ := hs.homogeneous C' hC' S
  match u, inc, len, inC', hom with
  | [α, β], inc, _, inC', hom =>
    have hαβ : α < β := (List.pairwise_cons.mp inc).1 β (by simp)
    have hα : α ∈ C' := inC' α (by simp)
    have hβ : β ∈ C' := inC' β (by simp)
    have hα_cl : α ∈ closedUnder e := hα.2
    have hαω : Ordinal.omega0 < α.val := hα.1.1.2
    have hαlim : Order.IsSuccLimit α.val := hα.1.2
    have hcofα_lt : (ocof α.val).ord < α.val := by
      have hle : (ocof α.val).ord ≤ α.val := Ordinal.ord_cof_le α.val
      rcases hle.eq_or_lt with heq | hlt
      · exact (hno α hα.1.1.1 (card_isRegular_of_cof_ord_eq hαω heq)).elim
      · exact hlt
    let cα : Pt κ := ⟨(ocof α.val).ord, hcofα_lt.trans α.prop⟩
    have hcα_lt : cα < α := hcofα_lt
    have he_cα : e ([cα], 0) < α := hα_cl [cα] 0 (by simpa using hcα_lt)
    have mem_cα : e ([cα], 0) ∈ S [α] := by
      dsimp only [S]
      rw [dif_pos hα]
      exact Or.inl rfl
    have mem_cβ : e ([cα], 0) ∈ S [β] := (hom α β rfl rfl hαβ.le _ he_cα).mp mem_cα
    dsimp only [S] at mem_cβ
    rw [dif_pos hβ] at mem_cβ
    have hcof_eq : ocof α.val = ocof β.val := by
      rcases mem_cβ with heq | ⟨x, _, _, heq⟩
      · have h1 := congrArg Prod.fst (inj heq)
        have hval := congrArg Subtype.val (List.cons.inj h1).1
        exact Cardinal.ord_injective hval
      · have := congrArg Prod.snd (inj heq)
        omega
    let dα := singClub α hα
    let dβ := singClub β hβ
    have hinter : ∀ x < α.val, x ∈ dα.set ↔ x ∈ dβ.set := by
      intro x hx
      let xp : Pt κ := ⟨x, hx.trans α.prop⟩
      have he_xp : e ([xp], 1) < α := hα_cl [xp] 1 (by
        intro y hy; simp only [List.mem_singleton] at hy; exact hy ▸ Subtype.mk_lt_mk.mpr hx)
      constructor
      · intro hxd
        have hm : e ([xp], 1) ∈ S [α] := by
          dsimp only [S]
          rw [dif_pos hα]
          exact Or.inr ⟨xp, hx, hxd, rfl⟩
        have hm' : e ([xp], 1) ∈ S [β] := (hom α β rfl rfl hαβ.le _ he_xp).mp hm
        dsimp only [S] at hm'
        rw [dif_pos hβ] at hm'
        rcases hm' with heq | ⟨y, _, hyd, heq⟩
        · have := congrArg Prod.snd (inj heq); omega
        · have hxy : xp = y := (List.cons.inj (congrArg Prod.fst (inj heq))).1
          exact (show y.val = x by rw [← hxy]) ▸ hyd
      · intro hxd
        have hm' : e ([xp], 1) ∈ S [β] := by
          dsimp only [S]
          rw [dif_pos hβ]
          exact Or.inr ⟨xp, hx.trans hαβ, hxd, rfl⟩
        have hm : e ([xp], 1) ∈ S [α] := (hom α β rfl rfl hαβ.le _ he_xp).mpr hm'
        dsimp only [S] at hm
        rw [dif_pos hα] at hm
        rcases hm with heq | ⟨y, _, hyd, heq⟩
        · have := congrArg Prod.snd (inj heq); omega
        · have hxy : xp = y := (List.cons.inj (congrArg Prod.fst (inj heq))).1
          exact (show y.val = x by rw [← hxy]) ▸ hyd
    exact dα.no_initial_segment dβ hαlim.pos hαβ hcof_eq hinter

/-! ## Baumgartner's theorem: `2`-subtle ⇒ stationary set of `1`-ineffable cardinals -/

/-- Lift a subset of `Pt κ` below `α` into `Set (Pt α.val.card)` when `α.val.card.ord = α.val`. -/
private def restrictTo {κ : Cardinal.{u}} {α : Pt κ} (hord : α.val.card.ord = α.val)
    (A : Set (Pt κ)) : Set (Pt α.val.card) :=
  {x | (⟨x.val, by
      have hx : x.val < α.val.card.ord := x.prop
      rw [hord] at hx
      exact hx.trans α.prop⟩ : Pt κ) ∈ A}

/-- Embed a subset of `Pt α.val.card` into `Set (Pt κ)` below `α`. -/
private def liftFrom {κ : Cardinal.{u}} {α : Pt κ} (hord : α.val.card.ord = α.val)
    (A : Set (Pt α.val.card)) : Set (Pt κ) :=
  {δ | ∃ hδ : δ.val < α.val,
    (⟨δ.val, show δ.val < α.val.card.ord by rwa [hord]⟩ : Pt α.val.card) ∈ A}

/-- Cast an ordinal `< α` into `Pt α.val.card` using `α.val.card.ord = α.val`. -/
private def toPt {κ : Cardinal.{u}} {α : Pt κ} (hord : α.val.card.ord = α.val)
    {x : Ordinal.{u}} (hx : x < α.val) : Pt α.val.card :=
  ⟨x, show x < α.val.card.ord by rwa [hord]⟩

/-- A club in `Pt α.val.card` viewed as a subset of `Pt κ` is unbounded in `α` and closed below `α`. -/
private theorem club_mem_of_inter {κ : Cardinal.{u}} {α β : Pt κ}
    (hordα : α.val.card.ord = α.val) (hordβ : β.val.card.ord = β.val)
    (hαβ : α < β) (hαlim : Order.IsSuccLimit α.val)
    {Dα : Set (Pt α.val.card)} {Dβ : Set (Pt β.val.card)}
    (hDα : IsClub Dα) (hDβ : IsClub Dβ)
    (hinter : ∀ δ < α, δ ∈ liftFrom hordα Dα ↔ δ ∈ liftFrom hordβ Dβ) :
    toPt hordβ hαβ ∈ Dβ := by
  let αβ : Pt β.val.card := toPt hordβ hαβ
  let d : Set (Pt β.val.card) := Dβ ∩ Set.Iio αβ
  have hne : d.Nonempty := by
    obtain ⟨y, hyD, _⟩ := hDα.isCofinal (toPt hordα hαlim.pos)
    have hltα : y.val < α.val := by
      have hy : y.val < α.val.card.ord := y.prop
      rwa [hordα] at hy
    let yp : Pt κ := ⟨y.val, hltα.trans α.prop⟩
    have hm : yp ∈ liftFrom hordα Dα := ⟨hltα, hyD⟩
    have hm' := (hinter yp hltα).mp hm
    exact ⟨toPt hordβ (hltα.trans hαβ), hm'.2, hltα⟩
  have hdir : DirectedOn (· ≤ ·) d := fun x hx y hy =>
    ⟨max x y, ⟨by rcases max_choice x y with h | h <;> rw [h] <;> [exact hx.1; exact hy.1],
      show max x y < αβ from max_lt hx.2 hy.2⟩, le_max_left _ _, le_max_right _ _⟩
  have hlub : IsLUB d αβ := by
    constructor
    · intro x hx; exact hx.2.le
    · intro b hb
      by_contra! hlt
      have hbα : b.val < α.val := hlt
      have hsuc : Order.succ b.val < α.val := hαlim.succ_lt hbα
      obtain ⟨y, hyD, hby⟩ := hDα.isCofinal (toPt hordα hsuc)
      have hyα : y.val < α.val := by
        have hy : y.val < α.val.card.ord := y.prop
        rwa [hordα] at hy
      let yp : Pt κ := ⟨y.val, hyα.trans α.prop⟩
      have hm : yp ∈ liftFrom hordα Dα := ⟨hyα, hyD⟩
      have hm' := (hinter yp hyα).mp hm
      let yβ : Pt β.val.card := toPt hordβ (hyα.trans hαβ)
      have hle : yβ ≤ b := hb ⟨hm'.2, hyα⟩
      have hlt_by : b.val < yβ.val := (Order.lt_succ b.val).trans_le hby
      exact hlt_by.not_ge hle
  exact hDβ.dirSupClosed (fun x hx => hx.1) hne hdir hlub

/-- **Baumgartner's theorem (for `N = 1`):** Every `2`-shift-subtle cardinal has a
stationary set of `1`-ineffable (ordinary ineffable) cardinals below it. -/
theorem stationary_ineffable1_of_shiftSubtle2 {κ : Cardinal.{u}} (hs : ShiftSubtle κ 2) :
    IsStationary (κ := κ) {α : Pt κ |
      α.val.card.ord = α.val ∧ Ineffable α.val.card 1} := by
  intro C hC
  by_contra hne
  have hno : ∀ α ∈ C, α.val.card.ord = α.val → ¬ Ineffable α.val.card 1 := by
    intro α hα hord hI
    exact hne ⟨α, ⟨hord, hI⟩, hα⟩
  obtain ⟨e, inj⟩ := exists_code hs.regular
  let C' : Set (Pt κ) :=
    C ∩ {α : Pt κ | Ordinal.omega0 < α.val} ∩
      {α : Pt κ | Order.IsSuccLimit α.val} ∩ closedUnder e
  have hC' : IsClub C' :=
    isClub_inter hs.regular hs.uncountable
      (isClub_inter hs.regular hs.uncountable
        (isClub_inter hs.regular hs.uncountable hC (isClub_gt_omega hs.regular hs.uncountable))
        (isClub_isSuccLimit hs.regular hs.uncountable))
      (closedUnder_club hs.regular hs.uncountable e)
  have bad_of_reg (α : Pt κ) (hα : α ∈ C') (hreg : (ocof α.val).ord = α.val) :
      ∃ f : List (Pt α.val.card) → Set (Pt α.val.card),
        ∀ A : Set (Pt α.val.card), ∃ D : Set (Pt α.val.card),
          IsClub D ∧ ∀ x : Pt α.val.card, x ∈ D →
            ∃ δ : Pt α.val.card, δ < x ∧ ¬ (δ ∈ f [x] ↔ δ ∈ A) := by
    have ⟨hord, hcard_reg, hcard_unc⟩ := card_isRegular_of_cof_ord_eq hα.1.1.2 hreg
    have hnotI := hno α hα.1.1.1 hord
    have hbad : ∃ f : List (Pt α.val.card) → Set (Pt α.val.card),
        ∀ H : Set (Pt α.val.card),
          (∀ s t : List (Pt α.val.card), s.Pairwise (· < ·) → t.Pairwise (· < ·) →
            s.length = 1 → t.length = 1 → (∀ x ∈ s, x ∈ H) → (∀ x ∈ t, x ∈ H) →
            ∀ a b, s.head? = some a → t.head? = some b → a ≤ b →
              ∀ δ < a, (δ ∈ f s ↔ δ ∈ f t)) →
          ∃ D : Set (Pt α.val.card), IsClub D ∧ ∀ x ∈ H, x ∉ D := by
      by_contra hall
      push Not at hall
      apply hnotI
      refine ⟨hcard_reg, hcard_unc, fun f => ?_⟩
      obtain ⟨H, hhom, hstat⟩ := hall f
      exact ⟨H, fun D hD => hstat D hD, hhom⟩
    obtain ⟨f, hf⟩ := hbad
    refine ⟨f, fun A => ?_⟩
    let H : Set (Pt α.val.card) := {x | ∀ δ < x, δ ∈ f [x] ↔ δ ∈ A}
    have hhomH : ∀ s t : List (Pt α.val.card), s.Pairwise (· < ·) → t.Pairwise (· < ·) →
        s.length = 1 → t.length = 1 → (∀ x ∈ s, x ∈ H) → (∀ x ∈ t, x ∈ H) →
        ∀ a b, s.head? = some a → t.head? = some b → a ≤ b →
          ∀ δ < a, (δ ∈ f s ↔ δ ∈ f t) := by
      intro s t _ _ ls lt sH tH a b ha hb ab δ hδ
      match s, t, ls, lt, ha, hb with
      | [x], [y], _, _, rfl, rfl =>
        have hx := sH x (by simp) δ hδ
        have hy := tH y (by simp) δ (hδ.trans_le ab)
        exact hx.trans hy.symm
    obtain ⟨D, hD, hdisj⟩ := hf H hhomH
    refine ⟨D, hD, fun x hxD => ?_⟩
    have hxnotH : x ∉ H := fun hxH => hdisj x hxH hxD
    simp only [H, Set.mem_setOf_eq, not_forall] at hxnotH
    obtain ⟨δ, hδ, hne⟩ := hxnotH
    exact ⟨δ, hδ, hne⟩
  have singClub (α : Pt κ) (hα : α ∈ C') (hsing : (ocof α.val).ord < α.val) :
      SingularClub α.val :=
    (exists_singularClub hα.1.2 hsing).some
  classical
  let S : List (Pt κ) → Set (Pt κ) := fun s =>
    match s with
    | [α, β] =>
      if hα : α ∈ C' then
        if hregα : (ocof α.val).ord = α.val then
          if hβ : β ∈ C' then
            if hregβ : (ocof β.val).ord = β.val then
              if hαβ : α < β then
                have hordα : α.val.card.ord = α.val := (card_isRegular_of_cof_ord_eq hα.1.1.2 hregα).1
                have hordβ : β.val.card.ord = β.val := (card_isRegular_of_cof_ord_eq hβ.1.1.2 hregβ).1
                let fβ := (bad_of_reg β hβ hregβ).choose
                let Fβα : Set (Pt κ) := liftFrom hordβ (fβ [toPt hordβ hαβ])
                let Aα : Set (Pt α.val.card) := restrictTo hordα Fβα
                let Dα : Set (Pt α.val.card) := ((bad_of_reg α hα hregα).choose_spec Aα).choose
                {e ([], 1)} ∪
                  {δ | ∃ x : Pt κ, x < α ∧ x ∈ liftFrom hordα Aα ∧ δ = e ([x], 3)} ∪
                  {δ | ∃ x : Pt κ, x < α ∧ x ∈ liftFrom hordα Dα ∧ δ = e ([x], 4)}
              else ∅
            else {e ([], 2)}
          else ∅
        else
          have hsing : (ocof α.val).ord < α.val :=
            lt_of_le_of_ne (Ordinal.ord_cof_le α.val) hregα
          let d := singClub α hα hsing
          {e ([], 0)} ∪
            {e ([⟨(ocof α.val).ord, hsing.trans α.prop⟩], 5)} ∪
            {δ | ∃ x : Pt κ, x.val < α.val ∧ x.val ∈ d.set ∧ δ = e ([x], 6)}
      else ∅
    | _ => ∅
  obtain ⟨u, inc, len, inC', hom⟩ := hs.homogeneous C' hC' S
  match u, inc, len, inC', hom with
  | [α, β, γ], inc, _, inC', hom =>
    have hαβ : α < β := (List.pairwise_cons.mp inc).1 β (by simp)
    have hβγ : β < γ := (List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).1 γ (by simp)
    have hα : α ∈ C' := inC' α (by simp)
    have hβ : β ∈ C' := inC' β (by simp)
    have hγ : γ ∈ C' := inC' γ (by simp)
    have hα_cl : α ∈ closedUnder e := hα.2
    have htag (n : ℕ) : e ([], n) < α := hα_cl [] n (by simp)
    have hhom := hom α β rfl rfl hαβ.le
    by_cases hregα : (ocof α.val).ord = α.val
    · by_cases hregβ : (ocof β.val).ord = β.val
      · by_cases hregγ : (ocof γ.val).ord = γ.val
        · have hordα : α.val.card.ord = α.val := (card_isRegular_of_cof_ord_eq hα.1.1.2 hregα).1
          have hordβ : β.val.card.ord = β.val := (card_isRegular_of_cof_ord_eq hβ.1.1.2 hregβ).1
          have hordγ : γ.val.card.ord = γ.val := (card_isRegular_of_cof_ord_eq hγ.1.1.2 hregγ).1
          let fβ := (bad_of_reg β hβ hregβ).choose
          let fγ := (bad_of_reg γ hγ hregγ).choose
          let Fβα : Set (Pt κ) := liftFrom hordβ (fβ [toPt hordβ hαβ])
          let Fγβ : Set (Pt κ) := liftFrom hordγ (fγ [toPt hordγ hβγ])
          let Aα : Set (Pt α.val.card) := restrictTo hordα Fβα
          let Aβ : Set (Pt β.val.card) := restrictTo hordβ Fγβ
          let Dα : Set (Pt α.val.card) := ((bad_of_reg α hα hregα).choose_spec Aα).choose
          let Dβ : Set (Pt β.val.card) := ((bad_of_reg β hβ hregβ).choose_spec Aβ).choose
          have hDα_spec := ((bad_of_reg α hα hregα).choose_spec Aα).choose_spec
          have hDβ_spec := ((bad_of_reg β hβ hregβ).choose_spec Aβ).choose_spec
          have hA_eq : ∀ δ : Pt α.val.card, δ ∈ Aα ↔
              toPt hordβ ((show δ.val < α.val by
                have h := δ.prop; change δ.val < α.val.card.ord at h; rwa [hordα] at h).trans hαβ) ∈ Aβ := by
            intro δ
            have hδα : δ.val < α.val := by
              have h := δ.prop; change δ.val < α.val.card.ord at h; rwa [hordα] at h
            let δp : Pt κ := ⟨δ.val, hδα.trans α.prop⟩
            have he3 : e ([δp], 3) < α := hα_cl [δp] 3 (by
              intro y hy; simp only [List.mem_singleton] at hy; exact hy ▸ Subtype.mk_lt_mk.mpr hδα)
            have iff_s := hhom _ he3
            change e ([δp], 3) ∈ S [α, β] ↔ e ([δp], 3) ∈ S [β, γ] at iff_s
            dsimp only [S] at iff_s
            rw [dif_pos hα, dif_pos hregα, dif_pos hβ, dif_pos hregβ, dif_pos hαβ,
                dif_pos hβ, dif_pos hregβ, dif_pos hγ, dif_pos hregγ, dif_pos hβγ] at iff_s
            constructor
            · intro hδA
              have hr := iff_s.mp (Or.inl (Or.inr ⟨δp, hδα, ⟨hδα, hδA⟩, rfl⟩))
              rcases hr with (heq | ⟨x, _, hxA, heq⟩) | ⟨x, _, _, heq⟩
              · have := congrArg Prod.snd (inj heq); omega
              · have hdx : δp = x := (List.cons.inj (congrArg Prod.fst (inj heq))).1
                have hx := hdx ▸ hxA
                exact hx.2
              · have := congrArg Prod.snd (inj heq); omega
            · intro hδB
              have hl := iff_s.mpr (Or.inl (Or.inr ⟨δp, hδα.trans hαβ, ⟨hδα.trans hαβ, hδB⟩, rfl⟩))
              rcases hl with (heq | ⟨x, _, hxA, heq⟩) | ⟨x, _, _, heq⟩
              · have := congrArg Prod.snd (inj heq); omega
              · have hdx : δp = x := (List.cons.inj (congrArg Prod.fst (inj heq))).1
                have hx := hdx ▸ hxA
                exact hx.2
              · have := congrArg Prod.snd (inj heq); omega
          have hD_eq : ∀ δ < α, δ ∈ liftFrom hordα Dα ↔ δ ∈ liftFrom hordβ Dβ := by
            intro δ hδα
            have he4 : e ([δ], 4) < α := hα_cl [δ] 4 (by simpa using hδα)
            have iff_s := hhom _ he4
            change e ([δ], 4) ∈ S [α, β] ↔ e ([δ], 4) ∈ S [β, γ] at iff_s
            dsimp only [S] at iff_s
            rw [dif_pos hα, dif_pos hregα, dif_pos hβ, dif_pos hregβ, dif_pos hαβ,
                dif_pos hβ, dif_pos hregβ, dif_pos hγ, dif_pos hregγ, dif_pos hβγ] at iff_s
            constructor
            · intro hδD
              have hr := iff_s.mp (Or.inr ⟨δ, hδα, hδD, rfl⟩)
              rcases hr with (heq | ⟨x, _, _, heq⟩) | ⟨x, _, hxD, heq⟩
              · have := congrArg Prod.snd (inj heq); omega
              · have := congrArg Prod.snd (inj heq); omega
              · have hdx : δ = x := (List.cons.inj (congrArg Prod.fst (inj heq))).1
                exact hdx ▸ hxD
            · intro hδD
              have hl := iff_s.mpr (Or.inr ⟨δ, hδα.trans hαβ, hδD, rfl⟩)
              rcases hl with (heq | ⟨x, _, _, heq⟩) | ⟨x, _, hxD, heq⟩
              · have := congrArg Prod.snd (inj heq); omega
              · have := congrArg Prod.snd (inj heq); omega
              · have hdx : δ = x := (List.cons.inj (congrArg Prod.fst (inj heq))).1
                exact hdx ▸ hxD
          have hα_in_Dβ : toPt hordβ hαβ ∈ Dβ :=
            club_mem_of_inter hordα hordβ hαβ hα.1.2 hDα_spec.1 hDβ_spec.1 hD_eq
          obtain ⟨δ, hδα, hne_iff⟩ := hDβ_spec.2 _ hα_in_Dβ
          have hδ_lt_α : δ.val < α.val := hδα
          let δα : Pt α.val.card := toPt hordα hδ_lt_α
          have hmemA := hA_eq δα
          have hmem_lhs : δ ∈ fβ [toPt hordβ hαβ] ↔ δα ∈ Aα := by
            simp only [Aα, restrictTo, Fβα, liftFrom, Set.mem_setOf_eq, δα, toPt]
            constructor
            · intro h; exact ⟨hδ_lt_α.trans hαβ, h⟩
            · rintro ⟨_, h⟩; exact h
          exact hne_iff (hmem_lhs.trans hmemA)
        · have hm : e ([], 1) ∈ S [α, β] := by
            dsimp only [S]
            rw [dif_pos hα, dif_pos hregα, dif_pos hβ, dif_pos hregβ, dif_pos hαβ]
            exact Or.inl (Or.inl rfl)
          have hm' := (hhom _ (htag 1)).mp hm
          change e ([], 1) ∈ S [β, γ] at hm'
          dsimp only [S] at hm'
          rw [dif_pos hβ, dif_pos hregβ, dif_pos hγ, dif_neg hregγ] at hm'
          simp only [Set.mem_singleton_iff] at hm'
          have := congrArg Prod.snd (inj hm'); omega
      · have hm : e ([], 2) ∈ S [α, β] := by
          dsimp only [S]
          rw [dif_pos hα, dif_pos hregα, dif_pos hβ, dif_neg hregβ]
          exact rfl
        have hm' := (hhom _ (htag 2)).mp hm
        change e ([], 2) ∈ S [β, γ] at hm'
        dsimp only [S] at hm'
        rw [dif_pos hβ, dif_neg hregβ] at hm'
        rcases hm' with (heq | heq) | ⟨x, _, _, heq⟩
        · have := congrArg Prod.snd (inj heq); omega
        · have := congrArg Prod.snd (inj heq); omega
        · have := congrArg Prod.snd (inj heq); omega
    · have hsingα : (ocof α.val).ord < α.val :=
        lt_of_le_of_ne (Ordinal.ord_cof_le α.val) hregα
      have hm0 : e ([], 0) ∈ S [α, β] := by
        dsimp only [S]
        rw [dif_pos hα, dif_neg hregα]
        exact Or.inl (Or.inl rfl)
      have hm0' := (hhom _ (htag 0)).mp hm0
      change e ([], 0) ∈ S [β, γ] at hm0'
      have hregβ_not : ¬ (ocof β.val).ord = β.val := by
        intro hregβ
        dsimp only [S] at hm0'
        rw [dif_pos hβ, dif_pos hregβ, dif_pos hγ] at hm0'
        split_ifs at hm0'
        · rcases hm0' with (heq | ⟨x, _, _, heq⟩) | ⟨x, _, _, heq⟩
          · have := congrArg Prod.snd (inj heq); omega
          · have := congrArg Prod.snd (inj heq); omega
          · have := congrArg Prod.snd (inj heq); omega
        · simp only [Set.mem_singleton_iff] at hm0'
          have := congrArg Prod.snd (inj hm0'); omega
      have hsingβ : (ocof β.val).ord < β.val :=
        lt_of_le_of_ne (Ordinal.ord_cof_le β.val) hregβ_not
      let cα : Pt κ := ⟨(ocof α.val).ord, hsingα.trans α.prop⟩
      have he5 : e ([cα], 5) < α := hα_cl [cα] 5 (by
        intro y hy; simp only [List.mem_singleton] at hy; exact hy ▸ Subtype.mk_lt_mk.mpr hsingα)
      have hm5 : e ([cα], 5) ∈ S [α, β] := by
        dsimp only [S]
        rw [dif_pos hα, dif_neg hregα]
        exact Or.inl (Or.inr rfl)
      have hm5' := (hhom _ he5).mp hm5
      change e ([cα], 5) ∈ S [β, γ] at hm5'
      dsimp only [S] at hm5'
      rw [dif_pos hβ, dif_neg hregβ_not] at hm5'
      have hcof_eq : ocof α.val = ocof β.val := by
        rcases hm5' with (heq | heq) | ⟨x, _, _, heq⟩
        · have := congrArg Prod.snd (inj heq); omega
        · have hval := congrArg Subtype.val (List.cons.inj (congrArg Prod.fst (inj heq))).1
          exact Cardinal.ord_injective hval
        · have := congrArg Prod.snd (inj heq); omega
      let dα := singClub α hα hsingα
      let dβ := singClub β hβ hsingβ
      have hinter : ∀ x < α.val, x ∈ dα.set ↔ x ∈ dβ.set := by
        intro x hx
        let xp : Pt κ := ⟨x, hx.trans α.prop⟩
        have he6 : e ([xp], 6) < α := hα_cl [xp] 6 (by
          intro y hy; simp only [List.mem_singleton] at hy; exact hy ▸ Subtype.mk_lt_mk.mpr hx)
        have iff_s := hhom _ he6
        change e ([xp], 6) ∈ S [α, β] ↔ e ([xp], 6) ∈ S [β, γ] at iff_s
        dsimp only [S] at iff_s
        rw [dif_pos hα, dif_neg hregα, dif_pos hβ, dif_neg hregβ_not] at iff_s
        constructor
        · intro hxd
          have hm := iff_s.mp (Or.inr ⟨xp, hx, hxd, rfl⟩)
          rcases hm with (heq | heq) | ⟨y, _, hyd, heq⟩
          · have := congrArg Prod.snd (inj heq); omega
          · have := congrArg Prod.snd (inj heq); omega
          · have hxy : xp = y := (List.cons.inj (congrArg Prod.fst (inj heq))).1
            exact (show y.val = x by rw [← hxy]) ▸ hyd
        · intro hxd
          have hm := iff_s.mpr (Or.inr ⟨xp, hx.trans hαβ, hxd, rfl⟩)
          rcases hm with (heq | heq) | ⟨y, _, hyd, heq⟩
          · have := congrArg Prod.snd (inj heq); omega
          · have := congrArg Prod.snd (inj heq); omega
          · have hxy : xp = y := (List.cons.inj (congrArg Prod.fst (inj heq))).1
            exact (show y.val = x by rw [← hxy]) ▸ hyd
      exact dα.no_initial_segment dβ hα.1.2.pos hαβ hcof_eq hinter

theorem stationary_ineffable1_of_subtle2 {κ : Cardinal.{u}} (hs : Subtle κ 2) :
    IsStationary (κ := κ) {α : Pt κ |
      α.val.card.ord = α.val ∧ Ineffable α.val.card 1} :=
  stationary_ineffable1_of_shiftSubtle2 (shiftSubtle_of_subtle hs)

theorem exists_ineffable1_of_subtle2 {κ : Cardinal.{u}} (hs : Subtle κ 2) :
    ∃ α : Pt κ, α.val.card.ord = α.val ∧ Ineffable α.val.card 1 := by
  have C_all : IsClub (Set.univ : Set (Pt κ)) :=
    ⟨fun _ _ _ _ _ _ => trivial, fun a => ⟨a, trivial, le_rfl⟩⟩
  obtain ⟨α, hα, _⟩ := stationary_ineffable1_of_subtle2 hs Set.univ C_all
  exact ⟨α, hα⟩

end LogicUnity.CrossRepo.SubtleBaumgartnerIneffable

#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.shiftSubtle_of_subtle
#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.subtle_of_ineffable
#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.subtle_mono
#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.stationary_regular_of_shiftSubtle
#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.stationary_ineffable1_of_shiftSubtle2
#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.stationary_ineffable1_of_subtle2
#print axioms LogicUnity.CrossRepo.SubtleBaumgartnerIneffable.exists_ineffable1_of_subtle2

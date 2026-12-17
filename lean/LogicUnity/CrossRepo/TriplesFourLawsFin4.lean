import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` first deliverable: `fourLaws`, exact `Fin 4` classification, and first triple in `Ordinal`

This module extends `RoadmapTriples` with:
1. The four-law Horn closure predicate `fourLaws` (order, `top_down`, `fuse_at_roof`, `fixedPair`,
   `incoming`), proof that `RecursiveTriples.T` satisfies `fourLaws`, pullback along strictly
   monotone maps, and closure under arbitrary and binary intersections.
2. Exact classification of all `fourLaws`-closed tables on `Fin 4` (exactly 9 of 16),
   and verification that they are closed under pointwise intersection.
3. Exact low-ordinal structure of `RecursiveTriples.T`: every source `a` of `T a b c` is a
   limit-like point; in `Ordinal.{0}`, `(ω, ω + 1, ω + 2)` is the unique pointwise-least triple
   in `T`, `¬ T ω (ω + 1) (ω + 3)`, and `![ω, ω + 1, ω + 2, ω + 3]` realizes the singleton
   table `{(0, 1, 2)}` on `Fin 4`.
-/

namespace LogicUnity.CrossRepo.TriplesFourLawsFin4
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples

/-! ## 1. The Horn closure `fourLaws` and intersection closure -/

def fourLaws {α : Type*} [LinearOrder α] (R : α → α → α → Prop) : Prop :=
  (∀ x y z, R x y z → x < y ∧ y < z) ∧
  (∀ x y z w, R x y z → y < w → w < z → R x y w) ∧
  (∀ x y z w, R x y z → R y z w → R x z w) ∧
  (∀ x y a b c, R a b c → R x y a → R x y c) ∧
  (∀ x y a b c, R a b c → x < a → R x y b → R x y c)

theorem T_fourLaws {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] :
    fourLaws (T (Ω := Ω)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h
    have u := (unfold_T x y z).mp h
    exact ⟨u.1, u.2.1⟩
  · intro x y z w h yw wz
    exact top_down h yw wz
  · intro x y z w h1 h2
    exact fuse_at_roof h1 h2
  · intro x y a b c h1 h2
    exact fixedPair h1 h2
  · intro x y a b c h1 xa h2
    exact incoming h1 xa h2

theorem fourLaws_pullback {α β : Type*} [LinearOrder α] [LinearOrder β]
    {R : β → β → β → Prop} (hR : fourLaws R) {v : α → β} (hv : StrictMono v) :
    fourLaws (fun i j k => R (v i) (v j) (v k)) := by
  obtain ⟨hOrd, hDown, hFuse, hFix, hInc⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h
    exact ⟨hv.lt_iff_lt.mp (hOrd _ _ _ h).1, hv.lt_iff_lt.mp (hOrd _ _ _ h).2⟩
  · intro x y z w h yw wz
    exact hDown _ _ _ _ h (hv yw) (hv wz)
  · intro x y z w h1 h2
    exact hFuse _ _ _ _ h1 h2
  · intro x y a b c h1 h2
    exact hFix _ _ _ _ _ h1 h2
  · intro x y a b c h1 xa h2
    exact hInc _ _ _ _ _ h1 (hv xa) h2

theorem fourLaws_sInter {α : Type*} [LinearOrder α]
    (S : Set (α → α → α → Prop)) (hS : ∀ R ∈ S, fourLaws R) (hne : S.Nonempty) :
    fourLaws (fun x y z => ∀ R ∈ S, R x y z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h
    obtain ⟨R, hR⟩ := hne
    exact (hS R hR).1 x y z (h R hR)
  · intro x y z w h yw wz R hR
    exact (hS R hR).2.1 x y z w (h R hR) yw wz
  · intro x y z w h1 h2 R hR
    exact (hS R hR).2.2.1 x y z w (h1 R hR) (h2 R hR)
  · intro x y a b c h1 h2 R hR
    exact (hS R hR).2.2.2.1 x y a b c (h1 R hR) (h2 R hR)
  · intro x y a b c h1 xa h2 R hR
    exact (hS R hR).2.2.2.2 x y a b c (h1 R hR) xa (h2 R hR)

theorem fourLaws_inter {α : Type*} [LinearOrder α]
    {R₁ R₂ : α → α → α → Prop} (h₁ : fourLaws R₁) (h₂ : fourLaws R₂) :
    fourLaws (fun x y z => R₁ x y z ∧ R₂ x y z) :=
  ⟨fun x y z h => h₁.1 x y z h.1,
   fun x y z w h yw wz => ⟨h₁.2.1 x y z w h.1 yw wz, h₂.2.1 x y z w h.2 yw wz⟩,
   fun x y z w h1 h2 => ⟨h₁.2.2.1 x y z w h1.1 h2.1, h₂.2.2.1 x y z w h1.2 h2.2⟩,
   fun x y a b c h1 h2 => ⟨h₁.2.2.2.1 x y a b c h1.1 h2.1, h₂.2.2.2.1 x y a b c h1.2 h2.2⟩,
   fun x y a b c h1 xa h2 => ⟨h₁.2.2.2.2 x y a b c h1.1 xa h2.1, h₂.2.2.2.2 x y a b c h1.2 xa h2.2⟩⟩

theorem fourLaws_bot {α : Type*} [LinearOrder α] :
    fourLaws (fun _ _ _ : α => False) :=
  ⟨fun _ _ _ h => h.elim, fun _ _ _ _ h _ _ => h.elim, fun _ _ _ _ h _ => h.elim,
   fun _ _ _ _ _ h _ => h.elim, fun _ _ _ _ _ h _ _ => h.elim⟩

theorem fourLaws_top {α : Type*} [LinearOrder α] :
    fourLaws (fun x y z : α => x < y ∧ y < z) :=
  ⟨fun _ _ _ h => h,
   fun _ _ _ _ h yw _ => ⟨h.1, yw⟩,
   fun _ _ _ _ h1 h2 => ⟨h1.1.trans h1.2, h2.2⟩,
   fun _ _ _ _ _ h1 h2 => ⟨h2.1, h2.2.trans (h1.1.trans h1.2)⟩,
   fun _ _ _ _ _ h1 _ h2 => ⟨h2.1, h2.2.trans h1.2⟩⟩

/-! ## 2. Exact `Fin 4` classification of `fourLaws`-closed tables -/

structure Table4 where
  t012 : Bool
  t013 : Bool
  t023 : Bool
  t123 : Bool
  deriving DecidableEq, Repr

def Table4.toRel (t : Table4) (i j k : Fin 4) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2 ∧ t.t012 = true) ∨
  (i = 0 ∧ j = 1 ∧ k = 3 ∧ t.t013 = true) ∨
  (i = 0 ∧ j = 2 ∧ k = 3 ∧ t.t023 = true) ∨
  (i = 1 ∧ j = 2 ∧ k = 3 ∧ t.t123 = true)

def Table4.inter (a b : Table4) : Table4 :=
  ⟨a.t012 && b.t012, a.t013 && b.t013, a.t023 && b.t023, a.t123 && b.t123⟩

def Table4.isClosed (t : Table4) : Prop :=
  (t.t013 = true → t.t012 = true) ∧
  (t.t012 = true → t.t123 = true → t.t023 = true ∧ t.t013 = true)

instance : DecidablePred Table4.isClosed := fun t => by
  unfold Table4.isClosed; infer_instance

theorem fourLaws_toRel_iff (t : Table4) : fourLaws t.toRel ↔ t.isClosed := by
  constructor
  · rintro ⟨_, hDown, hFuse, _, hInc⟩
    refine ⟨?_, ?_⟩
    · intro h013
      have r := hDown 0 1 3 2 (.inr (.inl ⟨rfl, rfl, rfl, h013⟩)) (by decide) (by decide)
      simpa [Table4.toRel] using r
    · intro h012 h123
      have r023 := hFuse 0 1 2 3 (.inl ⟨rfl, rfl, rfl, h012⟩) (.inr (.inr (.inr ⟨rfl, rfl, rfl, h123⟩)))
      have r013 := hInc 0 1 1 2 3 (.inr (.inr (.inr ⟨rfl, rfl, rfl, h123⟩))) (by decide) (.inl ⟨rfl, rfl, rfl, h012⟩)
      exact ⟨by simpa [Table4.toRel] using r023, by simpa [Table4.toRel] using r013⟩
  · rintro ⟨hDown, hPair⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y z h
      rcases h with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
        exact ⟨by decide, by decide⟩
    · intro x y z w h yw wz
      rcases h with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, h013⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
      · exfalso; omega
      · have hw : w = 2 := by omega
        subst w
        exact .inl ⟨rfl, rfl, rfl, hDown h013⟩
      · exfalso; omega
      · exfalso; omega
    · intro x y z w h1 h2
      rcases h1 with ⟨rfl, rfl, rfl, h012⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
      · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl, h123⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact .inr (.inr (.inl ⟨rfl, rfl, rfl, (hPair h012 h123).1⟩))
      · rcases h2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd h (by decide)
      · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · intro x y a b c h1 h2
      rcases h1 with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
        rcases h2 with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;>
        exact absurd h (by decide)
    · intro x y a b c h1 xa h2
      rcases h1 with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, h123⟩
      · exact (not_lt_bot xa).elim
      · exact (not_lt_bot xa).elim
      · exact (not_lt_bot xa).elim
      · rcases h2 with ⟨rfl, rfl, _, h012⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
        · exact .inr (.inl ⟨rfl, rfl, rfl, (hPair h012 h123).2⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)

def closedTables4 : List Table4 :=
  [ ⟨false, false, false, false⟩,
    ⟨true,  false, false, false⟩,
    ⟨true,  true,  false, false⟩,
    ⟨false, false, true,  false⟩,
    ⟨false, false, false, true⟩,
    ⟨true,  false, true,  false⟩,
    ⟨true,  true,  true,  false⟩,
    ⟨false, false, true,  true⟩,
    ⟨true,  true,  true,  true⟩ ]

theorem closedTables4_length : closedTables4.length = 9 := by decide

theorem closedTables4_nodup : closedTables4.Nodup := by decide

theorem Table4.closed_iff_mem (t : Table4) : t.isClosed ↔ t ∈ closedTables4 := by
  cases t with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closedTables4_inter_closed :
    ∀ a ∈ closedTables4, ∀ b ∈ closedTables4, a.inter b ∈ closedTables4 := by
  decide

/-! ## 3. Exact first triple and low-ordinal structure of `T` -/

theorem first_is_limit_like {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c : Ω} (h : T a b c) :
    (∃ z, z < a) ∧ (∀ x < a, ∃ y, x < y ∧ y < a) := by
  classical
  obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
  constructor
  · obtain ⟨f, hm, _, hpin, _, _⟩ := r {a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ab.trans bc, bc])
    refine ⟨f a, ?_⟩
    calc f a < f b := hm a (by simp) b (by simp) ab
      _ = a := hpin (by simp)
  · intro x xa
    obtain ⟨f, hm, hfix, hpin, _, _⟩ := r {x, a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [xa.trans (ab.trans bc), ab.trans bc, bc])
    refine ⟨f a, ?_, ?_⟩
    · calc x = f x := (hfix x (by simp) xa).symm
        _ < f a := hm x (by simp) a (by simp) xa
    · calc f a < f b := hm a (by simp) b (by simp) ab
        _ = a := hpin (by simp)

section OrdinalFirstTriple
open Ordinal

private lemma omega_add_lt {a b : Ordinal.{0}} (h : a < b) : ω + a < ω + b :=
  (add_lt_add_iff_left ω).mpr h

theorem omega_le_of_T {a b c : Ordinal.{0}} (h : T a b c) : ω ≤ a := by
  by_contra! ha
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨⟨z, hz⟩, hlim⟩ := first_is_limit_like h
  have hn : 0 < n := by
    by_contra! h0
    have : n = 0 := by omega
    subst n
    exact not_lt_bot hz
  have hpred : ((n - 1 : ℕ) : Ordinal.{0}) < (n : Ordinal.{0}) := by
    exact_mod_cast Nat.sub_lt hn (by decide)
  obtain ⟨y, hy1, hy2⟩ := hlim ((n - 1 : ℕ) : Ordinal.{0}) hpred
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hy2.trans (Ordinal.natCast_lt_omega0 n))
  have hm1 : n - 1 < m := by exact_mod_cast hy1
  have hm2 : m < n := by exact_mod_cast hy2
  omega

theorem no_T_lt_omega_add_two {x y z : Ordinal.{0}} (hz : z < ω + 2) : ¬ T x y z := by
  intro h
  have hx : ω ≤ x := omega_le_of_T h
  obtain ⟨xy, yz, _⟩ := (unfold_T x y z).mp h
  have h1 : ω + 1 ≤ y := Order.add_one_le_of_lt (hx.trans_lt xy)
  have h2 : ω + 2 ≤ z := by
    have : (ω + 1) + 1 ≤ z := Order.add_one_le_of_lt (h1.trans_lt yz)
    simpa [add_assoc, one_add_one_eq_two] using this
  exact (not_le_of_gt hz) h2

theorem T_omega_succ_succ_two : T (ω : Ordinal.{0}) (ω + 1) (ω + 2) := by
  classical
  have hω_not_lt : ¬ ((ω + 1 : Ordinal.{0}) < ω) := not_lt_of_ge (le_self_add)
  have hω_ne : (ω + 1 : Ordinal.{0}) ≠ ω := (lt_add_one ω).ne'
  refine (unfold_T (ω : Ordinal.{0}) (ω + 1) (ω + 2)).mpr ⟨lt_add_one ω, ?_, ?_⟩
  · have : (ω + 1 : Ordinal.{0}) + 1 = ω + 2 := by rw [add_assoc, one_add_one_eq_two]
    rw [← this]
    exact lt_add_one (ω + 1)
  · intro F hF
    let F0 : Finset Ordinal.{0} := F.filter (fun z => z < ω)
    have ex_bound : ∃ m : ℕ, ∀ z ∈ F0, z < (m : Ordinal.{0}) := by
      by_cases hne : F0.Nonempty
      · let q := F0.max' hne
        have hq : q < ω := (Finset.mem_filter.mp (Finset.max'_mem F0 hne)).2
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq
        refine ⟨n + 1, fun z hz => ?_⟩
        have hle : z ≤ q := Finset.le_max' F0 z hz
        rw [hn] at hle
        exact hle.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
      · refine ⟨0, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨m, hm⟩ := ex_bound
    let h : Ordinal.{0} → Ordinal.{0} := fun z =>
      if z < ω then z else if z = ω then (m : Ordinal.{0}) else ω
    have hcase : ∀ z ∈ F, z < ω ∨ z = ω ∨ z = ω + 1 := by
      intro z hz
      have hlt : z < ω + 2 := hF z hz
      rcases lt_or_ge z ω with h1 | h1
      · exact .inl h1
      · rcases eq_or_lt_of_le h1 with rfl | h2
        · exact .inr (.inl rfl)
        · have hge : ω + 1 ≤ z := Order.add_one_le_of_lt h2
          rcases eq_or_lt_of_le hge with rfl | h3
          · exact .inr (.inr rfl)
          · exfalso
            have : (ω + 1) + 1 ≤ z := Order.add_one_le_of_lt h3
            rw [add_assoc, one_add_one_eq_two] at this
            exact not_le_of_gt hlt this
    have hm_lt : (m : Ordinal.{0}) < ω := Ordinal.natCast_lt_omega0 m
    refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      rcases hcase x hx with hx1 | rfl | rfl <;> rcases hcase y hy with hy1 | rfl | rfl
      · simpa only [h, hx1, hy1, ↓reduceIte] using xy
      · simpa only [h, hx1, lt_irrefl, ↓reduceIte] using hm x (Finset.mem_filter.mpr ⟨hx, hx1⟩)
      · simp only [h, hx1, hω_not_lt, hω_ne, ↓reduceIte]
      · exact (not_lt_of_ge xy.le hy1).elim
      · exact (lt_irrefl _ xy).elim
      · simpa only [h, lt_irrefl, hω_not_lt, hω_ne, ↓reduceIte] using hm_lt
      · exact (not_lt_of_ge (hy1.le.trans le_self_add) xy).elim
      · exact (not_lt_of_ge le_self_add xy).elim
      · exact (lt_irrefl _ xy).elim
    · intro x _ hx
      simp only [h, hx, ↓reduceIte]
    · intro _
      simp only [h, hω_not_lt, hω_ne, ↓reduceIte]
    · intro x hx
      rcases hcase x hx with hx1 | rfl | rfl
      · simp only [h, hx1, ↓reduceIte]
        exact hx1.trans (lt_add_one ω)
      · simp only [h, lt_irrefl, ↓reduceIte]
        exact hm_lt.trans (lt_add_one ω)
      · simp only [h, hω_not_lt, hω_ne, ↓reduceIte]
        exact lt_add_one ω
    · intro x _ y _ z hz old
      exact (no_T_lt_omega_add_two (hF z hz) old.2).elim

theorem not_T_of_roof_omega_add_three {a b : Ordinal.{0}} :
    ¬ T a b (ω + 3) := by
  intro h
  obtain ⟨_, _, r⟩ := (unfold_T a b (ω + 3)).mp h
  let F : Finset Ordinal.{0} := {ω, ω + 1, ω + 2}
  have hF : ∀ z ∈ F, z < ω + 3 := by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact lt_of_le_of_lt le_self_add (omega_add_lt (by norm_num : (0 : Ordinal.{0}) < 3))
    · exact omega_add_lt (by norm_num : (1 : Ordinal.{0}) < 3)
    · exact omega_add_lt (by norm_num : (2 : Ordinal.{0}) < 3)
  obtain ⟨f, _, _, _, hbd, hkeep⟩ := r F hF
  have hT := (hkeep ω (by simp [F]) (ω + 1) (by simp [F]) (ω + 2) (by simp [F])
    ⟨hF (ω + 2) (by simp [F]), T_omega_succ_succ_two⟩).2
  have hb_lt : b < ω + 3 := ((unfold_T a b (ω + 3)).mp h).2.1
  have h2_lt : f (ω + 2) < b := hbd (ω + 2) (by simp [F])
  have hbd' : b ≤ ω + 2 := by
    by_contra! hb
    have : (ω + 2) + 1 ≤ b := Order.add_one_le_of_lt hb
    rw [add_assoc, show (2 : Ordinal.{0}) + 1 = 3 by norm_num] at this
    exact not_le_of_gt hb_lt this
  exact no_T_lt_omega_add_two (h2_lt.trans_le hbd') hT

theorem not_T_omega_succ_succ_three : ¬ T (ω : Ordinal.{0}) (ω + 1) (ω + 3) :=
  not_T_of_roof_omega_add_three

theorem first_triple_exact :
    T (ω : Ordinal.{0}) (ω + 1) (ω + 2) ∧
    ∀ a b c : Ordinal.{0}, T a b c → ω ≤ a ∧ ω + 1 ≤ b ∧ ω + 2 ≤ c := by
  refine ⟨T_omega_succ_succ_two, fun a b c h => ?_⟩
  have ha : ω ≤ a := omega_le_of_T h
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h
  have hb : ω + 1 ≤ b := Order.add_one_le_of_lt (ha.trans_lt ab)
  have hc : ω + 2 ≤ c := by
    have : (ω + 1) + 1 ≤ c := Order.add_one_le_of_lt (hb.trans_lt bc)
    simpa [add_assoc, one_add_one_eq_two] using this
  exact ⟨ha, hb, hc⟩

theorem realizes_singleton_fin4 :
    let v : Fin 4 → Ordinal.{0} := ![ω, ω + 1, ω + 2, ω + 3]
    StrictMono v ∧
    ∀ i j k : Fin 4, (Table4.mk true false false false).toRel i j k ↔ T (v i) (v j) (v k) := by
  intro v
  have hv : StrictMono v := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp [v] at ij ⊢; norm_num
  refine ⟨hv, fun i j k => ?_⟩
  constructor
  · intro h
    rcases h with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, _, hf⟩ | ⟨_, _, _, hf⟩ | ⟨_, _, _, hf⟩
    · simpa [v] using T_omega_succ_succ_two
    all_goals simp at hf
  · intro h
    have hord := (unfold_T _ _ _).mp h
    have hij : i.val < j.val := hv.lt_iff_lt.mp hord.1
    have hjk : j.val < k.val := hv.lt_iff_lt.mp hord.2.1
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1 <;>
        rcases (show j.val = 1 ∨ j.val = 2 by omega) with h2 | h3 <;>
        rcases (show k.val = 2 ∨ k.val = 3 by omega) with h4 | h5
      all_goals try (exfalso; omega)
      · exact .inl ⟨Fin.ext h0, Fin.ext h2, Fin.ext h4⟩
      · exact .inr (.inl ⟨Fin.ext h0, Fin.ext h2, Fin.ext h5⟩)
      · exact .inr (.inr (.inl ⟨Fin.ext h0, Fin.ext h3, Fin.ext h5⟩))
      · exact .inr (.inr (.inr ⟨Fin.ext h1, Fin.ext h3, Fin.ext h5⟩))
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact (not_T_omega_succ_succ_three (by simpa [v] using h)).elim
    · exact (not_T_of_roof_omega_add_three (by simpa [v] using h)).elim
    · exfalso
      have h123 : T (ω + 1 : Ordinal.{0}) (ω + 2) (ω + 3) := by simpa [v] using h
      obtain ⟨_, hlim⟩ := first_is_limit_like h123
      obtain ⟨y, hy1, hy2⟩ := hlim ω (lt_add_one ω)
      have : ω + 1 ≤ y := Order.add_one_le_of_lt hy1
      exact not_le_of_gt hy2 this

end OrdinalFirstTriple

#print axioms T_fourLaws
#print axioms fourLaws_sInter
#print axioms fourLaws_inter
#print axioms fourLaws_toRel_iff
#print axioms closedTables4_length
#print axioms Table4.closed_iff_mem
#print axioms closedTables4_inter_closed
#print axioms first_is_limit_like
#print axioms omega_le_of_T
#print axioms T_omega_succ_succ_two
#print axioms not_T_omega_succ_succ_three
#print axioms first_triple_exact
#print axioms realizes_singleton_fin4

end LogicUnity.CrossRepo.TriplesFourLawsFin4

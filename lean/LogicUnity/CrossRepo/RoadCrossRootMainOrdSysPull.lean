import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtPow
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatPt
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysPress
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysBridge

/-!
# A solvable system has a solution below ω^(ω^(J+1))

`pull_down`: if all numbers j in the system S are at most J, then below every solution of S, point by point, there is a solution whose values are below ω^(ω^(J+1)).
Write the values as sums of powers of ω, collect the finitely many exponents, and press them (`press`). No calculus of iterates is used here.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal
open LogicUnity.CrossRepo.MainMeasSum (sm Right Down put sm_put down_put ltG_iff sm_lt pw_pos)
open LogicUnity.CrossRepo.MainMeasOt (Onto sm_onto)

set_option autoImplicit false

universe u

/-! ### Sums of powers under two evaluations -/

/-- The order of exponents as a test. -/
noncomputable def lte (a b : Ordinal.{u}) : Bool := by classical exact decide (a < b)

theorem lte_iff (a b : Ordinal.{u}) : lte a b = true ↔ a < b := by classical exact decide_eq_true_iff

/-- The normal form of a list of exponents. -/
noncomputable def nz (L : List Ordinal.{u}) : List Ordinal.{u} := L.foldr (put lte) []

theorem mem_put {a b : Ordinal.{u}} {L : List Ordinal.{u}} (h : b ∈ put lte a L) : b = a ∨ b ∈ L := by
  cases L with
  | nil => exact .inl (List.mem_singleton.mp h)
  | cons c L =>
    simp only [put] at h
    split at h
    exacts [.inr h, List.mem_cons.mp h]

theorem nz_spec {φ : Ordinal.{u} → Ordinal.{u}} {P : Ordinal.{u} → Prop} (R : Right lte φ P) : ∀ {L : List Ordinal.{u}}, (∀ a ∈ L, P a) →
    (∀ a ∈ nz L, P a) ∧ Down lte (nz L) ∧ sm φ (nz L) = sm φ L
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl⟩
  | a :: L, H => by
    obtain ⟨h1, h2, h3⟩ := nz_spec R (L := L) fun b hb => H b (List.mem_cons_of_mem _ hb)
    have ha := H a List.mem_cons_self
    refine ⟨fun b hb => ?_, down_put R ha h1 h2, ?_⟩
    · rcases mem_put hb with rfl | hb
      exacts [ha, h1 b hb]
    · exact (sm_put R ha h1).trans (congrArg _ h3)

/-- A map that is strictly increasing on E keeps the comparison of sums of powers with exponents in E. -/
theorem two_lt {E : Finset Ordinal.{u}} {ψ : Ordinal.{u} → Ordinal.{u}} (hψ : ∀ e ∈ E, ∀ e' ∈ E, e < e' → ψ e < ψ e') {L L' : List Ordinal.{u}}
    (hL : ∀ e ∈ L, e ∈ E) (hL' : ∀ e ∈ L', e ∈ E) : sm id L < sm id L' ↔ sm ψ L < sm ψ L' := by
  have R1 : Right lte id (· ∈ E) := fun a b _ _ => lte_iff a b
  have R2 : Right lte ψ (· ∈ E) := fun a b ha hb => (lte_iff a b).trans ⟨hψ a ha b hb, fun l => by
    rcases lt_trichotomy a b with c | rfl | c
    exacts [c, absurd l (lt_irrefl _), absurd l (hψ b hb a ha c).not_gt]⟩
  obtain ⟨a1, a2, a3⟩ := nz_spec R1 hL
  obtain ⟨b1, b2, b3⟩ := nz_spec R1 hL'
  rw [← a3, ← b3, ← (nz_spec R2 hL).2.2, ← (nz_spec R2 hL').2.2, ← ltG_iff R1 a1 b1 a2 b2, ltG_iff R2 a1 b1 a2 b2]

theorem two_eq {E : Finset Ordinal.{u}} {ψ : Ordinal.{u} → Ordinal.{u}} (hψ : ∀ e ∈ E, ∀ e' ∈ E, e < e' → ψ e < ψ e') {L L' : List Ordinal.{u}}
    (hL : ∀ e ∈ L, e ∈ E) (hL' : ∀ e ∈ L', e ∈ E) : sm id L = sm id L' ↔ sm ψ L = sm ψ L' := by
  have h1 := two_lt hψ hL hL'
  have h2 := two_lt hψ hL' hL
  constructor <;> intro e
  · exact le_antisymm (not_lt.mp fun c => (h2.mpr c).ne' e) (not_lt.mp fun c => (h1.mpr c).ne e)
  · exact le_antisymm (not_lt.mp fun c => (h2.mp c).ne' e) (not_lt.mp fun c => (h1.mp c).ne e)

theorem sm_map {A : Type*} (f : A → Ordinal.{u}) : ∀ L : List A, sm id (L.map f) = sm f L
  | [] => rfl
  | a :: L => congrArg (ω ^ f a + ·) (sm_map f L)

/-- Every ordinal is a sum of powers of ω with exponents that do not increase. -/
theorem exps (δ : Ordinal.{u}) : ∃ L : List Ordinal.{u}, L.Pairwise (· ≥ ·) ∧ sm id L = δ := by
  have H : Onto (fun a : Set.Iio (Order.succ δ) => (a : Ordinal.{u})) (Order.succ δ) :=
    ⟨fun _ _ l => l, fun ε => ⟨fun l => ⟨⟨ε, l⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩⟩
  obtain ⟨L, d, e⟩ := sm_onto H δ ((Order.lt_succ δ).trans_le (right_le_opow _ one_lt_omega0))
  refine ⟨L.map _, List.pairwise_map.mpr d, (sm_map _ L).trans e⟩

theorem sm_mono {ψ : Ordinal.{u} → Ordinal.{u}} (H : ∀ e, ψ e ≤ e) : ∀ L : List Ordinal.{u}, sm ψ L ≤ sm id L
  | [] => le_rfl
  | a :: L => add_le_add (opow_le_opow_right omega0_pos (H a)) (sm_mono H L)

/-- The product with ω^(ω^j), on lists. -/
noncomputable def up (j : ℕ) (L : List Ordinal.{u}) : List Ordinal.{u} := (L.take 1).map (· + ω ^ j)

theorem sm_up {ψ : Ordinal.{u} → Ordinal.{u}} {j : ℕ} (hj : ∀ e, ψ (e + ω ^ j) = ψ e + ω ^ j) : ∀ {L : List Ordinal.{u}},
    L.Pairwise (fun a b => ψ b ≤ ψ a) → sm ψ (up j L) = sm ψ L * ω ^ (ω ^ j : Ordinal.{u})
  | [], _ => (zero_mul _).symm
  | a :: L, d => by
    rw [sm_mul (List.pairwise_cons.mp d).1 j]
    change ω ^ ψ (a + ω ^ j) + 0 = _
    rw [hj, add_zero]

/-! ### The number of variables -/

/-- A number above the variables of an atom. -/
def Atom.top : Atom → ℕ
  | .lt a b => max a b + 1
  | .add a b c => max a (max b c) + 1
  | .mul _ a b => max a b + 1
  | .one a => a + 1

/-- A number above the variables of a system. -/
def wd (S : Sys) : ℕ := (S.map fun f => f.1.top).foldr max 0

theorem top_le {S : Sys} {f : Atom × Bool} (h : f ∈ S) : f.1.top ≤ wd S := MainMeasExp.le_foldr_max (List.mem_map_of_mem h)

/-! ### The theorem -/

/-- **Below every solution there is one with values below ω^(ω^(J+1))**, if all numbers j of the system are at most J. -/
theorem pull_down {S : Sys} {J : ℕ} (hJ : Upto S J) {x : ℕ → Ordinal.{u}} (hx : Sol S x) :
    ∃ y : ℕ → Ordinal.{u}, Sol S y ∧ (∀ a, y a ≤ x a) ∧ (∀ a, y a < ω ^ (ω ^ (J+1) : Ordinal.{u})) ∧ ∀ a, wd S ≤ a → y a = 0 := by
  classical
  choose L d e using fun a => exps (x a)
  let E0 : Finset Ordinal.{u} := insert 0 ((Finset.range (wd S)).biUnion fun a => (L a).toFinset)
  let E : Finset Ordinal.{u} := E0 ∪ (Finset.range (J+1)).biUnion fun j => E0.image (· + ω ^ j)
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := press E J
  have in0 {a : ℕ} (ha : a < wd S) : ∀ e ∈ L a, e ∈ E0 := fun e he =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha, List.mem_toFinset.mpr he⟩)
  have inE {a : ℕ} (ha : a < wd S) : ∀ e ∈ L a, e ∈ E := fun e he => Finset.mem_union_left _ (in0 ha e he)
  have inU {a j : ℕ} (ha : a < wd S) (hj : j ≤ J) : ∀ e ∈ up j (L a), e ∈ E := fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_image_of_mem _ (in0 ha e' (List.mem_of_mem_take he'))⟩)
  have in1 : ∀ e ∈ [(0 : Ordinal.{u})], e ∈ E := fun e he => by
    rw [List.mem_singleton.mp he]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  let y (a : ℕ) : Ordinal.{u} := if a < wd S then sm ψ (L a) else 0
  have ye {a : ℕ} (ha : a < wd S) : y a = sm ψ (L a) := if_pos ha
  refine ⟨y, fun f hf => ?_, fun a => ?_, fun a => ?_, fun a ha => if_neg (not_lt.mpr ha)⟩
  · refine Iff.trans ?_ (hx f hf)
    have t := top_le hf
    obtain ⟨f, s⟩ := f
    match f, t with
    | .lt a b, t =>
      have t : max a b + 1 ≤ wd S := t
      have ha : a < wd S := by omega
      have hb : b < wd S := by omega
      change y a < y b ↔ x a < x b
      rw [ye ha, ye hb, ← e a, ← e b]
      exact (two_lt h1 (inE ha) (inE hb)).symm
    | .add a b c, t =>
      have t : max a (max b c) + 1 ≤ wd S := t
      have ha : a < wd S := by omega
      have hb : b < wd S := by omega
      have hc : c < wd S := by omega
      change y a + y b = y c ↔ x a + x b = x c
      rw [ye ha, ye hb, ye hc, ← e a, ← e b, ← e c, ← MainMeasPat.sm_append, ← MainMeasPat.sm_append]
      refine (two_eq h1 (fun e he => ?_) (inE hc)).symm
      rcases List.mem_append.mp he with he | he
      exacts [inE ha e he, inE hb e he]
    | .mul j a b, t =>
      have t : max a b + 1 ≤ wd S := t
      have ha : a < wd S := by omega
      have hb : b < wd S := by omega
      have hj : j ≤ J := hJ j a b s hf
      change y a * _ = y b ↔ x a * _ = x b
      have dψ : (L a).Pairwise fun p q => ψ q ≤ ψ p := (List.Pairwise.imp_of_mem fun {p q} hp hq (l : q ≤ p) => by
        rcases l.lt_or_eq with l | rfl
        exacts [(h1 q (inE ha q hq) p (inE ha p hp) l).le, le_rfl]) (d a)
      rw [ye ha, ye hb, ← e a, ← e b, ← sm_up (fun e => h3 e j hj) dψ, ← sm_up (ψ := id) (fun _ => rfl) (d a)]
      exact (two_eq h1 (inU ha hj) (inE hb)).symm
    | .one a, t =>
      have ha : a < wd S := t
      change y a = 1 ↔ x a = 1
      have o1 : sm id [(0 : Ordinal.{u})] = 1 := by change ω ^ (0 : Ordinal.{u}) + 0 = 1; rw [opow_zero, add_zero]
      have o2 : sm ψ [(0 : Ordinal.{u})] = 1 := by change ω ^ ψ 0 + 0 = 1; rw [h2, opow_zero, add_zero]
      rw [ye ha, ← e a]
      conv_lhs => rw [← o2]
      conv_rhs => rw [← o1]
      exact (two_eq h1 (inE ha) in1).symm
  · by_cases ha : a < wd S
    · rw [ye ha, ← e a]; exact sm_mono h4 _
    · exact (if_neg ha).trans_le zero_le
  · by_cases ha : a < wd S
    · rw [ye ha]; exact sm_lt (φ := ψ) (P := fun _ => True) (lt := fun a b => lte (ψ a) (ψ b)) (fun _ _ _ _ => lte_iff _ _) fun e _ => h5 e
    · exact (if_neg ha).trans_lt (pw_pos _)

/-- Every system has a bound for its numbers j. -/
def bj (S : Sys) : ℕ := (S.map fun f => match f.1 with | .mul j _ _ => j | _ => 0).foldr max 0

theorem upto_bj (S : Sys) : Upto S (bj S) := fun j a b s h => MainMeasExp.le_foldr_max (List.mem_map.mpr ⟨(.mul j a b, s), h, rfl⟩)

theorem small (J : ℕ) : ω ^ (ω ^ (J+1) : Ordinal.{u}) < ω ^ (ω ^ (ω : Ordinal.{u})) := by
  refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
  rw [← opow_natCast]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)

end LogicUnity.CrossRepo.OrdSys

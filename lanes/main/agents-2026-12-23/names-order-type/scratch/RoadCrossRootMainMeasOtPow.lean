import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumRec
import Mathlib.Data.List.Lex
import Mathlib.Order.WithBot

/-!
# ω^A for a linear order A, on lists

`Pw A`: the finite nonincreasing lists over A in the lexicographic order. This is the order ω^A of the literature on well-ordering principles; A is any linear order.

* `Pw.map`, `Pw.map_lt`: an increasing map A → B gives one from ω^A to ω^B, for all linear orders.
* `Onto φ β`: φ is increasing and its values are exactly the ordinals below β. `Onto.pw`: then `Pw A` is mapped in this way onto ω^β. `Onto.prod`: the same for the
  lexicographic product with a new least element, onto β·(1 + γ).
* `type_pw`: **for a well-order A the order type of `Pw A` is ω^(type A)**.
-/

namespace LogicUnity.CrossRepo.MainMeasOt
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm sm_lt)

set_option autoImplicit false

universe u v w

/-- **ω^A**: finite nonincreasing lists, in the lexicographic order. -/
abbrev Pw (A : Type v) [LinearOrder A] : Type v := {L : List A // L.Pairwise (· ≥ ·)}

section Map
variable {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]

theorem lex_cons {a b : A} {L L' : List A} : a :: L < b :: L' ↔ a < b ∨ a = b ∧ L < L' := List.cons_lt_cons_iff

/-- An increasing map keeps the lexicographic order. No well-foundedness is used. -/
theorem map_lt {f : A → B} (hf : StrictMono f) : ∀ {L L' : List A}, L.map f < L'.map f ↔ L < L'
  | [], [] => iff_of_false (lt_irrefl _) (lt_irrefl _)
  | [], _ :: _ => iff_of_true (List.nil_lt_cons _ _) (List.nil_lt_cons _ _)
  | _ :: _, [] => iff_of_false (List.not_lt_nil _) (List.not_lt_nil _)
  | a :: L, b :: L' => by rw [List.map_cons, List.map_cons, lex_cons, lex_cons, hf.lt_iff_lt, hf.injective.eq_iff, map_lt hf]

/-- The map ω^A → ω^B. -/
def Pw.map {f : A → B} (hf : StrictMono f) : Pw A ↪o Pw B :=
  OrderEmbedding.ofStrictMono (fun L => ⟨L.1.map f, List.pairwise_map.mpr (L.2.imp fun h => hf.monotone h)⟩) fun _ _ h => (map_lt hf).mpr h
end Map

/-! ### Values -/

/-- φ is increasing and its values are the ordinals below β. -/
def Onto {A : Type v} [LinearOrder A] (φ : A → Ordinal.{w}) (β : Ordinal.{w}) : Prop := StrictMono φ ∧ ∀ δ, δ < β ↔ ∃ a, φ a = δ

section Onto
variable {A : Type v} [LinearOrder A] {φ : A → Ordinal.{w}} {β : Ordinal.{w}}

omit [LinearOrder A] in
theorem sm_small {γ : Ordinal.{w}} : ∀ L : List A, (∀ x ∈ L, φ x < γ) → sm φ L < ω ^ γ
  | [], _ => opow_pos _ omega0_pos
  | x :: L, H => isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (H x (by simp))) (sm_small L fun y hy => H y (by simp [hy]))

theorem sm_strict (hφ : StrictMono φ) : ∀ {L L' : List A}, L.Pairwise (· ≥ ·) → L'.Pairwise (· ≥ ·) → L < L' → sm φ L < sm φ L'
  | _, [], _, _, h => absurd h (List.not_lt_nil _)
  | [], b :: L', _, _, _ => (opow_pos _ omega0_pos).trans_le (le_self_add : ω ^ φ b ≤ _)
  | a :: L, b :: L', d, d', h => by
    rcases lex_cons.mp h with l | ⟨e, l⟩
    · refine lt_of_lt_of_le (sm_small (γ := φ b) (a :: L) fun x hx => hφ ?_) (le_self_add : ω ^ φ b ≤ _)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact l
      · exact ((List.pairwise_cons.mp d).1 x hx).trans_lt l
    · rw [sm, sm, e]
      exact (add_lt_add_iff_left _).mpr (sm_strict hφ (List.pairwise_cons.mp d).2 (List.pairwise_cons.mp d').2 l)

/-- Every ordinal below ω^β is the value of a nonincreasing list. -/
theorem sm_onto (h : Onto φ β) (δ : Ordinal.{w}) : δ < ω ^ β → ∃ L : List A, L.Pairwise (· ≥ ·) ∧ sm φ L = δ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro hδ
    by_cases z : δ = 0
    · exact ⟨[], List.Pairwise.nil, z.symm⟩
    have low : ω ^ log ω δ ≤ δ := opow_log_le_self ω z
    have up : δ < ω ^ Order.succ (log ω δ) := lt_opow_succ_log_self one_lt_omega0 δ
    have e : ω ^ log ω δ + (δ - ω ^ log ω δ) = δ := Ordinal.add_sub_cancel_of_le low
    have lt : δ - ω ^ log ω δ < δ := by
      refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun q => absurd up (not_lt.mpr ?_)
      rw [q] at e
      rw [opow_succ]
      refine (Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun c hc => ?_
      obtain ⟨n, rfl⟩ := lt_omega0.mp hc
      clear hc
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.add_comm n 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact ((add_le_add_iff_left _).mpr ih).trans e.le
    obtain ⟨a, ha⟩ := (h.2 _).mp ((lt_opow_iff_log_lt one_lt_omega0 z).mp hδ)
    obtain ⟨L, d, k⟩ := ih _ lt (lt.trans hδ)
    refine ⟨a :: L, List.pairwise_cons.mpr ⟨fun b hb => ?_, d⟩, by rw [sm, k, ha, e]⟩
    refine h.1.le_iff_le.mp (not_lt.mp fun c => absurd (k ▸ lt.trans up) (not_lt.mpr ?_))
    have : ω ^ φ b ≤ sm φ L := by
      clear k d
      induction L with
      | nil => exact absurd hb List.not_mem_nil
      | cons x L ih =>
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_self_add
        · exact (ih hb).trans le_add_self
    exact (opow_le_opow_right omega0_pos (Order.succ_le_of_lt (ha ▸ c))).trans this

/-- **From A to ω^A.** -/
theorem Onto.pw (h : Onto φ β) : Onto (fun L : Pw A => sm φ L.1) (ω ^ β) :=
  ⟨fun L L' l => sm_strict h.1 L.2 L'.2 l, fun δ => ⟨fun hδ => have ⟨L, d, e⟩ := sm_onto h δ hδ; ⟨⟨L, d⟩, e⟩, fun ⟨L, e⟩ => e ▸ sm_small L.1 fun a _ => (h.2 _).mpr ⟨a, rfl⟩⟩⟩

theorem onto_nat : Onto (fun n : ℕ => (n : Ordinal.{w})) ω := ⟨fun _ _ h => Nat.cast_lt.mpr h, fun _ => lt_omega0.trans ⟨fun ⟨n, e⟩ => ⟨n, e.symm⟩, fun ⟨n, e⟩ => ⟨n, e.symm⟩⟩⟩

/-- The place in the order with a new least element. -/
noncomputable def place (φ : A → Ordinal.{w}) : WithBot A → Ordinal.{w}
  | ⊥ => 0
  | (a : A) => 1 + φ a

theorem Onto.bot (h : Onto φ β) : Onto (place φ) (1 + β) := by
  constructor
  · intro a b l
    induction a using WithBot.recBotCoe with
    | bot =>
      induction b using WithBot.recBotCoe with
      | bot => exact absurd l (lt_irrefl _)
      | coe b => exact zero_lt_one.trans_le (le_self_add : 1 ≤ 1 + φ b)
    | coe a =>
      induction b using WithBot.recBotCoe with
      | bot => exact absurd l not_lt_bot
      | coe b => exact (add_lt_add_iff_left 1).mpr (h.1 (WithBot.coe_lt_coe.mp l))
  · intro δ
    constructor
    · intro l
      by_cases z : δ = 0
      · exact ⟨⊥, z.symm⟩
      have e : 1 + (δ - 1) = δ := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr z)
      rw [← e, add_lt_add_iff_left] at l
      obtain ⟨a, ha⟩ := (h.2 _).mp l
      exact ⟨(a : WithBot A), by change 1 + φ a = δ; rw [ha, e]⟩
    · rintro ⟨a, rfl⟩
      induction a using WithBot.recBotCoe with
      | bot => exact zero_lt_one.trans_le le_self_add
      | coe a => exact (add_lt_add_iff_left 1).mpr ((h.2 _).mpr ⟨a, rfl⟩)

/-- **The lexicographic product.** -/
theorem Onto.prod {B : Type u} [LinearOrder B] {ψ : B → Ordinal.{w}} {γ : Ordinal.{w}} (h : Onto φ β) (k : Onto ψ γ) :
    Onto (fun p : A ×ₗ B => γ * φ (ofLex p).1 + ψ (ofLex p).2) (γ * β) := by
  have step {x y : Ordinal.{w}} (l : x < y) {d : Ordinal.{w}} (hd : d < γ) : γ * x + d < γ * y := by
    refine ((add_lt_add_iff_left _).mpr hd).trans_le ?_
    rw [← mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt l) _
  constructor
  · intro p q l
    rcases Prod.Lex.lt_iff.mp l with l | ⟨e, l⟩
    · exact (step (h.1 l) ((k.2 _).mpr ⟨_, rfl⟩)).trans_le le_self_add
    · change γ * φ (ofLex p).1 + _ < γ * φ (ofLex q).1 + _
      rw [e]; exact (add_lt_add_iff_left _).mpr (k.1 l)
  · intro δ
    constructor
    · intro l
      have g : γ ≠ 0 := fun z => by rw [z, zero_mul] at l; exact not_lt_zero l
      obtain ⟨a, ha⟩ := (h.2 (δ / γ)).mp ((Ordinal.lt_mul_iff_div_lt g).mp l)
      obtain ⟨b, hb⟩ := (k.2 (δ % γ)).mp (Ordinal.mod_lt _ g)
      exact ⟨toLex (a, b), by change γ * φ a + ψ b = δ; rw [ha, hb, Ordinal.div_add_mod]⟩
    · rintro ⟨p, rfl⟩
      exact step ((h.2 _).mpr ⟨_, rfl⟩) ((k.2 _).mpr ⟨_, rfl⟩)
end Onto

/-! ### Order types -/

theorem Onto.wf {A : Type v} [LinearOrder A] {φ : A → Ordinal.{w}} {β : Ordinal.{w}} (h : Onto φ β) : WellFoundedLT A := h.1.wellFoundedLT

/-- A well-order is mapped onto its type. -/
theorem onto_type (A : Type u) [LinearOrder A] [WellFoundedLT A] : Onto (fun a : A => typein (α := A) (· < ·) a) (typeLT A) :=
  ⟨fun _ _ l => (typein_lt_typein (· < ·)).mpr l, fun _ => ⟨fun l => typein_surj (· < ·) l, fun ⟨a, e⟩ => e ▸ typein_lt_type (· < ·) a⟩⟩

theorem Onto.type {A : Type u} [LinearOrder A] [WellFoundedLT A] {φ : A → Ordinal.{u}} {β : Ordinal.{u}} (h : Onto φ β) : typeLT A = β := by
  rw [← type_toType β]
  let e : A ≃o Set.Iio β := h.1.orderIso.trans (OrderIso.setCongr _ _ (Set.ext fun δ => (h.2 δ).symm))
  exact type_eq.mpr ⟨(e.trans Ordinal.ToType.mk).toRelIsoLT⟩

/-- **The order type of ω^A.** -/
theorem type_pw (A : Type u) [LinearOrder A] [WellFoundedLT A] [WellFoundedLT (Pw A)] : typeLT (Pw A) = ω ^ typeLT A := (onto_type A).pw.type

instance (A : Type u) [LinearOrder A] [WellFoundedLT A] : WellFoundedLT (Pw A) := (onto_type A).pw.wf

end LogicUnity.CrossRepo.MainMeasOt

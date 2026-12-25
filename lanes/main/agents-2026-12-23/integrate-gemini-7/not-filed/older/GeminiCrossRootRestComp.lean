import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.GeminiCrossRootRestDecide
import LogicUnity.CrossRepo.GeminiCrossRootRestDecide2

/-!
# CROSS-ROOT: Mathlib-Computable Decision Procedure for `RestK` and `OrdR`

Resolves `RoadCrossRoot.Open.RestDecided` (`BLOCKED-OPUS56` item #14) by constructing a total
Mathlib-computable boolean predicate `restKB : Pat → Bool` (`Computable restKB`) with
`∀ P, restKB P = true ↔ RestK P`, yielding:
* `restK_computable : ComputablePred RestK`
* `restDecided : RoadCrossRoot.Open.RestDecided`
* `ordR_test` (a single partial recursive test deciding `OrdR` on every valid ranked tape).
-/

set_option maxHeartbeats 400000

namespace LogicUnity.CrossRepo.GeminiCrossRootRestComp

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.CrossRepo.GeminiCrossRootRestDecide
open LogicUnity.CrossRepo.GeminiCrossRootRestDecide2
open Encodable Primcodable
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (backOK back_split)
open RawFrozenSuffixCopy RawIsolatedProduct Mixed.Normal
open BOGainMultiplication (stub)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section A: `Primcodable (SegE Unit)`, `Primcodable (SegE ι)` (`[Full ι]`), and core `@[rcomp]`/`@[rcomb]` lemmas -/

private theorem ups4 (t : ℕ) : ∃ a b, Nat.pair a b = t ∧ a ≤ t ∧ b ≤ t :=
  ⟨t.unpair.1, t.unpair.2, Nat.pair_unpair t, Nat.unpair_left_le t, Nat.unpair_right_le t⟩

/-! ### `SegE Unit` -/

noncomputable def segUCode : SegE Unit → ℕ
  | .atom () => 0
  | .cat a b => 3 * Nat.pair (segUCode a) (segUCode b) + 1
  | .rep a m => 3 * Nat.pair (segUCode a) m + 2
  | .cap a => 3 * segUCode a + 3

theorem segU_inj : Function.Injective segUCode := by
  intro x
  induction x with
  | atom i =>
    intro y h; cases i; cases y with
    | atom j => cases j; rfl
    | _ => simp only [segUCode] at h; omega
  | cat a b iha ihb =>
    intro y h; cases y with
    | cat a2 b2 =>
      simp only [segUCode] at h
      have hp : Nat.pair (segUCode a) (segUCode b) = Nat.pair (segUCode a2) (segUCode b2) := by omega
      have ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [iha h1, ihb h2]
    | _ => simp only [segUCode] at h; omega
  | rep a m iha =>
    intro y h; cases y with
    | rep a2 m2 =>
      simp only [segUCode] at h
      have hp : Nat.pair (segUCode a) m = Nat.pair (segUCode a2) m2 := by omega
      have ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [iha h1, h2]
    | _ => simp only [segUCode] at h; omega
  | cap a iha =>
    intro y h; cases y with
    | cap a2 =>
      simp only [segUCode] at h
      exact congrArg SegE.cap (iha (by omega))
    | _ => simp only [segUCode] at h; omega

theorem segU_surj : Function.Surjective segUCode := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · exact ⟨.atom (), h0.symm⟩
    let t := (n - 1) / 3
    let j := (n - 1) % 3
    have hnj : n = 3 * t + 1 + j ∧ j < 3 := ⟨by omega, by omega⟩
    by_cases hj0 : j = 0
    · obtain ⟨a0, b0, hab, ha, hb⟩ := ups4 t
      obtain ⟨xa, hxa⟩ := ih a0 (by omega)
      obtain ⟨xb, hxb⟩ := ih b0 (by omega)
      exact ⟨.cat xa xb, by simp only [segUCode, hxa, hxb, hab]; omega⟩
    by_cases hj1 : j = 1
    · obtain ⟨a0, m0, ham, ha, _⟩ := ups4 t
      obtain ⟨xa, hxa⟩ := ih a0 (by omega)
      exact ⟨.rep xa m0, by simp only [segUCode, hxa, ham]; omega⟩
    · obtain ⟨xa, hxa⟩ := ih t (by omega)
      exact ⟨.cap xa, by simp only [segUCode, hxa]; omega⟩

noncomputable instance : Primcodable (SegE Unit) := ofCode segUCode ⟨segU_inj, segU_surj⟩
instance : Full (SegE Unit) := ofCode_full ⟨segU_inj, segU_surj⟩

/-! ### `SegE ι` for `[Full ι]` -/

noncomputable def segECode {ι : Type} [Primcodable ι] [Full ι] : SegE ι → ℕ
  | .atom i => 4 * encode i
  | .cat a b => 4 * Nat.pair (segECode a) (segECode b) + 1
  | .rep a m => 4 * Nat.pair (segECode a) m + 2
  | .cap a => 4 * segECode a + 3

theorem segE_inj {ι : Type} [Primcodable ι] [Full ι] : Function.Injective (segECode : SegE ι → ℕ) := by
  intro x
  induction x with
  | atom i =>
    intro y h; cases y with
    | atom j =>
      simp only [segECode] at h
      exact congrArg SegE.atom (encode_injective (by omega))
    | _ => simp only [segECode] at h; omega
  | cat a b iha ihb =>
    intro y h; cases y with
    | cat a2 b2 =>
      simp only [segECode] at h
      have hp : Nat.pair (segECode a) (segECode b) = Nat.pair (segECode a2) (segECode b2) := by omega
      have ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [iha h1, ihb h2]
    | _ => simp only [segECode] at h; omega
  | rep a m iha =>
    intro y h; cases y with
    | rep a2 m2 =>
      simp only [segECode] at h
      have hp : Nat.pair (segECode a) m = Nat.pair (segECode a2) m2 := by omega
      have ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      rw [iha h1, h2]
    | _ => simp only [segECode] at h; omega
  | cap a iha =>
    intro y h; cases y with
    | cap a2 =>
      simp only [segECode] at h
      exact congrArg SegE.cap (iha (by omega))
    | _ => simp only [segECode] at h; omega

theorem segE_surj {ι : Type} [Primcodable ι] [Full ι] : Function.Surjective (segECode : SegE ι → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let t := n / 4
    let j := n % 4
    by_cases h0 : j = 0
    · obtain ⟨i, hi⟩ := Full.surj (α := ι) t
      exact ⟨.atom i, by simp only [segECode, hi]; omega⟩
    by_cases h1 : j = 1
    · obtain ⟨a0, b0, hab, ha, hb⟩ := ups4 t
      obtain ⟨xa, hxa⟩ := ih a0 (by omega)
      obtain ⟨xb, hxb⟩ := ih b0 (by omega)
      exact ⟨.cat xa xb, by simp only [segECode, hxa, hxb, hab]; omega⟩
    by_cases h2 : j = 2
    · obtain ⟨a0, m0, ham, ha, _⟩ := ups4 t
      obtain ⟨xa, hxa⟩ := ih a0 (by omega)
      exact ⟨.rep xa m0, by simp only [segECode, hxa, ham]; omega⟩
    · obtain ⟨xa, hxa⟩ := ih t (by omega)
      exact ⟨.cap xa, by simp only [segECode, hxa]; omega⟩

noncomputable instance {ι : Type} [Primcodable ι] [Full ι] : Primcodable (SegE ι) :=
  ofCode segECode ⟨segE_inj, segE_surj⟩
instance {ι : Type} [Primcodable ι] [Full ι] : Full (SegE ι) :=
  ofCode_full ⟨segE_inj, segE_surj⟩

/-! ### Uniform view/cases for any `[Primcodable (SegE ι)]` via a small helper class -/

abbrev segEV (ι : Type) : Type := ι ⊕ (SegE ι × SegE ι) ⊕ (SegE ι × ℕ) ⊕ SegE ι

def segEMk {ι : Type} : segEV ι → SegE ι
  | .inl i => .atom i
  | .inr (.inl (a, b)) => .cat a b
  | .inr (.inr (.inl (a, m))) => .rep a m
  | .inr (.inr (.inr a)) => .cap a

def segEView {ι : Type} : SegE ι → segEV ι
  | .atom i => .inl i
  | .cat a b => .inr (.inl (a, b))
  | .rep a m => .inr (.inr (.inl (a, m)))
  | .cap a => .inr (.inr (.inr a))

theorem segE_mkview {ι : Type} (t : SegE ι) : segEMk (segEView t) = t := by cases t <;> rfl
theorem segE_viewmk {ι : Type} (v : segEV ι) : segEView (segEMk v) = v := by
  rcases v with i | ⟨a, b⟩ | ⟨a, m⟩ | a <;> rfl

class SegEComp (ι : Type) [Primcodable ι] [Primcodable (SegE ι)] : Prop where
  mk_comp : Computable (segEMk : segEV ι → SegE ι)

instance : SegEComp Unit := ⟨by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e' := fun v : segEV Unit => match v with
    | .inl _ => 0
    | .inr (.inl (a, b)) => 3 * Nat.pair (encode a) (encode b) + 1
    | .inr (.inr (.inl (a, m))) => 3 * Nat.pair (encode a) m + 2
    | .inr (.inr (.inr a)) => 3 * encode a + 3) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨⟩ | ⟨a, b⟩ | ⟨a, m⟩ | a <;> rfl⟩

instance {ι : Type} [Primcodable ι] [Full ι] : SegEComp ι := ⟨by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e' := fun v : segEV ι => match v with
    | .inl i => 4 * encode i
    | .inr (.inl (a, b)) => 4 * Nat.pair (encode a) (encode b) + 1
    | .inr (.inr (.inl (a, m))) => 4 * Nat.pair (encode a) m + 2
    | .inr (.inr (.inr a)) => 4 * encode a + 3) ?_ fun v _ => ?_
  · rc
  · rcases v with i | ⟨a, b⟩ | ⟨a, m⟩ | a <;> rfl⟩

theorem segE_view_comp {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable (segEView : SegE ι → segEV ι) :=
  inv_comp SegEComp.mk_comp segE_viewmk segE_mkview

@[rcomp] theorem segE_atom {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable fun i : ι => (SegE.atom i : SegE ι) := by
  have h : Computable fun i : ι => (.inl i : segEV ι) := by comp
  exact SegEComp.mk_comp.comp h

@[rcomp] theorem segE_cat {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable fun p : SegE ι × SegE ι => (SegE.cat p.1 p.2 : SegE ι) := by
  have h : Computable fun p : SegE ι × SegE ι => (.inr (.inl p) : segEV ι) := by comp
  exact SegEComp.mk_comp.comp h

@[rcomp] theorem segE_rep {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable fun p : SegE ι × ℕ => (SegE.rep p.1 p.2 : SegE ι) := by
  have h : Computable fun p : SegE ι × ℕ => (.inr (.inr (.inl p)) : segEV ι) := by comp
  exact SegEComp.mk_comp.comp h

@[rcomp] theorem segE_cap {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable fun a : SegE ι => (SegE.cap a : SegE ι) := by
  have h : Computable fun a : SegE ι => (.inr (.inr (.inr a)) : segEV ι) := by comp
  exact SegEComp.mk_comp.comp h

def segE_d0 {ι : Type} : SegE ι → Option ι | .atom i => some i | _ => none
def segE_d1 {ι : Type} : SegE ι → Option (SegE ι × SegE ι) | .cat a b => some (a, b) | _ => none
def segE_d2 {ι : Type} : SegE ι → Option (SegE ι × ℕ) | .rep a m => some (a, m) | _ => none
def segE_d3 {ι : Type} : SegE ι → Option (SegE ι) | .cap a => some a | _ => none

theorem segE_d0_comp {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable (segE_d0 : SegE ι → Option ι) := by
  have h : Computable fun v : segEV ι => (match v with | .inl x => some x | _ => none : Option ι) := by comp
  exact (h.comp segE_view_comp).of_eq fun t => by cases t <;> rfl
theorem segE_d1_comp {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable (segE_d1 : SegE ι → Option (SegE ι × SegE ι)) := by
  have h : Computable fun v : segEV ι => (match v with | .inr (.inl x) => some x | _ => none : Option (SegE ι × SegE ι)) := by comp
  exact (h.comp segE_view_comp).of_eq fun t => by cases t <;> rfl
theorem segE_d2_comp {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable (segE_d2 : SegE ι → Option (SegE ι × ℕ)) := by
  have h : Computable fun v : segEV ι => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (SegE ι × ℕ)) := by comp
  exact (h.comp segE_view_comp).of_eq fun t => by cases t <;> rfl
theorem segE_d3_comp {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable (segE_d3 : SegE ι → Option (SegE ι)) := by
  have h : Computable fun v : segEV ι => (match v with | .inr (.inr (.inr x)) => some x | _ => none : Option (SegE ι)) := by comp
  exact (h.comp segE_view_comp).of_eq fun t => by cases t <;> rfl

@[rcomb] theorem RC.segECases {β γ σ τ ι : Type} [Primcodable β] [Primcodable γ] [Primcodable σ]
    [Primcodable τ] [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι]
    {F : β → τ} {I : γ → Prop} {R : γ → β → Prop} {t : γ → SegE ι}
    {f0 : γ → ι → σ} {f1 : γ → SegE ι → SegE ι → σ} {f2 : γ → SegE ι → ℕ → σ} {f3 : γ → SegE ι → σ}
    (h : RC F I R t)
    (h0 : RC F (fun p : γ × ι => I p.1 ∧ t p.1 = .atom p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (SegE ι × SegE ι) => I p.1 ∧ t p.1 = .cat p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (SegE ι × ℕ) => I p.1 ∧ t p.1 = .rep p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2)
    (h3 : RC F (fun p : γ × SegE ι => I p.1 ∧ t p.1 = .cap p.2) (fun p => R p.1) fun p => f3 p.1 p.2) :
    RC F I R fun c => SegE.casesOn (motive := fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) := by
  refine RC.step (o := fun c => segE_d0 (t c)) (f := f0) ((h.app segE_d0_comp).mono fun c hc => hc)
    (h0.mono fun p hp => ⟨hp.1, by obtain ⟨c, x⟩ := p; have := hp.2; revert this; cases t c <;> simp [segE_d0]⟩) ?_
    (fun c x _ e => by revert e; cases t c <;> simp [segE_d0]; rintro rfl; rfl)
  refine RC.step (o := fun c => segE_d1 (t c)) (f := fun c p => f1 c p.1 p.2) ((h.app segE_d1_comp).mono fun c hc => hc.1)
    (h1.mono fun p hp => ⟨hp.1.1, by obtain ⟨c, x⟩ := p; have := hp.2; revert this; cases t c <;> simp [segE_d1]; rintro rfl; simp⟩) ?_
    (fun c x _ e => by revert e; cases t c <;> simp [segE_d1]; rintro rfl; rfl)
  refine RC.step (o := fun c => segE_d2 (t c)) (f := fun c p => f2 c p.1 p.2) ((h.app segE_d2_comp).mono fun c hc => hc.1.1)
    (h2.mono fun p hp => ⟨hp.1.1.1, by obtain ⟨c, x⟩ := p; have := hp.2; revert this; cases t c <;> simp [segE_d2]; rintro rfl; simp⟩) ?_
    (fun c x _ e => by revert e; cases t c <;> simp [segE_d2]; rintro rfl; rfl)
  refine RC.step (o := fun c => segE_d3 (t c)) (f := f3) ((h.app segE_d3_comp).mono fun c hc => hc.1.1.1)
    (h3.mono fun p hp => ⟨hp.1.1.1.1, by obtain ⟨c, x⟩ := p; have := hp.2; revert this; cases t c <;> simp [segE_d3]⟩) ?_
    (fun c x _ e => by revert e; cases t c <;> simp [segE_d3]; rintro rfl; rfl)
  exact RC.absurd fun c hc => by revert hc; cases t c <;> simp [segE_d0, segE_d1, segE_d2, segE_d3]

@[simp] def segESize {ι : Type} : SegE ι → ℕ
  | .atom _ => 0
  | .cat a b => segESize a + segESize b + 1
  | .rep a _ => segESize a + 1
  | .cap a => segESize a + 1

instance {ι : Type} : Sz (SegE ι) := ⟨segESize⟩
@[simp] theorem segESz_atom {ι : Type} (i : ι) : tsz (SegE.atom i : SegE ι) = 0 := rfl
@[simp] theorem segESz_cat {ι : Type} (a b : SegE ι) : tsz (SegE.cat a b : SegE ι) = tsz a + tsz b + 1 := rfl
@[simp] theorem segESz_rep {ι : Type} (a : SegE ι) (m : ℕ) : tsz (SegE.rep a m : SegE ι) = tsz a + 1 := rfl
@[simp] theorem segESz_cap {ι : Type} (a : SegE ι) : tsz (SegE.cap a : SegE ι) = tsz a + 1 := rfl

@[rcomb] theorem r_Calc_many {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ]
    {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
    {f0 : γ → ℕ → Pat} {a1 a2 : γ → ℕ}
    (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F I R a1) (h2 : RC F I R a2) :
    RC F I R fun c => Calc.many (f0 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1)
      fun p => Calc.many (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h

@[rcomb] theorem r_SegE_den {β γ τ ι : Type} [Primcodable β] [Primcodable γ] [Primcodable τ]
    [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι]
    {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
    {f0 : γ → ι → ℕ → Pat} {a1 : γ → SegE ι} {a2 : γ → ℕ}
    (h0 : RC F (fun p : γ × ι × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2)
    (h1 : RC F I R a1) (h2 : RC F I R a2) :
    RC F I R fun c => SegE.den (f0 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (SegE ι × ℕ) => I p.1) (fun p => R p.1)
      fun p => SegE.den (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => tsz p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h

@[rcomb] theorem r_Calc_Gen_wd {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ]
    {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
    {a0 : γ → ℕ} {f1 : γ → Pat → Option Gen.Desc} {f2 : γ → ℕ → Pat} {a3 a4 : γ → ℕ} {a5 : γ → Pat}
    (h0 : RC F I R a0)
    (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2)
    (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) :
    RC F I R fun c => Calc.Gen.wd (a0 c) (f1 c) (f2 c) (a3 c) (a4 c) (a5 c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ × ℕ × Pat) => I p.1) (fun p => R p.1)
      fun p => Calc.Gen.wd p.2.1 (f1 p.1) (f2 p.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h0.pair (h3.pair (h4.pair h5)))) (fun _ h => h) fun _ _ _ h => h

@[rcomb] theorem r_Calc_Gen_climb {β γ τ σ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] [Primcodable σ]
    {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
    {f0 : γ → ℕ → Bool} {f1 : γ → ℕ → Option σ} {a2 a3 : γ → ℕ}
    (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F I R a2) (h3 : RC F I R a3) :
    RC F I R fun c => Calc.Gen.climb (f0 c) (f1 c) (a2 c) (a3 c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1)
      fun p => Calc.Gen.climb (f0 p.1) (f1 p.1) p.2.1 p.2.2 := by
    rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h2.pair h3)) (fun _ h => h) fun _ _ _ h => h

def segOfNatU : ℕ → ℕ → SegE Unit
  | 0, _ => .atom ()
  | f + 1, c =>
    if c % 4 == 0 then .atom ()
    else if c % 4 == 1 then .cat (segOfNatU f (c / 4).unpair.1) (segOfNatU f (c / 4).unpair.2)
    else if c % 4 == 2 then .rep (segOfNatU f (c / 4).unpair.1) (c / 4).unpair.2
    else .cap (segOfNatU f (c / 4))

theorem segOfNatU_eq : ∀ f c, segOfNatU f c = SegE.ofNat (fun _ => ()) f c
  | 0, _ => rfl
  | f + 1, c => by
    unfold segOfNatU SegE.ofNat
    have h0 := segOfNatU_eq f (c / 4).unpair.1
    have h1 := segOfNatU_eq f (c / 4).unpair.2
    have h2 := segOfNatU_eq f (c / 4)
    rcases (show c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 by omega) with h | h | h | h <;>
      simp [h, h0, h1, h2]

@[rcomp] theorem c_segOfNatU : Computable fun p : ℕ × ℕ => segOfNatU p.1 p.2 := by
  comp_rec fun p => p.1

@[rceq] theorem rceq_SegE_ofNat_unit (f c : ℕ) : SegE.ofNat (fun _ => ()) f c = segOfNatU f c :=
  (segOfNatU_eq f c).symm

@[rcomp] theorem c_Src_ofNat : Computable fun p : ℕ × ℕ => Src.ofNat p.1 p.2 := by
  comp_rec fun p => p.1

@[rcomp] theorem c_SegE_ht : Computable fun e : SegE Unit => e.ht := by comp_rec fun e => tsz e
@[rcomp] theorem c_segBySz {ι : Type} [Primcodable ι] [Primcodable (SegE ι)] [SegEComp ι] :
    Computable fun p : List ι × ℕ => segBySz p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_srcsBySize : Computable fun n : ℕ => srcsBySize n := by comp_rec fun n => n
@[rcomp] theorem c_segCode : Computable fun e : SegE Unit => segCode e := by comp_rec fun e => tsz e
@[rcomp] theorem c_Src_code : Computable fun s : Src => Src.code s := by comp_rec fun s => tsz s
@[rcomp] theorem c_compLeaf : Computable compLeaf := by
  have h : Computable fun P : Pat => compLeaf P := by comp
  exact h
@[rcomp] theorem c_readG : Computable fun p : ℕ × ℕ × Pat => readG p.1 p.2.1 p.2.2 := by
  comp_rec fun p => p.2.1
@[rcomp] theorem c_indexTwin : Computable fun p : Pat × ℕ => indexTwin p.1 p.2 := by comp
@[rcomp] theorem c_readTwin : Computable fun p : Pat × ℕ => readTwin p.1 p.2 := by comp
@[rcomp] theorem c_exprTwin : Computable fun p : Pat × ℕ => exprTwin p.1 p.2 := by comp
@[rcomp] theorem c_twiceTwin : Computable fun p : Pat × ℕ => twiceTwin p.1 p.2 := by comp
@[rcomp] theorem c_indexFuel : Computable fun P : Pat => indexFuel P := by comp
@[rcomp] theorem c_readFuel : Computable fun P : Pat => readFuel P := by comp
@[rcomp] theorem c_exprFuel : Computable fun P : Pat => exprFuel P := by comp
@[rcomp] theorem c_twiceFuel : Computable fun P : Pat => twiceFuel P := by comp

/-! ## Section B: Total computable `CompositeInput` testing, naming, and rank comparison -/

noncomputable def findOpt {α σ : Type} (p : α → ℕ → Option σ) (b : α → Bool)
    (h : ∀ a, b a = true → ∃ n, (p a n).isSome = true) (a : α) : Option σ :=
  if e : b a = true then p a (Nat.find (h a e)) else none

theorem findOpt_comp {α σ : Type} [Primcodable α] [Primcodable σ]
    {p : α → ℕ → Option σ} (hp : Computable fun x : α × ℕ => p x.1 x.2)
    {b : α → Bool} (hb : Computable b)
    (h : ∀ a, b a = true → ∃ n, (p a n).isSome = true) :
    Computable (findOpt p b h) := by
  refine search_comp hp hb (fun a e => ?_) (fun a e => ?_)
  · refine ⟨Nat.find (h a e), ?_, ?_, fun m hm => Bool.eq_false_iff.mpr (Nat.find_min (h a e) hm)⟩
    · simp only [findOpt, dif_pos e]
    · simp only [findOpt, dif_pos e]; exact Nat.find_spec (h a e)
  · simp only [findOpt]
    rw [dif_neg (by rw [e]; exact Bool.false_ne_true)]

theorem findOpt_some {α σ : Type} {p : α → ℕ → Option σ} {b : α → Bool}
    {h : ∀ a, b a = true → ∃ n, (p a n).isSome = true} {a : α} (e : b a = true) :
    ∃ x n, findOpt p b h a = some x ∧ p a n = some x := by
  have hs := Nat.find_spec (h a e)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨x, Nat.find (h a e), by simp only [findOpt, dif_pos e, hx], hx⟩

theorem compositeInput_to_ordK {P : Pat} (h : CompositeInput P) : OrdK P := by
  have hc : JointInput (fun Q => compLeaf Q = true) P := compositeInput_iff_cls.mp h
  exact hc.mono fun Q hQ => by
    have h1 : BaseComp Q := compLeaf_iff.mp hQ
    rcases h1 with h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inl h1)))

theorem compositeInput_named {P : Pat} (h : CompositeInput P) : NamedC tabS P :=
  (compositeInput_to_ordK h).named

noncomputable def compTestOpt {α : Type} (b : α → Bool) (f : α → Pat)
    (h : ∀ a, b a = true → Valid (f a) ∧ Ranked (f a)) : α → Option Bool :=
  findOpt (fun a k => askB compLeaf k (f a)) b fun a e =>
    let ⟨hv, hr⟩ := h a e
    askB_halts hv hr

theorem compTestOpt_comp {α : Type} [Primcodable α] {b : α → Bool} {f : α → Pat}
    (hb : Computable b) (hf : Computable f)
    (h : ∀ a, b a = true → Valid (f a) ∧ Ranked (f a)) :
    Computable (compTestOpt b f h) := by
  refine findOpt_comp ?_ hb _
  exact (ask_computable c_compLeaf).comp (.snd) (hf.comp .fst)

noncomputable def compTestOf {α : Type} (b : α → Bool) (f : α → Pat)
    (h : ∀ a, b a = true → Valid (f a) ∧ Ranked (f a)) (a : α) : Bool :=
  (compTestOpt b f h a).getD false

theorem compTestOf_comp {α : Type} [Primcodable α] {b : α → Bool} {f : α → Pat}
    (hb : Computable b) (hf : Computable f)
    (h : ∀ a, b a = true → Valid (f a) ∧ Ranked (f a)) :
    Computable (compTestOf b f h) := by
  have ho : Computable (compTestOpt b f h) := compTestOpt_comp hb hf h
  have hd : Computable fun o : Option Bool => o.getD false := by comp
  exact hd.comp ho

theorem compTestOf_iff {α : Type} {b : α → Bool} {f : α → Pat}
    {h : ∀ a, b a = true → Valid (f a) ∧ Ranked (f a)} {a : α} (e : b a = true) :
    compTestOf b f h a = true ↔ CompositeInput (f a) := by
  unfold compTestOf compTestOpt
  obtain ⟨r, k, hfo, hpk⟩ := findOpt_some (p := fun a k => askB compLeaf k (f a))
    (h := fun a e => askB_halts (h a e).1 (h a e).2) e
  rw [hfo, Option.getD_some, compositeInput_iff_cls]
  cases r with
  | true => exact ⟨fun _ => askB_in k hpk, fun _ => rfl⟩
  | false => exact ⟨fun h => (by cases h), fun hc => absurd hpk (askB_cls hc k)⟩

theorem comp_and {α : Type} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a && g a :=
  (show Computable fun p : Bool × Bool => p.1 && p.2 by comp).comp (hf.pair hg)

noncomputable def nameOf {α : Type} (b : α → Bool) (f : α → Pat)
    (h : ∀ a, b a = true → NamedC tabS (f a)) : α → Option CutAddr :=
  findOpt (fun a k => nameCl tabS k (f a)) b fun a e =>
    let ⟨N, hN⟩ := nameCl_halts tabS_ok (h a e)
    ⟨N, hN N le_rfl⟩

theorem nameOf_comp {α : Type} [Primcodable α] {b : α → Bool} {f : α → Pat}
    (hb : Computable b) (hf : Computable f)
    (h : ∀ a, b a = true → NamedC tabS (f a)) :
    Computable (nameOf b f h) := by
  refine findOpt_comp ?_ hb _
  exact nameCl_computable.comp (.snd) (hf.comp .fst)

theorem nameOf_spec {α : Type} {b : α → Bool} {f : α → Pat}
    {h : ∀ a, b a = true → NamedC tabS (f a)} {a : α} (e : b a = true) :
    ∃ i, nameOf b f h a = some i ∧ ∃ x, HasRankRaw (f a) x ∧ denotesE epsStep i x := by
  unfold nameOf
  obtain ⟨i, k, hfo, hpk⟩ := findOpt_some (p := fun a k => nameCl tabS k (f a))
    (h := fun a e => let ⟨N, hN⟩ := nameCl_halts tabS_ok (h a e); ⟨N, hN N le_rfl⟩) e
  exact ⟨i, hfo, (nameCl_sound tabS_ok hpk).2⟩

def cmpOpt (o1 o2 : Option CutAddr) : Option Ordering :=
  o1.bind fun i => o2.map fun j => Walk.cmpE epsStep i j

@[rcomp] theorem c_cmpOpt : Computable fun p : Option CutAddr × Option CutAddr => cmpOpt p.1 p.2 := by
  comp

def ltOpt (o1 o2 : Option CutAddr) : Bool := cmpOpt o1 o2 == some .lt
def leOpt (o1 o2 : Option CutAddr) : Bool := cmpOpt o1 o2 == some .lt || cmpOpt o1 o2 == some .eq

@[rcomp] theorem c_ltOpt : Computable fun p : Option CutAddr × Option CutAddr => ltOpt p.1 p.2 := by comp
@[rcomp] theorem c_leOpt : Computable fun p : Option CutAddr × Option CutAddr => leOpt p.1 p.2 := by comp

theorem ltOpt_iff {o1 o2 : Option CutAddr} {i j : CutAddr} {x y : O}
    (h1 : o1 = some i) (h2 : o2 = some j) (d1 : denotesE epsStep i x) (d2 : denotesE epsStep j y) :
    ltOpt o1 o2 = true ↔ x < y := by
  subst h1; subst h2
  simp only [ltOpt, cmpOpt, Option.bind_some, Option.map_some, beq_iff_eq, Option.some.injEq]
  exact (Walk.cmpE_spec epsilon_jump d1 d2).eq_lt

theorem leOpt_iff {o1 o2 : Option CutAddr} {i j : CutAddr} {x y : O}
    (h1 : o1 = some i) (h2 : o2 = some j) (d1 : denotesE epsStep i x) (d2 : denotesE epsStep j y) :
    leOpt o1 o2 = true ↔ x ≤ y := by
  subst h1; subst h2
  simp only [leOpt, cmpOpt, Option.bind_some, Option.map_some, Bool.or_eq_true, beq_iff_eq,
    Option.some.injEq]
  have hc := Walk.cmpE_spec epsilon_jump d1 d2
  rw [hc.eq_lt, hc.eq_eq, le_iff_lt_or_eq]

/-! ## Section C: Computable boolean predicates for all 18 non-twin-limit clauses -/

def selfClosingB (P : Pat) : Bool :=
  (List.range P.length).any fun m =>
    decide (P = stem ++ closeAt (pb epsStep m) (movePosition epsStep (slot (pb epsStep m))))

@[rcomp] theorem c_selfClosingB : Computable selfClosingB := by
  have h : Computable fun P : Pat => selfClosingB P := by comp
  exact h

theorem selfClosingB_iff (P : Pat) : selfClosingB P = true ↔ SelfClosing P := by
  rw [selfClosing_iff]
  simp only [selfClosingB, List.any_eq_true, List.mem_range, decide_eq_true_iff]

def chainedB (U : Pat) : Bool :=
  (List.range U.length).any (fun m => decide (U = pb epsStep m)) ||
  (srcsBySize U.length).any fun s =>
    (List.range U.length).any fun m =>
      (List.range (U.length + 1)).any fun k =>
        decide (0 < k) && s.lv4.isSome && decide (U = gBase s m k)

@[rcomp] theorem c_chainedB : Computable chainedB := by
  have h : Computable fun U : Pat => chainedB U := by comp
  exact h

theorem chainedB_iff (U : Pat) : chainedB U = true ↔ Chained U := by
  rw [chained_iff]
  simp only [chainedB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_iff, and_assoc]

def goodBaseB (U : Pat) : Bool :=
  recognized epsStep (stem ++ U) ||
  (srcsBySize U.length).any (fun s => s.lv4.isSome && decide (U = s.im4 epsStep)) ||
  chainedB U

@[rcomp] theorem c_goodBaseB : Computable goodBaseB := by
  have h : Computable fun U : Pat => goodBaseB U := by comp
  exact h

theorem goodBaseB_iff (U : Pat) : goodBaseB U = true ↔ ∃ n, goodBase U n = true := by
  rw [exists_goodBase_iff, ← chainedB_iff]
  simp only [goodBaseB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff,
    or_assoc]

def genBaseB (U : Pat) : Bool :=
  (readG (rowsFuel U.length) (U.length + 1) U).isSome

@[rcomp] theorem c_genBaseB : Computable genBaseB := by
  have h : Computable fun U : Pat => genBaseB U := by comp
  exact h

theorem genBaseB_iff (U : Pat) : genBaseB U = true ↔ GenBase U := by
  rw [genBase_iff]; rfl

def chainInB (P : Pat) : Bool :=
  (chainedB (baseOf P) &&
    (srcsBySize P.length).any fun p =>
      (srcsBySize P.length).any fun q =>
        (segBySz (none :: (srcsBySize P.length).map some) P.length).any fun e =>
          p.lv4.isSome && q.lv4.isSome &&
          decide (P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))))) ||
  (chainedB (baseOf P) &&
    (segBySz [()] P.length).any fun e =>
      decide (P = stem ++ closeAt (baseOf P) (e.den (fun _ => epsStep) (slot (baseOf P))))) ||
  (chainedB (baseOf P).dropLast && decide (P = stem ++ innRows (baseOf P).dropLast)) ||
  (List.range P.length).any fun m =>
    chainedB ((P.drop 3).take m) &&
    (srcsBySize P.length).any fun p =>
      (srcsBySize P.length).any fun q =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = stem ++ innGRows ((P.drop 3).take m) p q)

@[rcomp] theorem c_chainInB : Computable chainInB := by
  have h : Computable fun P : Pat => chainInB P := by comp
  exact h

theorem chainInB_iff (P : Pat) : chainInB P = true ↔ ChainIn P := by
  rw [chainIn_iff]
  simp only [chainInB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_iff, chainedB_iff, and_assoc, or_assoc]

def readInB (P : Pat) : Bool :=
  (genBaseB (baseOf P) || chainedB (baseOf P)) &&
  (srcsBySize P.length).any fun p =>
    p.lv4.isSome &&
    decide (P = stem ++ closeAt (baseOf P)
      (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (baseOf P))))

@[rcomp] theorem c_readInB : Computable readInB := by
  have h : Computable fun P : Pat => readInB P := by comp
  exact h

theorem readInB_iff (P : Pat) : readInB P = true ↔ ReadIn P := by
  rw [readIn_iff]
  simp only [readInB, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_iff,
    genBaseB_iff, chainedB_iff]

def lvLeB (p : Src) (m : ℕ) : Bool :=
  match p.lv4 with
  | none => false
  | some mp => decide (mp ≤ m)

@[rcomp] theorem c_lvLeB : Computable fun x : Src × ℕ => lvLeB x.1 x.2 := by comp

theorem lvLeB_iff (p : Src) (m : ℕ) : lvLeB p m = true ↔ ∃ mp, p.lv4 = some mp ∧ mp ≤ m := by
  unfold lvLeB
  cases h : p.lv4 with
  | none => simp
  | some mp => simp

def innerCB (P : Pat) : Bool :=
  let L := (baseOf P).dropLast.length
  (List.range (L + 1)).any (fun m => decide (P = innerTape (gBase .seed m 0))) ||
  (srcsBySize L).any fun p =>
    (List.range (L + 1)).any fun m =>
      (List.range (L + 1)).any fun k =>
        lvLeB p m && decide (P = innerTape (gBase p m k))

@[rcomp] theorem c_innerCB : Computable innerCB := by
  have h : Computable fun P : Pat => innerCB P := by comp
  exact h

theorem innerCB_iff (P : Pat) : innerCB P = true ↔ InnerC P := by
  rw [innerC_iff]
  simp only [innerCB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_iff, lvLeB_iff]
  constructor
  · rintro (h | ⟨p, hp, m, hm, k, hk, ⟨mp, hmp, hle⟩, hP⟩)
    · exact .inl h
    · exact .inr ⟨p, hp, m, hm, k, hk, mp, hmp, hle, hP⟩
  · rintro (h | ⟨p, hp, m, hm, k, hk, mp, hmp, hle, hP⟩)
    · exact .inl h
    · exact .inr ⟨p, hp, m, hm, k, hk, ⟨mp, hmp, hle⟩, hP⟩

def epsCB (P : Pat) : Bool :=
  let L := (baseOf P).length
  (segBySz [()] P.length).any fun e =>
    (List.range (L + 1)).any (fun m =>
      decide (P = stem ++ closeAt (gBase .seed m 0) (e.den (fun _ => epsStep) (slot (gBase .seed m 0))))) ||
    (srcsBySize L).any fun p =>
      (List.range (L + 1)).any fun m =>
        (List.range (L + 1)).any fun k =>
          lvLeB p m &&
          decide (P = stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k))))

@[rcomp] theorem c_epsCB : Computable epsCB := by
  have h : Computable fun P : Pat => epsCB P := by comp
  exact h

theorem epsCB_iff (P : Pat) : epsCB P = true ↔ EpsC P := by
  rw [epsC_iff]
  simp only [epsCB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_iff, lvLeB_iff]
  constructor
  · rintro ⟨e, he, h | ⟨p, hp, m, hm, k, hk, ⟨mp, hmp, hle⟩, hP⟩⟩
    · exact ⟨e, he, .inl h⟩
    · exact ⟨e, he, .inr ⟨p, hp, m, hm, k, hk, mp, hmp, hle, hP⟩⟩
  · rintro ⟨e, he, h | ⟨p, hp, m, hm, k, hk, mp, hmp, hle, hP⟩⟩
    · exact ⟨e, he, .inl h⟩
    · exact ⟨e, he, .inr ⟨p, hp, m, hm, k, hk, ⟨mp, hmp, hle⟩, hP⟩⟩

private theorem indexTwin_valid_ranked {P : Pat} (h : (indexTwin P (indexFuel P)).isSome = true) :
    Valid ((indexTwin P (indexFuel P)).getD []) ∧ Ranked ((indexTwin P (indexFuel P)).getD []) := by
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp h
  rw [hQ, Option.getD_some]
  obtain ⟨c, hc⟩ := firstSome_some hQ
  exact indexTry_valid_ranked hc

noncomputable def indexClosingB (P : Pat) : Bool :=
  (indexTwin P (indexFuel P)).isSome &&
  compTestOf (fun P => (indexTwin P (indexFuel P)).isSome)
    (fun P => (indexTwin P (indexFuel P)).getD []) (fun _ h => indexTwin_valid_ranked h) P

@[rcomp] theorem c_indexClosingB : Computable indexClosingB := by
  have hb : Computable fun P : Pat => (indexTwin P (indexFuel P)).isSome := by comp
  have hf : Computable fun P : Pat => (indexTwin P (indexFuel P)).getD [] := by comp
  have hc : Computable (compTestOf (fun P => (indexTwin P (indexFuel P)).isSome)
    (fun P => (indexTwin P (indexFuel P)).getD []) (fun _ h => indexTwin_valid_ranked h)) :=
    compTestOf_comp hb hf _
  exact comp_and hb hc

theorem indexClosingB_iff (P : Pat) : indexClosingB P = true ↔ IndexClosing P := by
  unfold indexClosingB IndexClosing
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hs
    have hcomp := (compTestOf_iff (b := fun P => (indexTwin P (indexFuel P)).isSome) (f := fun P => (indexTwin P (indexFuel P)).getD []) hs).mp hc
    rw [hQ, Option.getD_some] at hcomp
    exact ⟨indexFuel P, Q, hQ, hcomp⟩
  · rintro ⟨n, Q, hn, hcomp⟩
    have hQ := (indexTwin_exists_iff P Q).mp ⟨n, hn⟩
    have hs : (indexTwin P (indexFuel P)).isSome = true := by rw [hQ]; rfl
    refine ⟨hs, (compTestOf_iff (b := fun P => (indexTwin P (indexFuel P)).isSome) (f := fun P => (indexTwin P (indexFuel P)).getD []) hs).mpr ?_⟩
    rw [hQ, Option.getD_some]
    exact hcomp

private theorem readTwin_valid_ranked {P : Pat} (h : (readTwin P (readFuel P)).isSome = true) :
    Valid ((readTwin P (readFuel P)).getD []) ∧ Ranked ((readTwin P (readFuel P)).getD []) := by
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp h
  rw [hQ, Option.getD_some]
  obtain ⟨c, hc⟩ := firstSome_some hQ
  exact readTry_valid_ranked hc

noncomputable def readerClosingB (P : Pat) : Bool :=
  (readTwin P (readFuel P)).isSome &&
  compTestOf (fun P => (readTwin P (readFuel P)).isSome)
    (fun P => (readTwin P (readFuel P)).getD []) (fun _ h => readTwin_valid_ranked h) P

@[rcomp] theorem c_readerClosingB : Computable readerClosingB := by
  have hb : Computable fun P : Pat => (readTwin P (readFuel P)).isSome := by comp
  have hf : Computable fun P : Pat => (readTwin P (readFuel P)).getD [] := by comp
  have hc : Computable (compTestOf (fun P => (readTwin P (readFuel P)).isSome)
    (fun P => (readTwin P (readFuel P)).getD []) (fun _ h => readTwin_valid_ranked h)) :=
    compTestOf_comp hb hf _
  exact comp_and hb hc

theorem readerClosingB_iff (P : Pat) : readerClosingB P = true ↔ ReaderClosing P := by
  unfold readerClosingB ReaderClosing
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hs
    have hcomp := (compTestOf_iff (b := fun P => (readTwin P (readFuel P)).isSome) (f := fun P => (readTwin P (readFuel P)).getD []) hs).mp hc
    rw [hQ, Option.getD_some] at hcomp
    exact ⟨readFuel P, Q, hQ, hcomp⟩
  · rintro ⟨n, Q, hn, hcomp⟩
    have hQ := (readTwin_exists_iff P Q).mp ⟨n, hn⟩
    have hs : (readTwin P (readFuel P)).isSome = true := by rw [hQ]; rfl
    refine ⟨hs, (compTestOf_iff (b := fun P => (readTwin P (readFuel P)).isSome) (f := fun P => (readTwin P (readFuel P)).getD []) hs).mpr ?_⟩
    rw [hQ, Option.getD_some]
    exact hcomp

private theorem exprTwin_valid_ranked {P : Pat} (h : (exprTwin P (exprFuel P)).isSome = true) :
    Valid ((exprTwin P (exprFuel P)).getD []) ∧ Ranked ((exprTwin P (exprFuel P)).getD []) := by
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp h
  rw [hQ, Option.getD_some]
  obtain ⟨c, hc⟩ := firstSome_some hQ
  exact exprTry_valid_ranked hc

noncomputable def exprClosingB (P : Pat) : Bool :=
  (exprTwin P (exprFuel P)).isSome &&
  compTestOf (fun P => (exprTwin P (exprFuel P)).isSome)
    (fun P => (exprTwin P (exprFuel P)).getD []) (fun _ h => exprTwin_valid_ranked h) P

@[rcomp] theorem c_exprClosingB : Computable exprClosingB := by
  have hb : Computable fun P : Pat => (exprTwin P (exprFuel P)).isSome := by comp
  have hf : Computable fun P : Pat => (exprTwin P (exprFuel P)).getD [] := by comp
  have hc : Computable (compTestOf (fun P => (exprTwin P (exprFuel P)).isSome)
    (fun P => (exprTwin P (exprFuel P)).getD []) (fun _ h => exprTwin_valid_ranked h)) :=
    compTestOf_comp hb hf _
  exact comp_and hb hc

theorem exprClosingB_iff (P : Pat) : exprClosingB P = true ↔ ExprClosing P := by
  unfold exprClosingB ExprClosing
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hs
    have hcomp := (compTestOf_iff (b := fun P => (exprTwin P (exprFuel P)).isSome) (f := fun P => (exprTwin P (exprFuel P)).getD []) hs).mp hc
    rw [hQ, Option.getD_some] at hcomp
    exact ⟨exprFuel P, Q, hQ, hcomp⟩
  · rintro ⟨n, Q, hn, hcomp⟩
    have hQ := (exprTwin_exists_iff P Q).mp ⟨n, hn⟩
    have hs : (exprTwin P (exprFuel P)).isSome = true := by rw [hQ]; rfl
    refine ⟨hs, (compTestOf_iff (b := fun P => (exprTwin P (exprFuel P)).isSome) (f := fun P => (exprTwin P (exprFuel P)).getD []) hs).mpr ?_⟩
    rw [hQ, Option.getD_some]
    exact hcomp

def innerGB (P : Pat) : Bool :=
  decide (P = innerTape (baseOf P).dropLast) &&
  (describe (epsStep 5) (stem ++ (baseOf P).dropLast)).isSome

@[rcomp] theorem c_innerGB : Computable innerGB := by
  have h : Computable fun P : Pat => innerGB P := by comp
  exact h

theorem innerGB_iff (P : Pat) : innerGB P = true ↔ InnerG P := by
  rw [innerG_iff]; simp [innerGB]

def innerWB (P : Pat) : Bool :=
  (List.range (P.length + 1)).any fun m =>
    (srcsBySize P.length).any fun p =>
      (srcsBySize P.length).any fun q =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = innerTapeG ((P.drop 3).take m) p q) &&
        recognized epsStep (stem ++ (P.drop 3).take m)

@[rcomp] theorem c_innerWB : Computable innerWB := by
  have h : Computable fun P : Pat => innerWB P := by comp
  exact h

theorem innerWB_iff (P : Pat) : innerWB P = true ↔ InnerW P := by
  rw [innerW_iff]
  simp only [innerWB, Bool.and_eq_true, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_iff, and_assoc]

def epsGB (P : Pat) : Bool :=
  (describe (epsStep 5) (stem ++ baseOf P)).isSome &&
  (segBySz [()] P.length).any fun e =>
    decide (P = stem ++ closeAt (baseOf P) (e.den (fun _ => epsStep) (slot (baseOf P))))

@[rcomp] theorem c_epsGB : Computable epsGB := by
  have h : Computable fun P : Pat => epsGB P := by comp
  exact h

theorem epsGB_iff (P : Pat) : epsGB P = true ↔ EpsG P := by
  rw [epsG_iff]
  simp only [epsGB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff]

def fixGB (P : Pat) : Bool :=
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      (segBySz [()] P.length).any fun e =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))) &&
        (describe (epsStep 5) (stem ++ baseOf P)).any (fun w => fixedTest w p q)

@[rcomp] theorem c_fixGB : Computable fixGB := by
  have h : Computable fun P : Pat => fixGB P := by comp
  exact h

theorem fixGB_iff (P : Pat) : fixGB P = true ↔ FixG P := by
  rw [fixG_iff]
  simp only [fixGB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, and_assoc]

def move0EqB (o : Option Expr) (p q : Src) : Bool :=
  match o with
  | some (.move n u v _) =>
    (n == 0) && decide (cmpExpr u (form p.term) = .eq) && decide (cmpExpr v (form q.term) = .eq)
  | _ => false

@[rcomp] theorem c_move0EqB : Computable fun x : Option Expr × Src × Src => move0EqB x.1 x.2.1 x.2.2 := by
  comp

private theorem move0EqB_eq (o : Option Expr) (p q : Src) :
    move0EqB o p q =
      match o with
      | some (.move 0 u v _) =>
        decide (cmpExpr u (form p.term) = .eq) && decide (cmpExpr v (form q.term) = .eq)
      | _ => false := by
  cases o with
  | none => rfl
  | some e =>
    cases e with
    | move n u v c => cases n <;> rfl
    | _ => rfl

def sameGB (P : Pat) : Bool :=
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      (segBySz [()] P.length).any fun e =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))) &&
        move0EqB (describe (epsStep 5) (stem ++ baseOf P)) p q

@[rcomp] theorem c_sameGB : Computable sameGB := by
  have h : Computable fun P : Pat => sameGB P := by comp
  exact h

theorem sameGB_iff (P : Pat) : sameGB P = true ↔ SameG P := by
  rw [sameG_iff]
  simp only [sameGB, move0EqB_eq, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, and_assoc]
  rfl

def wordGB (P : Pat) : Bool :=
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      (segBySz (none :: (srcsBySize P.length).map some) P.length).any fun e =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P)))) &&
        move0EqB (describe (epsStep 5) (stem ++ baseOf P)) p q

@[rcomp] theorem c_wordGB : Computable wordGB := by
  have h : Computable fun P : Pat => wordGB P := by comp
  exact h

theorem wordGB_iff (P : Pat) : wordGB P = true ↔ WordG P := by
  rw [wordG_iff]
  simp only [wordGB, move0EqB_eq, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, and_assoc]
  rfl

def allWB (P : Pat) : Bool :=
  recognized epsStep (stem ++ baseOf P) &&
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      (segBySz (none :: (srcsBySize P.length).map some) P.length).any fun e =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))))

@[rcomp] theorem c_allWB : Computable allWB := by
  have h : Computable fun P : Pat => allWB P := by comp
  exact h

theorem allWB_iff (P : Pat) : allWB P = true ↔ AllW P := by
  rw [allW_iff]
  simp only [allWB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, and_assoc]


/-! ## Section D: Inlined `t`-elimination, `limBase`, layer-exit, and `closingG`/`exprG`/`indexG` reductions -/

/-! ## Section 1: Obstruction #2 — `t`-elimination -/

theorem gStep_pos (p q : Src) (j : ℕ) : 0 < (gStep p q j).length := by
  have h := gStep_len_ge p q j
  omega

/-- Every coefficient `b` satisfies `b ≤ level π εF b 0`. -/
theorem level_self_le_zero (π b : O) : b ≤ level π εF b 0 := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    refine le_of_forall_lt fun c hc => ?_
    have h1 : c ≤ level π εF c 0 := ih c hc
    have hpos : (0 : O) < level π εF b 0 := by
      have he : (ω : O) ^ level π εF b 0 = level π εF b 0 :=
        epsilon_jump.eps.atLevel epsilon_jump.normal π b 0
      rw [← he]
      exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have h2 : level π εF c 0 < level π εF c (level π εF b 0) :=
      (level_normal epsilon_jump.normal epsilon_jump.eps π c).strictMono hpos
    have h3 : level π εF c (level π εF b 0) = level π εF b 0 :=
      level_smaller epsilon_jump.normal epsilon_jump.eps π hc 0
    exact h1.trans_lt (h2.trans_eq h3)

/-- Any `level a εF b (offset ... zB + δ)` with `0 < δ` is an epsilon number `≥ coreBound`
and strictly above `b` and `zB`. -/
theorem twin_rank_props (a b : O) (m k : ℕ) {δ : O} (hδ : 0 < δ) :
    let G := level a εF b
    let zB := rB εF a m k
    let x := G (offset G zB + δ)
    (ω : O) ^ x = x ∧ coreBound ≤ x ∧ b < x ∧ zB < x := by
  intro G zB x
  have nG : IsNormal G := level_normal epsilon_jump.normal epsilon_jump.eps a b
  have eG : (ω : O) ^ x = x := epsilon_jump.eps.atLevel epsilon_jump.normal a b _
  have hzB_lt : zB < x := by
    have h1 : zB < nextOf G zB := (next_spec nG zB).1.1
    have h2 : nextOf G zB = G (offset G zB) := (offset_next nG zB).symm
    have h3 : G (offset G zB) < G (offset G zB + δ) :=
      nG.strictMono (lt_add_of_pos_right _ hδ)
    exact h1.trans (h2 ▸ h3)
  have hcore : coreBound ≤ x := by
    have h0 : coreBound ≤ zr εF (m + 1) := zr_mono epsilon_jump (Nat.zero_le (m + 1))
    have h1 : zr εF (m + 1) ≤ zB := rB_ge epsilon_jump a m k
    exact (h0.trans h1).trans hzB_lt.le
  have hb_lt : b < x := by
    have h0 : b ≤ G 0 := level_self_le_zero a b
    have h1 : G 0 < G (offset G zB + δ) :=
      nG.strictMono ((zero_le (a := offset G zB)).trans_lt (lt_add_of_pos_right _ hδ))
    exact h0.trans_lt h1
  exact ⟨eG, hcore, hb_lt, hzB_lt⟩

theorem gTwin_composite_iff {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k : ℕ) :
    CompositeInput (gTwin p q m k) ↔ ∃ n, Reaches (family epsStep n) (gTwin p q m k) := by
  have hb := gTwin_block lp lq m k
  have hp := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k Ordinal.omega0_pos
  exact compositeInput_block_iff hb hp.1 hp.2.1 (gTwin_case_limit p q m k)
    (gTwin_recognized_false p q m k)

theorem xTwin_composite_iff {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k h : ℕ) :
    CompositeInput (xTwin p q m k h) ↔ ∃ n, Reaches (family epsStep n) (xTwin p q m k h) := by
  have hb := xTwin_block lp lq m k h
  have hpos : (0 : O) < (ω : O) ^ (h + 1) := by
    rw [← Ordinal.opow_natCast]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hp := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k hpos
  have hstep := gStep_pos p q (slot (gBase p m k))
  exact compositeInput_block_iff hb hp.1 hp.2.1 (xTwin_case_limit p q m k h hstep)
    (xTwin_recognized_false p q m k h)

theorem iTwin_composite_iff {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) (m k : ℕ) :
    CompositeInput (iTwin p q r m k) ↔ ∃ n, Reaches (family epsStep n) (iTwin p q r m k) := by
  have hb := iTwin_block lp lq lr m k
  have hpos : (0 : O) < r.term.rank εF * ω := mul_pos (src_pos lr) Ordinal.omega0_pos
  have hp := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k hpos
  have hstep := gStep_pos p q (slot (gBase p m k))
  exact compositeInput_block_iff hb hp.1 hp.2.1 (iTwin_case_limit p q r m k hstep)
    (iTwin_recognized_false p q r m k)

/-- `Reaches (family epsStep n) (gTwin p q m k)` yields `CompositeInput` for `gBase` and every
finite sequence `gSeq p q m k t`. -/
theorem gTwin_reaches_sub {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    {m k n : ℕ} (hr : Reaches (family epsStep n) (gTwin p q m k)) :
    CompositeInput (stem ++ gBase p m k) ∧ ∀ t, CompositeInput (gSeq p q m k t) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  have hB : Block (gBase p m k) (rB εF (p.term.rank εF) m k) :=
    seqB_block epsilon_jump hV m k
  have hT : Block (closeAt (gBase p m k) (gStep p q (slot (gBase p m k)))) _ :=
    gTwin_block lp lq m k
  constructor
  · have hpre : stem ++ gBase p m k <+: gTwin p q m k := by
      unfold gTwin closingTape closeAt
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    have hrB : Reaches (family epsStep n) (stem ++ gBase p m k) :=
      hr.trans (reach_pre hT.root hpre
        (by rw [List.length_append, show stem.length = 3 from rfl]; omega))
    exact .old (Covered.path hrB)
  · intro t
    have hstep1 : Block (gBase p m k ++ gStep p q (slot (gBase p m k))) _ :=
      (linked_level hV hW epsilon_jump).step hB (rB_eps epsilon_jump _ m k) (seqB_len _ _ m k)
    have hchild := close_child hstep1 (gStep_pos p q (slot (gBase p m k))) t
    have hr1 : Reaches (family epsStep n)
        (stem ++ Product.sequence (gBase p m k) (gStep p q (slot (gBase p m k))) (2 ^ (t + 1))) :=
      hr.trans (Reaches.call ⟨t, hchild⟩)
    have hrt : Reaches (family epsStep n) (gSeq p q m k t) :=
      hr1.trans (reach_pre ((rootAt epsilon_jump n).1.reached hr1)
        ((List.prefix_append_right_inj stem).mpr
          (sequence_mono (Nat.lt_two_pow_self (n := t + 1)).le))
        (by unfold gSeq; rw [List.length_append, show stem.length = 3 from rfl]; omega))
    exact .old (Covered.path hrt)

/-- Normality of `G = level a εF b` eliminates `∃ t, z < rank (gSeq p q m k t)` in favor of
`z < rank (gTwin p q m k)`. -/
theorem exists_t_lt_gSeq_iff {a b z : O} (m k : ℕ) :
    (∃ t : ℕ, z < level a εF b (offset (level a εF b) (rB εF a m k) + t)) ↔
      z < level a εF b (offset (level a εF b) (rB εF a m k) + ω) := by
  set G := level a εF b
  set c := offset G (rB εF a m k)
  have nG : IsNormal G := level_normal epsilon_jump.normal epsilon_jump.eps a b
  constructor
  · rintro ⟨t, ht⟩
    exact ht.trans (nG.strictMono ((isNormal_add_right c).strictMono (Ordinal.natCast_lt_omega0 t)))
  · intro hz
    have hsup : G (c + ω) = ⨆ t : ℕ, G (c + t) := by
      have h1 : c + ω = ⨆ t : ℕ, (c + (t : O)) := by
        rw [← (isNormal_add_right c).map_iSup Ordinal.bddAbove_of_small,
          Ordinal.iSup_natCast]
      rw [h1, nG.map_iSup Ordinal.bddAbove_of_small]
    rw [hsup] at hz
    exact Ordinal.lt_iSup_iff.mp hz

/-- `CompositeInput (xTwin ...)` implies `CompositeInput (gTwin ...)` and hence `gBase`/`gSeq`. -/
theorem xTwin_implies_gTwin {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    {m k h : ℕ} (hc : CompositeInput (xTwin p q m k h)) :
    CompositeInput (gTwin p q m k) ∧ CompositeInput (stem ++ gBase p m k) ∧
      ∀ t, CompositeInput (gSeq p q m k t) := by
  obtain ⟨n, hr⟩ := (xTwin_composite_iff lp lq m k h).mp hc
  have hX := xTwin_block lp lq m k h
  have hpre : gTwin p q m k <+: xTwin p q m k h :=
    gTwin_prefix_xTwin p q m k h (gStep_pos p q (slot (gBase p m k)))
  have hrg : Reaches (family epsStep n) (gTwin p q m k) :=
    hr.trans (reach_pre hX.root hpre
      (by unfold gTwin closingTape; rw [List.length_append, show stem.length = 3 from rfl]; omega))
  exact ⟨.old (Covered.path hrg), gTwin_reaches_sub lp lq hrg⟩

/-- `CompositeInput (iTwin ...)` implies `CompositeInput (gTwin ...)` and hence `gBase`/`gSeq`. -/
theorem iTwin_implies_gTwin {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) {m k : ℕ} (hc : CompositeInput (iTwin p q r m k)) :
    CompositeInput (gTwin p q m k) ∧ CompositeInput (stem ++ gBase p m k) ∧
      ∀ t, CompositeInput (gSeq p q m k t) := by
  obtain ⟨n, hr⟩ := (iTwin_composite_iff lp lq lr m k).mp hc
  have hI := iTwin_block lp lq lr m k
  have hpre : gTwin p q m k <+: iTwin p q r m k :=
    gTwin_prefix_iTwin p q r m k (gStep_pos p q (slot (gBase p m k)))
  have hrg : Reaches (family epsStep n) (gTwin p q m k) :=
    hr.trans (reach_pre hI.root hpre
      (by unfold gTwin closingTape; rw [List.length_append, show stem.length = 3 from rfl]; omega))
  exact ⟨.old (Covered.path hrg), gTwin_reaches_sub lp lq hrg⟩

/-! ## Section 2: Obstruction #1 — `limBase p m` and Layer-Exit Upper Bound -/

/-- The limit tape realizing `limRank (p.term.rank εF) m = ⨆ k, rB εF a m k`. -/
def limBase (p : Src) (m : ℕ) : Pat :=
  stem ++ closeAt (pb epsStep m)
    (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))

/-- The supremum of the reading-base ranks at position rank `a` and level `m`. -/
noncomputable def limRank (a : O) (m : ℕ) : O := ⨆ k : ℕ, rB εF a m k

theorem rB_mono (a : O) (m : ℕ) {j k : ℕ} (h : j ≤ k) : rB εF a m j ≤ rB εF a m k := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    simp only [rB]
    rw [Function.iterate_succ_apply']
    unfold sliding afterAt
    exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a _) _).1.1.le

theorem limRank_eq_pow (a : O) (m : ℕ) :
    (⨆ k : ℕ, rB εF a m (2 ^ (k + 1))) = limRank a m := by
  apply le_antisymm
  · exact ciSup_le fun k => le_ciSup Ordinal.bddAbove_of_small (2 ^ (k + 1))
  · exact ciSup_le fun k =>
      (rB_mono a m (Nat.le_trans (Nat.le_succ k) (Nat.lt_two_pow_self (n := k + 1)).le)).trans
        (le_ciSup Ordinal.bddAbove_of_small k)

theorem limBase_block {p : Src} (lp : p.lv4.isSome = true) (m : ℕ) :
    Block (closeAt (pb epsStep m)
      (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))))
      (limRank (p.term.rank εF) m) := by
  obtain ⟨hV, _⟩ := src_base lp
  have h := Block.close
    (hV.position.read epsilon_jump (pb_block epsilon_jump m) (zr_eps epsilon_jump (m + 1))
      (pb_len epsStep m))
    ((hV.position.toFrames.reader epsilon_jump.toSegment).pos (slot_gt (pb_len epsStep m)))
    (fun k => hV.position.copies epsilon_jump (pb_block epsilon_jump m)
      (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m) (2 ^ (k + 1)))
  change Block _ (⨆ k : ℕ, rB εF (p.term.rank εF) m (2 ^ (k + 1))) at h
  rwa [limRank_eq_pow] at h

/-- `InPlace V X` implies `Reaches (stem ++ V) (stem ++ X)`. -/
theorem inPlace_reaches {V X : Pat} (d : InPlace V X) :
    ∀ {b : O}, Block V b → Reaches (stem ++ V) (stem ++ X) := by
  induction d with
  | refl _ => intro _ _; exact Reaches.refl _
  | @pre V W X pw _ ih =>
    intro _ k
    obtain ⟨Y, rfl⟩ := pw
    have r1 := reach_pre k.root ((List.prefix_append_right_inj stem).mpr (List.prefix_append W Y))
      (by rw [List.length_append, show stem.length = 3 from rfl]; omega)
    have rw := k.root.reached r1
    obtain ⟨c, rc⟩ := rw.ranked
    exact r1.trans (ih ⟨(Linked.cat.mp k.linked).1, rw, rc⟩)
  | @upper D W X t hi e _ ih =>
    intro _ k
    obtain ⟨_, s0, lk⟩ := lay_m (pivot := 0) (pb_block epsilon_jump 0) k hi e
    have r1 : Reaches (stem ++ (D ++ [t])) (stem ++ W) := Reaches.call ⟨0, s0⟩
    have rw := k.root.reached r1
    obtain ⟨c, rc⟩ := rw.ranked
    exact r1.trans (ih ⟨lk, rw, rc⟩)
  | @node D W X p m lo fit e _ ih =>
    intro _ k
    obtain ⟨_, kD, _⟩ := k.prefix
    obtain ⟨_, s0, lk⟩ := lay_e (pivot := 0) (pb_block epsilon_jump 0)
      kD.root.valid kD.linked lo fit e
    have r1 : Reaches (stem ++ (D ++ [nodeRow p (slot D)])) (stem ++ W) := Reaches.call ⟨m, s0⟩
    have rw := k.root.reached r1
    obtain ⟨c, rc⟩ := rw.ranked
    exact r1.trans (ih ⟨lk, rw, rc⟩)

/-- `limBase p m` is in place in `pb epsStep (m + 1)` whenever `p.lv4 = some mp` with `mp ≤ m`. -/
theorem limBase_inplace {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    InPlace (pb epsStep (m + 1))
      (closeAt (pb epsStep m)
        (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨hV, _, _, dV, _⟩ := Src.spec4 epsilon_jump p mp hp
  rw [pb_succ epsilon_jump]
  refine frames_inplace epsilon_jump (pb_block epsilon_jump m) (zr_eps epsilon_jump (m + 1))
    (pb_len epsStep m) hV (pb_keep epsilon_jump hm dV) ?_
  refine .pre ((List.prefix_append_right_inj _).mpr
    (extend_prefix (atBlock (Src.im4 epsStep p)) epsStep (Src.im4 epsStep p) (slot (pb epsStep m)))) ?_
  rw [extend_eq, cap_eq]
  exact .refl _

theorem limBase_composite {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    CompositeInput (limBase p m) :=
  .old (Covered.path (reached_of_inplace epsilon_jump (m + 1) (limBase_inplace hp hm)))

/-- `limRank a m ≤ zr εF (m + 2)` whenever `p.lv4 = some mp` and `mp ≤ m`. -/
theorem limRank_le_zr {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    limRank (p.term.rank εF) m ≤ zr εF (m + 2) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  have hr := inPlace_reaches (limBase_inplace hp hm) (pb_block epsilon_jump (m + 1))
  obtain ⟨xs, hw⟩ := reach_walk hr
  obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk (pb_block epsilon_jump (m + 1)).rank hw
  have hreq := hasRankRaw_unique hrx (limBase_block lp m).rank
  exact hreq ▸ hxle

/-- Length-preserving / strictly-decreasing frozen-prefix lemma for `walk rawStep`. -/
theorem frozen_len {N B Q : Pat} {xs : List ℕ}
    (hN : Root N) (hB : B <+: N) (hw : walk rawStep N xs = some Q) :
    B <+: Q ∨ ∃ ys, ys.length ≤ xs.length ∧ (B ≠ N → ys.length < xs.length) ∧
      walk rawStep B ys = some Q := by
  induction xs generalizing N with
  | nil =>
    simp only [walk] at hw
    cases hw
    exact Or.inl hB
  | cons x xs ih =>
    simp only [walk] at hw
    cases hs : rawStep N x with
    | none => simp [hs] at hw
    | some N' =>
      simp only [hs] at hw
      by_cases hEq : B = N
      · subst hEq
        exact Or.inr ⟨x :: xs, le_rfl, fun h => (h rfl).elim, by simp [walk, hs, hw]⟩
      · have hlt : B.length < N.length := by
          rcases Nat.lt_or_ge B.length N.length with h | h
          · exact h
          · exact (hEq (hB.eq_of_length_le h)).elim
        have hBdrop : B <+: N.dropLast :=
          List.prefix_of_prefix_length_le hB (List.dropLast_prefix N)
            (by rw [List.length_dropLast]; omega)
        have hdrop : N.dropLast <+: N' :=
          RawStablePrefixAccess.stable_step_prefix hN.valid hN.stable ⟨x, hs⟩
        rcases ih (hN.child hs) (hBdrop.trans hdrop) hw with hpre | ⟨ys, hle, _, hwy⟩
        · exact Or.inl hpre
        · exact Or.inr ⟨ys, by simp; omega, fun _ => by simp; omega, hwy⟩

theorem seq_zero (U V : Pat) : Product.sequence U V 0 = U := by
  simp [Product.sequence, RawTransientClosure.copies]

theorem sh_zero_eq_id (c : ℕ) : sh c 0 = id := by
  funext x; unfold sh id; split_ifs <;> omega

theorem seq_one (U V : Pat) : Product.sequence U V 1 = U ++ V := by
  have hmap : mapRow (sh (slot U) 0) = id := by
    funext ⟨r, s⟩; simp [mapRow, sh_zero_eq_id]
  simp [Product.sequence, RawTransientClosure.copies, hmap]

/-- Every `Src.im4 T p` begins with `factorRows`. -/
theorem src_im4_factorRows (T : ℕ → Pat) (p : Src) : factorRows <+: Src.im4 T p := by
  cases p with
  | seed => exact List.prefix_refl _
  | mv p q =>
    simp only [Src.im4, img, seqB, pb]
    have h1 : factorRows <+: Product.sequence factorRows (movePosition T (slot factorRows))
        ((p.lv4.getD 0) + 1) := by
      rw [← seq_zero factorRows (movePosition T (slot factorRows))]
      exact sequence_mono (Nat.zero_le _)
    have h2 := sequence_mono
      (U := Product.sequence factorRows (movePosition T (slot factorRows)) ((p.lv4.getD 0) + 1))
      (V := Product.withReader (atBlock (Src.im4 T p)) T
        (slot (Product.sequence factorRows (movePosition T (slot factorRows)) ((p.lv4.getD 0) + 1))))
      (Nat.zero_le (Src.ht4 (Src.mv p q)))
    rw [seq_zero] at h2
    exact (h1.trans h2).trans (List.prefix_append _ _)

theorem factorRows_head : factorRows.head? = some (nodeRow 3 4) := rfl

/-- Position layer parameters over `pb epsStep m`. -/
def posPivot (m : ℕ) : ℕ :=
  slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) - 3

def posA (m : ℕ) : Pat :=
  pb epsStep m ++ Product.attach (atBlock []) epsStep (slot (pb epsStep m))

theorem posPivot_pos (m : ℕ) : 0 < posPivot m := by
  unfold posPivot
  rw [slot_eq, List.length_append]
  have h := pb_len epsStep m
  omega

theorem posPivot_lt_posA (m : ℕ) : posPivot m < (posA m).length := by
  unfold posPivot posA
  have hlen : (pb epsStep m ++ Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length =
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))).length + 2 := by
    rw [atBlock, extend_open, List.length_append]
    simp [Product.placed, arityPair, relabel]
  rw [slot_eq, hlen]
  omega

theorem posA_block (m : ℕ) : Block (posA m) (nextOf (firstLevel εF 1) (zr εF (m + 1))) :=
  (unit.position.atOne epsilon_jump).step (pb_block epsilon_jump m)
    (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)

theorem jump_mem_range {pivot d x : ℕ} (hpd : pivot ≤ d) :
    jump pivot d x < 3 ∨ jump pivot d x = 3 + pivot ∨ 4 + d ≤ jump pivot d x := by
  unfold jump
  by_cases hx3 : x = 3
  · rw [if_pos hx3, Nat.min_eq_left hpd]
    exact Or.inr (Or.inl rfl)
  · rw [if_neg hx3]
    unfold sh
    split_ifs with h4
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))

theorem jump_injective {pivot d : ℕ} (hp : 0 < pivot) (hpd : pivot ≤ d) :
    Function.Injective (jump pivot d) := by
  intro x y h
  unfold jump at h
  by_cases hx : x = 3 <;> by_cases hy : y = 3
  · omega
  · rw [if_pos hx, if_neg hy, Nat.min_eq_left hpd] at h
    unfold sh at h; split_ifs at h <;> omega
  · rw [if_neg hx, if_pos hy, Nat.min_eq_left hpd] at h
    unfold sh at h; split_ifs at h <;> omega
  · rw [if_neg hx, if_neg hy] at h
    unfold sh at h; split_ifs at h <;> omega

theorem relabel_entry_not_in_band {pivot d : ℕ} (hpd : pivot ≤ d)
    {D : Pat} {r : Row × ℕ} (hr : r ∈ relabel pivot d D) {x : ℕ} (hx : x ∈ r.1) :
    ¬ (3 ≤ x ∧ x < 3 + pivot) := by
  obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rcases jump_mem_range (x := y) hpd with h | h | h <;> omega

theorem mapRow_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (mapRow f) := by
  intro ⟨r1, s1⟩ ⟨r2, s2⟩ h
  simp only [mapRow, Prod.mk.injEq] at h
  exact Prod.ext (List.map_injective_iff.mpr hf h.1) h.2

/-- If `lay (posPivot m) (posA m) V <+: twin` and the entry right after it contains a value in
`[3, 3 + posPivot m)`, then every `lay (posPivot m) (posA m) D <+: twin` satisfies `D <+: V`
and `lay (posPivot m) (posA m) D ≠ twin`. -/
theorem lay_prefix_sub {m : ℕ} {V D twin : Pat}
    (hV : lay (posPivot m) (posA m) V <+: twin)
    (hnext : ∃ r, twin[(lay (posPivot m) (posA m) V).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m)
    (hD : lay (posPivot m) (posA m) D <+: twin) :
    D <+: V ∧ lay (posPivot m) (posA m) D ≠ twin := by
  have hp := posPivot_pos m
  have hpd := (posPivot_lt_posA m).le
  obtain ⟨r, hr_at, x, hx_mem, hx_lo, hx_hi⟩ := hnext
  have hlen_le : D.length ≤ V.length := by
    by_contra hgt
    push Not at hgt
    have hidx : (lay (posPivot m) (posA m) V).length < (lay (posPivot m) (posA m) D).length := by
      simp [lay_len]; omega
    have hget : twin[(lay (posPivot m) (posA m) V).length]? =
        (lay (posPivot m) (posA m) D)[(lay (posPivot m) (posA m) V).length]? := by
      obtain ⟨t, rfl⟩ := hD
      rw [List.getElem?_append_left hidx]
    rw [hr_at] at hget
    have hr_in : r ∈ relabel (posPivot m) (posA m).length D := by
      have hge : (stem ++ posA m).length ≤ (lay (posPivot m) (posA m) V).length := by
        rw [lay_len, List.length_append, show stem.length = 3 from rfl]; omega
      unfold lay at hget hge
      rw [List.getElem?_append_right hge] at hget
      exact List.mem_of_getElem? hget.symm
    exact relabel_entry_not_in_band hpd hr_in hx_mem ⟨hx_lo, hx_hi⟩
  have hlay_pre : lay (posPivot m) (posA m) D <+: lay (posPivot m) (posA m) V :=
    List.prefix_of_prefix_length_le hD hV (by simp [lay_len]; omega)
  have hrel_pre : relabel (posPivot m) (posA m).length D <+:
      relabel (posPivot m) (posA m).length V :=
    (List.prefix_append_right_inj (stem ++ posA m)).mp hlay_pre
  have hDV : D <+: V := by
    obtain ⟨t, ht⟩ := hrel_pre
    have htake : D = V.take D.length := by
      apply List.map_injective_iff.mpr (mapRow_injective (jump_injective hp hpd))
      rw [List.map_take]
      change relabel (posPivot m) (posA m).length D =
        (relabel (posPivot m) (posA m).length V).take D.length
      rw [← ht, List.take_left' (by simp [relabel])]
    rw [htake]
    exact List.take_prefix _ _
  have hne : lay (posPivot m) (posA m) D ≠ twin := by
    intro heq
    have hlt : (lay (posPivot m) (posA m) V).length < twin.length :=
      (List.getElem?_eq_some_iff.mp hr_at).1
    rw [← heq] at hlt
    simp [lay_len] at hlt
    omega
  exact ⟨hDV, hne⟩

/-- `gTwin p q m k` begins with `lay (posPivot m) (posA m) (Src.im4 epsStep p)` and its very next
entry contains a value in `[3, 3 + posPivot m)`. -/
theorem gTwin_lay_prefix (p q : Src) (m k : ℕ) :
    lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: gTwin p q m k ∧
    ∃ r, (gTwin p q m k)[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m := by
  have hp := posPivot_pos m
  have hpos_eq : lay (posPivot m) (posA m) (Src.im4 epsStep p) =
      stem ++ (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) :=
    (pos_lay epsStep (pb epsStep m) (Src.im4 epsStep p)).symm
  cases k with
  | zero =>
    have hpre_inscribe : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) <+: gTwin p q m 0 := by
      unfold gTwin closingTape closeAt gBase seqB
      rw [seq_zero]
      rw [← List.append_assoc stem]
      exact List.prefix_append _ _
    have hcoef : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) =
        lay (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3)
          (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))
          (Src.im4 epsStep q) := by
      unfold gStep
      exact coef_lay (atBlock (Src.im4 epsStep p)) epsStep (pb epsStep m) (Src.im4 epsStep q)
    have hlay_pre : lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: gTwin p q m 0 := by
      rw [hpos_eq]
      have h1 : stem ++ (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) <+:
          stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) := by
        rw [hcoef]; exact List.prefix_append _ _
      exact h1.trans hpre_inscribe
    refine ⟨hlay_pre, ?_⟩
    obtain ⟨tail, htail⟩ := src_im4_factorRows epsStep q
    have hq_cons : Src.im4 epsStep q = nodeRow 3 4 :: (factorRows.tail ++ tail) := by
      rw [← htail]; rfl
    set pw := slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3
    set bw := (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length
    have hpw_lt_pos : pw < posPivot m := by
      have hpair_pos : 0 < (pairAt (slot (pb epsStep m))
          (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)).length :=
        pair_frame.pos _ _
      show slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3 <
        slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) - 3
      simp only [slot_eq, List.length_append, Product.attach] at hpair_pos ⊢
      omega
    have hpw_le_bw : pw ≤ bw := by
      have h1 : posPivot m < (posA m).length := posPivot_lt_posA m
      have h2 : (posA m).length ≤ bw := by
        unfold posA bw
        rw [atBlock, atBlock, extend_open, extend_open]
        simp [Product.placed, relabel]
      omega
    refine ⟨mapRow (jump pw bw) (nodeRow 3 4), ?_, 3 + pw, ?_, by omega, by omega⟩
    · obtain ⟨rest, hrest⟩ := hpre_inscribe
      rw [← hrest, hcoef, hpos_eq]
      unfold lay
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by simp [relabel, hq_cons])]
      simp [relabel, hq_cons, bw]
    · simp only [mapRow, nodeRow, List.mem_map]
      refine ⟨3, by simp, ?_⟩
      simp [jump, Nat.min_eq_left hpw_le_bw]
  | succ k =>
    have hseq1 : Product.sequence (pb epsStep m)
        (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) 1 <+:
        gBase p m (k + 1) :=
      sequence_mono (Nat.succ_le_succ (Nat.zero_le k))
    have hbase_pre : stem ++ gBase p m (k + 1) <+: gTwin p q m (k + 1) := by
      unfold gTwin closingTape closeAt
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    have hwr_pre : stem ++ (pb epsStep m ++
        Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) <+:
        gTwin p q m (k + 1) := by
      have h1 : stem ++ Product.sequence (pb epsStep m)
          (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) 1 <+:
          stem ++ gBase p m (k + 1) :=
        (List.prefix_append_right_inj stem).mpr hseq1
      rw [seq_one] at h1
      exact h1.trans hbase_pre
    have hwr_eq : stem ++ (pb epsStep m ++
        Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) =
        lay (posPivot m) (posA m) (Src.im4 epsStep p) ++
          [readAt (slot (pb epsStep m)) (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
            (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length)] := by
      rw [hpos_eq]
      unfold Product.withReader
      simp only [List.append_assoc]
    have hlay_pre : lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: gTwin p q m (k + 1) := by
      rw [hwr_eq] at hwr_pre
      exact (List.prefix_append _ _).trans hwr_pre
    refine ⟨hlay_pre, ?_⟩
    obtain ⟨rest, hrest⟩ := hwr_pre
    rw [← hrest, hwr_eq, List.append_assoc]
    refine ⟨readAt (slot (pb epsStep m)) (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
      (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length),
      ?_, 3, by simp [readAt], le_rfl, by omega⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

/-- `stem ++ pb epsStep (m + 1)` is never a prefix of any tape extending `gTwin p q m k`. -/
theorem not_pb_succ_prefix {p q : Src} {m k : ℕ} {twin : Pat}
    (hpre : gTwin p q m k <+: twin) :
    ¬ (stem ++ pb epsStep (m + 1) <+: twin) := by
  intro hpb
  have hlay : lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: twin :=
    (gTwin_lay_prefix p q m k).1.trans hpre
  have hpb_eq : stem ++ pb epsStep (m + 1) =
      (stem ++ posA m) ++
        [readAt (slot (pb epsStep m))
          (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
          (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)] := by
    rw [pb_succ epsilon_jump]
    unfold movePosition posA
    simp only [List.append_assoc]
  have h1 : twin[(stem ++ posA m).length]? =
      some (readAt (slot (pb epsStep m))
        (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
        (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)) := by
    obtain ⟨rest, hrest⟩ := hpb
    rw [← hrest, hpb_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨tail, htail⟩ := src_im4_factorRows epsStep p
  have hp_cons : Src.im4 epsStep p = nodeRow 3 4 :: (factorRows.tail ++ tail) := by
    rw [← htail]; rfl
  have h2 : twin[(stem ++ posA m).length]? =
      some (mapRow (jump (posPivot m) (posA m).length) (nodeRow 3 4)) := by
    obtain ⟨rest, hrest⟩ := hlay
    rw [← hrest]
    unfold lay
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by simp [relabel, hp_cons])]
    simp [relabel, hp_cons]
  rw [h1] at h2
  have heq := Option.some.inj h2
  have hmem : 3 ∈ (mapRow (jump (posPivot m) (posA m).length) (nodeRow 3 4)).1 := by
    rw [← heq]; simp [readAt]
  have hrin : mapRow (jump (posPivot m) (posA m).length) (nodeRow 3 4) ∈
      relabel (posPivot m) (posA m).length (Src.im4 epsStep p) := by
    simp [relabel, hp_cons]
  exact relabel_entry_not_in_band (posPivot_lt_posA m).le hrin hmem ⟨le_rfl, by
    have := posPivot_pos m; omega⟩

/-- `family epsStep 0` is never a prefix of any tape extending `gTwin p q m k`. -/
theorem not_family0_prefix {p q : Src} {m k : ℕ} {twin : Pat}
    (hpre : gTwin p q m k <+: twin) :
    ¬ (family epsStep 0 <+: twin) := by
  intro hf0
  have hf0_eq : family epsStep 0 =
      (stem ++ pb epsStep 0) ++ [nodeRow (slot factorRows) (slot (pb epsStep 0))] := by
    have eq : family epsStep 0 = stem ++ closeAt factorRows (movePosition epsStep (slot factorRows)) := by
      rw [← cap_eq]; rfl
    rw [eq]
    unfold closeAt pb
    rw [seq_one]
    simp [List.append_assoc]
  have h1 : twin[(stem ++ pb epsStep 0).length]? =
      some (nodeRow (slot factorRows) (slot (pb epsStep 0))) := by
    obtain ⟨rest, hrest⟩ := hf0
    rw [← hrest, hf0_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hstub : (stem ++ pb epsStep 0) ++ [stub (slot (pb epsStep 0))] <+: twin := by
    cases m with
    | zero =>
      have hlay := (gTwin_lay_prefix p q 0 k).1.trans hpre
      have hA : stem ++ posA 0 <+: twin := (List.prefix_append _ _).trans hlay
      have hA_eq : stem ++ posA 0 =
          ((stem ++ pb epsStep 0) ++ [stub (slot (pb epsStep 0))]) ++
            ([nodeRow (slot (pb epsStep 0)) (slot (pb epsStep 0) + 1)] ++
              atBlock [] (slot (pb epsStep 0)) (slot (pb epsStep 0) + (epsStep (slot (pb epsStep 0))).length)) := by
        unfold posA Product.attach epsStep
        simp [List.append_assoc]
      rw [hA_eq] at hA
      exact (List.prefix_append _ _).trans hA
    | succ m =>
      have hpb1 : stem ++ pb epsStep 1 <+: twin := by
        have hm1 : pb epsStep 1 <+: pb epsStep (m + 1) := by
          unfold pb
          exact sequence_mono (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
        have hpb_m : stem ++ pb epsStep (m + 1) <+: twin := by
          have hlay := (gTwin_lay_prefix p q (m + 1) k).1.trans hpre
          have hA : stem ++ posA (m + 1) <+: twin := (List.prefix_append _ _).trans hlay
          unfold posA at hA
          rw [← List.append_assoc] at hA
          exact (List.prefix_append _ _).trans hA
        exact ((List.prefix_append_right_inj stem).mpr hm1).trans hpb_m
      have hpb1_eq : stem ++ pb epsStep 1 =
          ((stem ++ pb epsStep 0) ++ [stub (slot (pb epsStep 0))]) ++
            ([nodeRow (slot (pb epsStep 0)) (slot (pb epsStep 0) + 1)] ++
              atBlock [] (slot (pb epsStep 0)) (slot (pb epsStep 0) + (epsStep (slot (pb epsStep 0))).length) ++
              [readAt (slot (pb epsStep 0))
                (slot (pb epsStep 0) + (Product.attach pairAt epsStep (slot (pb epsStep 0))).length)
                (slot (pb epsStep 0) + (Product.attach (atBlock []) epsStep (slot (pb epsStep 0))).length)]) := by
        rw [pb_succ epsilon_jump]
        unfold movePosition Product.attach epsStep
        simp [List.append_assoc]
      rw [hpb1_eq] at hpb1
      exact (List.prefix_append _ _).trans hpb1
  have h2 : twin[(stem ++ pb epsStep 0).length]? = some (stub (slot (pb epsStep 0))) := by
    obtain ⟨rest, hrest⟩ := hstub
    rw [← hrest, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rw [h1] at h2
  have heq := Option.some.inj h2
  have hstep := congrArg Prod.snd heq
  have hsf : slot factorRows ≠ 0 := by rw [slot_eq]; omega
  simp [nodeRow, hsf, stub] at hstep

/-- `stem ++ closeAt (pb epsStep m) (Product.withReader (atBlock D') epsStep (slot (pb epsStep m)))`
is never a prefix of any tape extending `gTwin p q m k`. -/
theorem not_close_prefix {p q : Src} {m k : ℕ} {twin : Pat}
    (hpre : gTwin p q m k <+: twin) (D' : Pat) :
    ¬ (stem ++ closeAt (pb epsStep m)
      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) <+: twin) := by
  intro hC
  have hlay_V := (gTwin_lay_prefix p q m k).1.trans hpre
  have hnext_V : ∃ r, twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m := by
    obtain ⟨r, hr, hband⟩ := (gTwin_lay_prefix p q m k).2
    obtain ⟨rest, rfl⟩ := hpre
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨r, by rw [List.getElem?_append_left hlt, hr], hband⟩
  have hC_eq : stem ++ closeAt (pb epsStep m)
      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) =
      lay (posPivot m) (posA m) D' ++
        [readAt (slot (pb epsStep m)) (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
          (slot (pb epsStep m) + (Product.attach (atBlock D') epsStep (slot (pb epsStep m))).length),
         nodeRow (slot (pb epsStep m))
          (slot (pb epsStep m ++ Product.withReader (atBlock D') epsStep (slot (pb epsStep m))))] := by
    unfold closeAt Product.withReader
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      List.append_assoc stem (pb epsStep m), pos_lay]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  have hlay_D' : lay (posPivot m) (posA m) D' <+: twin := by
    rw [hC_eq] at hC
    exact (List.prefix_append _ _).trans hC
  have hD'V : D' <+: Src.im4 epsStep p := (lay_prefix_sub hlay_V hnext_V hlay_D').1
  rcases Nat.lt_or_eq_of_le hD'V.length_le with hlt | heq_len
  · -- `D'` is a proper prefix of `V`: `C` has `readAt` (`3 ∈ r.1`) where `lay V` has `relabel` (`3 ∉ r.1`).
    have h1 : twin[(lay (posPivot m) (posA m) D').length]? =
        some (readAt (slot (pb epsStep m))
          (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
          (slot (pb epsStep m) + (Product.attach (atBlock D') epsStep (slot (pb epsStep m))).length)) := by
      obtain ⟨rest, hrest⟩ := hC
      rw [← hrest, hC_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have hidx : (lay (posPivot m) (posA m) D').length <
        (lay (posPivot m) (posA m) (Src.im4 epsStep p)).length := by
      simp [lay_len]; omega
    have h2 : twin[(lay (posPivot m) (posA m) D').length]? =
        (lay (posPivot m) (posA m) (Src.im4 epsStep p))[(lay (posPivot m) (posA m) D').length]? := by
      obtain ⟨rest, hrest⟩ := hlay_V
      rw [← hrest, List.getElem?_append_left hidx]
    rw [h1] at h2
    have hr_in : readAt (slot (pb epsStep m))
        (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
        (slot (pb epsStep m) + (Product.attach (atBlock D') epsStep (slot (pb epsStep m))).length) ∈
        relabel (posPivot m) (posA m).length (Src.im4 epsStep p) := by
      have hge : (stem ++ posA m).length ≤ (lay (posPivot m) (posA m) D').length := by
        rw [lay_len, List.length_append, show stem.length = 3 from rfl]; omega
      unfold lay at h2 hge
      rw [List.getElem?_append_right hge] at h2
      exact List.mem_of_getElem? h2.symm
    exact relabel_entry_not_in_band (posPivot_lt_posA m).le hr_in (by simp [readAt])
      ⟨le_rfl, by have := posPivot_pos m; omega⟩
  · -- `D' = V`.
    have hD'eq : D' = Src.im4 epsStep p := hD'V.eq_of_length heq_len
    subst hD'eq
    cases k with
    | zero =>
      -- At index `(lay pivot A V).length`, `C` has `readAt` (`3 ∈ r.1`), while `gTwin p q m 0` has `relabel pw bw (nodeRow 3 4)` (`3 ∉ r.1`).
      have h1 : twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? =
          some (readAt (slot (pb epsStep m))
            (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
            (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length)) := by
        obtain ⟨rest, hrest⟩ := hC
        rw [← hrest, hC_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have hpre_inscribe : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) <+: twin := by
        have h0 : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) <+: gTwin p q m 0 := by
          unfold gTwin closingTape closeAt gBase seqB
          rw [seq_zero, ← List.append_assoc stem]
          exact List.prefix_append _ _
        exact h0.trans hpre
      have hcoef : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) =
          lay (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3)
            (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))
            (Src.im4 epsStep q) := by
        unfold gStep
        exact coef_lay (atBlock (Src.im4 epsStep p)) epsStep (pb epsStep m) (Src.im4 epsStep q)
      have hpos_eq : lay (posPivot m) (posA m) (Src.im4 epsStep p) =
          stem ++ (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) :=
        (pos_lay epsStep (pb epsStep m) (Src.im4 epsStep p)).symm
      obtain ⟨tail, htail⟩ := src_im4_factorRows epsStep q
      have hq_cons : Src.im4 epsStep q = nodeRow 3 4 :: (factorRows.tail ++ tail) := by
        rw [← htail]; rfl
      set pw := slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3
      set bw := (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length
      have hpw_pos : 0 < pw := by
        unfold pw; rw [slot_eq, List.length_append]; have := pb_len epsStep m; omega
      have hpw_le_bw : pw ≤ bw := by
        have hlt_pos : pw < posPivot m := by
          have hpair_pos : 0 < (pairAt (slot (pb epsStep m))
              (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)).length :=
            pair_frame.pos _ _
          show slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3 <
            slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) - 3
          simp only [slot_eq, List.length_append, Product.attach] at hpair_pos ⊢
          omega
        have h1 : posPivot m < (posA m).length := posPivot_lt_posA m
        have h2 : (posA m).length ≤ bw := by
          unfold posA bw
          rw [atBlock, atBlock, extend_open, extend_open]
          simp [Product.placed, relabel]
        omega
      have h2 : twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? =
          some (mapRow (jump pw bw) (nodeRow 3 4)) := by
        obtain ⟨rest, hrest⟩ := hpre_inscribe
        rw [← hrest, hcoef, hpos_eq]
        unfold lay
        rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_append_left (by simp [relabel, hq_cons])]
        simp [relabel, hq_cons, bw]
      rw [h1] at h2
      have heq := Option.some.inj h2
      have hmem : 3 ∈ (mapRow (jump pw bw) (nodeRow 3 4)).1 := by rw [← heq]; simp [readAt]
      have hrin : mapRow (jump pw bw) (nodeRow 3 4) ∈ relabel pw bw (Src.im4 epsStep q) := by
        simp [relabel, hq_cons]
      exact relabel_entry_not_in_band hpw_le_bw hrin hmem ⟨le_rfl, by omega⟩
    | succ k =>
      -- At index `(stem ++ pb epsStep m ++ withReader ...).length`, `C` has `nodeRow` (`.2 = 3`),
      -- while `gTwin p q m (k + 1)` has `stub _` (or `liftAt _ _ (stub _)`), whose `.2 = 1 ≠ 3`.
      set WR := Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))
      have hC_eq2 : stem ++ closeAt (pb epsStep m) WR =
          (stem ++ (pb epsStep m ++ WR)) ++ [nodeRow (slot (pb epsStep m)) (slot (pb epsStep m ++ WR))] := by
        unfold closeAt
        simp [List.append_assoc]
      have h1 : twin[(stem ++ (pb epsStep m ++ WR)).length]? =
          some (nodeRow (slot (pb epsStep m)) (slot (pb epsStep m ++ WR))) := by
        obtain ⟨rest, hrest⟩ := hC
        rw [← hrest, hC_eq2, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have h2 : ∃ r, twin[(stem ++ (pb epsStep m ++ WR)).length]? = some r ∧ r.2 = 1 := by
        cases k with
        | zero =>
          -- `k = 0` (`gBase p m 1 = pb epsStep m ++ WR`), next row is `stub (slot (pb epsStep m ++ WR))` from `gStep`.
          have hg1 : stem ++ (pb epsStep m ++ WR) ++
              [stub (slot (pb epsStep m ++ WR))] <+: twin := by
            have h0 : stem ++ (gBase p m 1 ++ gStep p q (slot (gBase p m 1))) <+: gTwin p q m 1 := by
              unfold gTwin closingTape closeAt
              rw [← List.append_assoc stem]
              exact List.prefix_append _ _
            have hgb1 : gBase p m 1 = pb epsStep m ++ WR := by
              unfold gBase seqB; exact seq_one _ _
            rw [hgb1] at h0
            have hgs : ∃ restG, gStep p q (slot (pb epsStep m ++ WR)) =
                stub (slot (pb epsStep m ++ WR)) :: restG :=
              ⟨[nodeRow (slot (pb epsStep m ++ WR)) (slot (pb epsStep m ++ WR) + 1)] ++
                writeAt (atBlock (Src.im4 epsStep p)) (Src.im4 epsStep q)
                  (slot (pb epsStep m ++ WR))
                  (slot (pb epsStep m ++ WR) + (epsStep (slot (pb epsStep m ++ WR))).length), rfl⟩
            obtain ⟨restG, hgs⟩ := hgs
            rw [hgs] at h0
            have h0' : (stem ++ (pb epsStep m ++ WR) ++ [stub (slot (pb epsStep m ++ WR))]) ++ restG <+:
                gTwin p q m 1 := by
              simpa [List.append_assoc] using h0
            exact ((List.prefix_append _ _).trans h0').trans hpre
          obtain ⟨rest, hrest⟩ := hg1
          refine ⟨stub (slot (pb epsStep m ++ WR)), ?_, rfl⟩
          rw [← hrest, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        | succ k =>
          -- `k + 2 ≥ 2`: `gBase p m (k + 2)` has `Product.sequence (pb epsStep m) WR 2` as prefix,
          -- whose 2nd segment starts with `liftAt (slot (pb epsStep m)) WR.length (stub (slot (pb epsStep m)))`, with `.2 = 1`.
          have hseq2 : Product.sequence (pb epsStep m) WR 2 <+: gBase p m (k + 2) :=
            sequence_mono (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
          have hbase_pre : stem ++ gBase p m (k + 2) <+: gTwin p q m (k + 2) := by
            unfold gTwin closingTape closeAt
            rw [← List.append_assoc, ← List.append_assoc]
            exact (List.prefix_append _ _).trans (List.prefix_append _ _)
          have h2pre : stem ++ Product.sequence (pb epsStep m) WR 2 <+: twin :=
            (((List.prefix_append_right_inj stem).mpr hseq2).trans hbase_pre).trans hpre
          have hseq2_eq : Product.sequence (pb epsStep m) WR 2 =
              (pb epsStep m ++ WR) ++ liftAt (slot (pb epsStep m)) WR.length WR := by
            have hmap : mapRow (sh (slot (pb epsStep m)) 0) = id := by
              funext ⟨r, s⟩; simp [mapRow, sh_zero_eq_id]
            simp [Product.sequence, RawTransientClosure.copies, liftAt, hmap, List.append_assoc]
          have hWR_cons : ∃ restWR, WR = stub (slot (pb epsStep m)) :: restWR :=
            ⟨[nodeRow (slot (pb epsStep m)) (slot (pb epsStep m) + 1)] ++
              atBlock (Src.im4 epsStep p) (slot (pb epsStep m))
                (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length) ++
              [readAt (slot (pb epsStep m))
                (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
                (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length)],
              by simp [WR, Product.withReader, Product.attach, epsStep]⟩
          obtain ⟨restWR, hWR_eq⟩ := hWR_cons
          obtain ⟨rest, hrest⟩ := h2pre
          refine ⟨mapRow (sh (slot (pb epsStep m)) WR.length) (stub (slot (pb epsStep m))), ?_, rfl⟩
          rw [← hrest, hseq2_eq, ← List.append_assoc stem (pb epsStep m ++ WR),
            List.append_assoc (stem ++ (pb epsStep m ++ WR)),
            List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_append_left (by rw [hWR_eq]; simp [liftAt])]
          rw [hWR_eq]
          simp [liftAt]
      obtain ⟨r, hr, hsnd⟩ := h2
      rw [h1] at hr
      have heq := Option.some.inj hr
      have hstep := congrArg Prod.snd heq
      have hsf : slot (pb epsStep m) ≠ 0 := by rw [slot_eq]; omega
      simp [nodeRow, hsf, hsnd] at hstep

/-- Every `Form.link` row in a `Valid` tape is `nodeRow p (slot D')` with `3 ≤ p < slot D'`. -/
theorem link_eq_nodeRow {D' : Pat} {w : Row} (hwlen : w.length = 3) (hwhigh : High w)
    (hrow : RowAt (slot D') ([0, 1, 2] ++ w, 3)) :
    ∃ p, 3 ≤ p ∧ p < slot D' ∧ ([0, 1, 2] ++ w, 3) = nodeRow p (slot D') := by
  rcases w with _ | ⟨p, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩
  · simp at hwlen
  · simp at hwlen
  · simp at hwlen
  · have hp3 : 3 ≤ p := hwhigh p (by simp)
    have hown : a = slot D' := by simpa [fromEnd] using hrow.own
    have hnext : b = slot D' + 1 := by simpa [fromEnd] using hrow.next
    have hinc := hrow.increasing
    unfold RawOrderedCopy.Increasing at hinc
    simp only [List.cons_append, List.nil_append] at hinc
    have hpa : p < a := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hinc
      exact hinc.2.2.2.1.1
    subst hown; subst hnext
    refine ⟨p, hp3, hpa, ?_⟩
    simp [nodeRow, show p ≠ 0 by omega]
  · simp at hwlen

/-- `limBase_block` generalized to any `Block D' d'`. -/
theorem limBase_block_gen {D' : Pat} {d' : O} (hD' : Block D' d') (m : ℕ) :
    Block (closeAt (pb epsStep m)
      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))))
      (limRank d' m) := by
  have h := Block.close
    (hD'.position.read epsilon_jump (pb_block epsilon_jump m) (zr_eps epsilon_jump (m + 1))
      (pb_len epsStep m))
    ((hD'.position.toFrames.reader epsilon_jump.toSegment).pos (slot_gt (pb_len epsStep m)))
    (fun k => hD'.position.copies epsilon_jump (pb_block epsilon_jump m)
      (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m) (2 ^ (k + 1)))
  change Block _ (⨆ k : ℕ, rB εF d' m (2 ^ (k + 1))) at h
  rwa [limRank_eq_pow] at h

/-- At an initial node `D' ++ [nodeRow 3 (slot D')]` inside the position layer, EVERY child `i`
has `C := stem ++ closeAt (pb epsStep m) (withReader (atBlock D') epsStep (slot (pb epsStep m)))`
as a prefix. -/
theorem frame_step_any {m : ℕ} {D' : Pat} {d' : O} (hD' : Block D' d') (i : ℕ) :
    ∃ Q, rawStep (lay (posPivot m) (posA m) (D' ++ [nodeRow 3 (slot D')])) i = some Q ∧
      stem ++ closeAt (pb epsStep m)
        (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) <+: Q := by
  have hb := (hD'.position.atOne epsilon_jump).step (pb_block epsilon_jump m)
    (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)
  rw [atBlock, extend_open] at hb
  have len : 0 < (Product.placed (arityPair (slot (pb epsStep m))
      (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
      (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))).length := by
    simp [Product.placed, arityPair]
  have st := close_child hb len i
  have hlay : lay (posPivot m) (posA m) (D' ++ [nodeRow 3 (slot D')]) =
      stem ++ closeAt (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
        (Product.placed (arityPair (slot (pb epsStep m))
          (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
          (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))) := by
    unfold posPivot posA
    rw [← pos_lay]
    unfold atBlock
    rw [extend_open, placed_first (arityPair (slot (pb epsStep m))
      (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) _ _ (by simp [arityPair])]
  rw [← hlay] at st
  refine ⟨_, st, ?_⟩
  have h2 : 2 ≤ 2 ^ (i + 1) := by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  have hseq2 : stem ++ Product.sequence
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
      (Product.placed (arityPair (slot (pb epsStep m))
        (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
        (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))) 2 <+:
      stem ++ Product.sequence
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
      (Product.placed (arityPair (slot (pb epsStep m))
        (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
        (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))))
      (2 ^ (i + 1)) :=
    (List.prefix_append_right_inj stem).mpr (sequence_mono h2)
  have hiter : Product.sequence
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
      (Product.placed (arityPair (slot (pb epsStep m))
        (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
        (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))) 2 =
      pb epsStep m ++ Product.attach (extendBy D' (atBlock D')) epsStep (slot (pb epsStep m)) :=
    extend_iter pair_frame epsilon_jump.toSegment (pb_len epsStep m) D' 2
  have hpre : closeAt (pb epsStep m) (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) <+:
      pb epsStep m ++ Product.attach (extendBy D' (atBlock D')) epsStep (slot (pb epsStep m)) := by
    have hp := extend_prefix (atBlock D') epsStep D' (slot (pb epsStep m))
    rw [extend_eq] at hp
    rw [← cap_eq]
    exact (List.prefix_append_right_inj (pb epsStep m)).mpr hp
  have hpre' := (List.prefix_append_right_inj stem).mpr hpre
  rw [← hiter] at hpre'
  exact hpre'.trans hseq2

/-- Core Obstruction #1 induction: any walk from `lay (posPivot m) (posA m) D` to `twin`
(extending `gTwin p q m k`) either drops to `posA m` (`rank ≤ nextOf (firstLevel εF 1) (zr εF (m + 1))`)
or exits at some `D' <+: Src.im4 epsStep p` with `d' ≤ d` and `twin_r ≤ limRank d' m`. -/
theorem layer_exit {p q : Src} (m k : ℕ)
    {twin : Pat} {twin_r : O} (hr_twin : HasRankRaw twin twin_r)
    (hpre_g : gTwin p q m k <+: twin) :
    ∀ (len : ℕ) {D : Pat} {d : O} {ys : List ℕ},
      ys.length ≤ len →
      Block D d →
      Root (lay (posPivot m) (posA m) D) →
      walk rawStep (lay (posPivot m) (posA m) D) ys = some twin →
      twin_r ≤ nextOf (firstLevel εF 1) (zr εF (m + 1)) ∨
        ∃ D' : Pat, ∃ d' : O,
          Block D' d' ∧ D' <+: Src.im4 epsStep p ∧ d' ≤ d ∧ twin_r ≤ limRank d' m := by
  have hlay_V := (gTwin_lay_prefix p q m k).1.trans hpre_g
  have hnext_V : ∃ r, twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m := by
    obtain ⟨r, hr, hband⟩ := (gTwin_lay_prefix p q m k).2
    obtain ⟨rest, rfl⟩ := hpre_g
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨r, by rw [List.getElem?_append_left hlt, hr], hband⟩
  intro len
  induction len with
  | zero =>
    intro D d ys hlen _ _ hw
    have hys : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hys
    simp only [walk, Option.some.injEq] at hw
    have hne := (lay_prefix_sub hlay_V hnext_V (show lay (posPivot m) (posA m) D <+: twin by rw [hw])).2
    exact (hne hw).elim
  | succ len ih =>
    intro D d ys hlen hD hroot hw
    cases ys with
    | nil =>
      simp only [walk, Option.some.injEq] at hw
      have hne := (lay_prefix_sub hlay_V hnext_V (show lay (posPivot m) (posA m) D <+: twin by rw [hw])).2
      exact (hne hw).elim
    | cons i ys' =>
      simp only [walk] at hw
      cases hs : rawStep (lay (posPivot m) (posA m) D) i with
      | none => simp [hs] at hw
      | some Q =>
        simp only [hs] at hw
        rcases List.eq_nil_or_concat D with rfl | ⟨D', t, rfl⟩
        · -- `D = []`: `lay (posPivot m) (posA m) [] = stem ++ posA m`.
          have hlay_nil : lay (posPivot m) (posA m) [] = stem ++ posA m := by
            simp [lay, relabel]
          have hw' : walk rawStep (stem ++ posA m) (i :: ys') = some twin := by
            simp [walk, ← hlay_nil, hs, hw]
          obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk (posA_block m).rank hw'
          have hreq := hasRankRaw_unique hrx hr_twin
          exact Or.inl (hreq ▸ hxle)
        · -- `D = D' ++ [t]`.
          rw [List.concat_eq_append] at hD hroot hs
          have hform : Form t := hD.linked t (by simp)
          cases hform with
          | upper hi =>
            obtain ⟨hcD, hcL, hsame⟩ := BOPath.Above.Product.upper_calls (pivot := posPivot m)
              (posA_block m) hD hi
            have hMQ : M (lay (posPivot m) (posA m) (D' ++ [t])) = some Q := by
              have h := hs
              simp only [rawStep, hcL] at h
              split_ifs at h
              exact h
            have hMD_ex : ∃ Q₀, M (stem ++ (D' ++ [t])) = some Q₀ := by
              cases hD.rank with
              | zero hc => rw [hcD] at hc; cases hc
              | del hc => rw [hcD] at hc; cases hc
              | succ hc => rw [hcD] at hc; cases hc
              | trans _ hM _ => exact ⟨_, hM⟩
              | lim _ _ hc _ _ => rw [hcD] at hc; cases hc
            obtain ⟨Q₀, hMD⟩ := hMD_ex
            obtain ⟨W, rfl, hML, hlkW⟩ := hsame Q₀ hMD
            rw [hML] at hMQ
            have hQeq : lay (posPivot m) (posA m) W = Q := Option.some.inj hMQ
            subst hQeq
            have hsD : rawStep (stem ++ (D' ++ [t])) 0 = some (stem ++ W) := by
              simp [rawStep, hcD, hMD]
            have hrootW := hD.root.child hsD
            obtain ⟨w, hrW⟩ := hrootW.ranked
            have hw_le : w ≤ d := by
              obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hD.rank
                (show walk rawStep (stem ++ (D' ++ [t])) [0] = some (stem ++ W) by
                  simp [walk, hsD])
              exact (hasRankRaw_unique hrx hrW) ▸ hxle
            have hres := ih (show ys'.length ≤ len by simp at hlen; omega)
              ⟨hlkW, hrootW, hrW⟩ (hroot.child hs) hw
            rcases hres with hleft | ⟨D₁, d₁, hD₁, hD₁V, hd₁w, hlim⟩
            · exact Or.inl hleft
            · exact Or.inr ⟨D₁, d₁, hD₁, hD₁V, hd₁w.trans hw_le, hlim⟩
          | @link w hwlen hwhigh =>
            have hrow : RowAt (slot D') ([0, 1, 2] ++ w, 3) := by
              have hvalid := hD.root.valid
              have hlen_lt : (stem ++ D').length < (stem ++ (D' ++ [([0, 1, 2] ++ w, 3)])).length := by
                simp
              have hget := hvalid.rows (stem ++ D').length hlen_lt
              have hslot : (stem ++ D').length + 1 = slot D' := by
                rw [slot_eq, List.length_append, show stem.length = 3 from rfl]; omega
              rw [hslot] at hget
              have hat : (stem ++ (D' ++ [([0, 1, 2] ++ w, 3)]))[(stem ++ D').length] =
                  ([0, 1, 2] ++ w, 3) := by
                have hopt : (stem ++ (D' ++ [([0, 1, 2] ++ w, 3)]))[(stem ++ D').length]? =
                    some ([0, 1, 2] ++ w, 3) := by
                  rw [← List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                rw [List.getElem?_eq_getElem hlen_lt] at hopt
                exact Option.some.inj hopt
              simpa [hat] using hget
            obtain ⟨p₀, hp3, hp_lt, ht_eq⟩ := link_eq_nodeRow hwlen hwhigh hrow
            rw [ht_eq] at hD hroot hs
            rcases Nat.eq_or_lt_of_le hp3 with rfl | hp4
            · -- Subcase `p₀ = 3`: exit via `frame_step_any` + two applications of `frozen_len`!
              obtain ⟨d', hD', hrD'⟩ := hD.prefix
              have hd'_le : d' ≤ d := by
                obtain ⟨zs, hwz⟩ := reach_walk hrD'
                obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hD.rank hwz
                exact (hasRankRaw_unique hrx hD'.rank) ▸ hxle
              obtain ⟨Q', hs', hC_pre⟩ := frame_step_any (m := m) hD' i
              rw [hs] at hs'
              have hQeq : Q = Q' := Option.some.inj hs'
              subst hQeq
              have hQroot : Root Q := hroot.child hs
              rcases frozen_len hQroot hC_pre hw with hC_twin | ⟨zs, hzs_le, _, hwC⟩
              · exact (not_close_prefix hpre_g D' hC_twin).elim
              · have hlay_pre_C : lay (posPivot m) (posA m) D' <+:
                    stem ++ closeAt (pb epsStep m)
                      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) := by
                  unfold closeAt Product.withReader
                  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
                    List.append_assoc stem (pb epsStep m), pos_lay]
                  exact (List.prefix_append _ _).trans (List.prefix_append _ _)
                have hlay_ne_C : lay (posPivot m) (posA m) D' ≠
                    stem ++ closeAt (pb epsStep m)
                      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) := by
                  intro heq
                  have hlt : (lay (posPivot m) (posA m) D').length <
                      (stem ++ closeAt (pb epsStep m)
                        (Product.withReader (atBlock D') epsStep (slot (pb epsStep m)))).length := by
                    unfold posPivot posA closeAt Product.withReader
                    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
                      List.append_assoc stem (pb epsStep m), pos_lay]
                    simp
                  rw [heq] at hlt
                  exact lt_irrefl _ hlt
                have hCblock := limBase_block_gen hD' m
                rcases frozen_len hCblock.root hlay_pre_C hwC with hlay_twin | ⟨zs', hzs'_le, hzs'_lt, hwD'⟩
                · -- Exit! `lay pivot A D' <+: twin` gives `D' <+: V` and `walk C → twin` gives `twin_r ≤ limRank d' m`.
                  have hD'V := (lay_prefix_sub hlay_V hnext_V hlay_twin).1
                  obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hCblock.rank hwC
                  have hreq := hasRankRaw_unique hrx hr_twin
                  exact Or.inr ⟨D', d', hD', hD'V, hd'_le, hreq ▸ hxle⟩
                · -- Still inside layer with strictly shorter walk `zs'.length < zs.length ≤ ys'.length ≤ len`!
                  have hrootD' : Root (lay (posPivot m) (posA m) D') := by
                    unfold posPivot posA
                    rw [← pos_lay]
                    exact ((hD'.position.atOne epsilon_jump).step (pb_block epsilon_jump m)
                      (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)).root
                  have hres := ih (show zs'.length ≤ len by
                    have hlt := hzs'_lt hlay_ne_C; simp at hlen; omega)
                    hD' hrootD' hwD'
                  rcases hres with hleft | ⟨D₁, d₁, hD₁, hD₁V, hd₁d', hlim⟩
                  · exact Or.inl hleft
                  · exact Or.inr ⟨D₁, d₁, hD₁, hD₁V, hd₁d'.trans hd'_le, hlim⟩
            · -- Subcase `4 ≤ p₀`: limit call transported identically by `later_calls` + `node_tags`!
              obtain ⟨d', hD', _⟩ := hD.prefix
              have hbig : 4 ≤ slot D' := by rw [slot_eq]; omega
              have hfit : p₀ < (stem ++ D').length + 1 := by
                rw [slot_eq] at hp_lt
                rw [List.length_append, show stem.length = 3 from rfl]; omega
              obtain ⟨hcD, hcL⟩ := node_tags (pivot := posPivot m) (U := posA m) (D := D')
                (p := p₀) (i := slot D') (by omega) hbig
              have hsame := BOPath.Above.Product.later_calls (pivot := posPivot m)
                (posA_block m) hD'.root.valid hD'.linked (by omega) hfit hbig (i + 1)
              have hEQ : E (lay (posPivot m) (posA m) (D' ++ [nodeRow p₀ (slot D')])) (i + 1) = some Q := by
                have hcL' : Raw.case (lay (posPivot m) (posA m) (D' ++ [nodeRow p₀ (slot D')])) = .limit := by
                  simpa [lay, List.append_assoc] using hcL
                simpa [rawStep, hcL'] using hs
              have hcD' : Raw.case (stem ++ (D' ++ [nodeRow p₀ (slot D')])) = .limit := by
                simpa [List.append_assoc] using hcD
              have hED_ex : ∃ Q₀, E (stem ++ (D' ++ [nodeRow p₀ (slot D')])) (i + 1) = some Q₀ := by
                cases hD.rank with
                | zero hc => rw [hcD'] at hc; cases hc
                | del hc => rw [hcD'] at hc; cases hc
                | succ hc => rw [hcD'] at hc; cases hc
                | trans hc _ _ => rw [hcD'] at hc; cases hc
                | lim _ _ _ hE _ => exact ⟨_, hE i⟩
              obtain ⟨Q₀, hED⟩ := hED_ex
              obtain ⟨W, rfl, hEL, hlkW⟩ := hsame Q₀ hED
              rw [hEL] at hEQ
              have hQeq : lay (posPivot m) (posA m) W = Q := Option.some.inj hEQ
              subst hQeq
              have hsD : rawStep (stem ++ (D' ++ [nodeRow p₀ (slot D')])) i = some (stem ++ W) := by
                simp [rawStep, hcD', hED]
              have hrootW := hD.root.child hsD
              obtain ⟨w, hrW⟩ := hrootW.ranked
              have hw_le : w ≤ d := by
                obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hD.rank
                  (show walk rawStep (stem ++ (D' ++ [nodeRow p₀ (slot D')])) [i] = some (stem ++ W) by
                    simp [walk, hsD])
                exact (hasRankRaw_unique hrx hrW) ▸ hxle
              have hres := ih (show ys'.length ≤ len by simp at hlen; omega)
                ⟨hlkW, hrootW, hrW⟩ (hroot.child hs) hw
              rcases hres with hleft | ⟨D₁, d₁, hD₁, hD₁V, hd₁w, hlim⟩
              · exact Or.inl hleft
              · exact Or.inr ⟨D₁, d₁, hD₁, hD₁V, hd₁w.trans hw_le, hlim⟩

/-- If `d' < a`, then `limRank d' m ≤ nextOf (level a εF 1) (zr εF (m + 1))`. -/
theorem prior_limRank_le {d' a : O} (h : d' < a) (m : ℕ) :
    limRank d' m ≤ nextOf (level a εF 1) (zr εF (m + 1)) := by
  set y := nextOf (level a εF 1) (zr εF (m + 1))
  have sr := next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a 1) (zr εF (m + 1))
  have eps : (ω : O) ^ y = y := next_eps epsilon_jump.normal epsilon_jump.eps a 1 (zr εF (m + 1))
  have mem : y ∈ Set.range (firstLevel εF a) :=
    thin epsilon_jump.normal epsilon_jump.eps le_rfl le_rfl zero_lt_one sr.1.2
  have hlt : ∀ k : ℕ, rB εF d' m k < y := by
    intro k
    induction k with
    | zero => exact sr.1.1
    | succ k ih =>
      simp only [rB]
      rw [Function.iterate_succ_apply']
      unfold sliding afterAt
      set x := rB εF d' m k
      have fixed : level d' εF x y = y :=
        prior_fixed epsilon_jump.normal epsilon_jump.eps (b := x) h mem ih
      have nx := level_normal epsilon_jump.normal epsilon_jump.eps d' x
      have hle : nextOf (level d' εF x) x ≤ level d' εF x (x + 1) :=
        (next_spec nx x).2 ⟨(lt_add_one x).trans_le nx.strictMono.le_apply, x + 1, rfl⟩
      exact hle.trans_lt ((nx.strictMono ((eps_limit eps).add_one_lt ih)).trans_eq fixed)
  exact ciSup_le fun k => (hlt k).le

/-- `nextOf (firstLevel εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF 1) (zr εF (m + 1))` for `1 ≤ a`. -/
theorem firstLevel_next_le_level {a : O} (ha : 1 ≤ a) (m : ℕ) :
    nextOf (firstLevel εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF 1) (zr εF (m + 1)) := by
  have sr := next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a 1) (zr εF (m + 1))
  have n1 : IsNormal (firstLevel εF 1) := by
    simpa [firstLevel] using level_normal epsilon_jump.normal epsilon_jump.eps 1 1
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · exact le_rfl
  · have hmem : nextOf (level a εF 1) (zr εF (m + 1)) ∈ Set.range (firstLevel εF a) :=
      thin epsilon_jump.normal epsilon_jump.eps le_rfl le_rfl zero_lt_one sr.1.2
    have heps := next_eps epsilon_jump.normal epsilon_jump.eps a 1 (zr εF (m + 1))
    have hfix := prior_fixed epsilon_jump.normal epsilon_jump.eps (b := 1) ha_gt hmem
      (one_lt_omega0.trans_le (epsilon_ge heps))
    exact (next_spec n1 (zr εF (m + 1))).2 ⟨sr.1.1, _, hfix⟩

/-- `nextOf (level a εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF b) zB` whenever `1 ≤ b` and
`zr εF (m + 1) ≤ zB`. -/
theorem next_level_one_le {a b zB : O} (hb : 1 ≤ b) (hz : zr εF (m + 1) ≤ zB) :
    nextOf (level a εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF b) zB := by
  have n1 := level_normal epsilon_jump.normal epsilon_jump.eps a 1
  have nb := level_normal epsilon_jump.normal epsilon_jump.eps a b
  have sr := next_spec nb zB
  have hgt : zr εF (m + 1) < nextOf (level a εF b) zB := hz.trans_lt sr.1.1
  have hmem : nextOf (level a εF b) zB ∈ Set.range (level a εF 1) := by
    obtain ⟨u, hu⟩ := sr.1.2
    rcases eq_or_lt_of_le hb with rfl | hb_gt
    · exact ⟨u, hu⟩
    · exact ⟨nextOf (level a εF b) zB, hu ▸ level_smaller epsilon_jump.normal epsilon_jump.eps a hb_gt u⟩
  exact (next_spec n1 (zr εF (m + 1))).2 ⟨hgt, hmem⟩

/-- **Obstruction #1 Master Theorem**: if `Reaches (family epsStep n) twin` for any twin extending
`gTwin p q m k` with rank `twin_r = level a εF b (offset ... zB + δ)` (`δ > 0`), then
`a ≤ zr εF (m + 1)` (hence `mp ≤ m`) and `twin_r ≤ limRank a m`. -/
theorem twin_reaches_bound {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    {m k n : ℕ} {twin : Pat} {δ : O} (hδ : 0 < δ)
    (hpre_g : gTwin p q m k <+: twin)
    (hr_twin : HasRankRaw twin
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + δ)))
    (hreach : Reaches (family epsStep n) twin) :
    p.term.rank εF ≤ zr εF (m + 1) ∧
    level (p.term.rank εF) εF (q.term.rank εF)
      (offset (level (p.term.rank εF) εF (q.term.rank εF))
        (rB εF (p.term.rank εF) m k) + δ) ≤ limRank (p.term.rank εF) m ∧
    level (p.term.rank εF) εF (q.term.rank εF)
      (offset (level (p.term.rank εF) εF (q.term.rank εF))
        (rB εF (p.term.rank εF) m k) + δ) ≤ zr εF (m + 2) := by
  set a := p.term.rank εF
  set b := q.term.rank εF
  set zB := rB εF a m k
  set twin_r := level a εF b (offset (level a εF b) zB + δ)
  have hprops := twin_rank_props a b m k hδ
  have hz_lt : zr εF (m + 1) < twin_r := (rB_ge epsilon_jump a m k).trans_lt hprops.2.2.2
  have hb1 : (1 : O) ≤ b := Order.one_le_iff_pos.mpr (src_pos lq)
  have ha1 : (1 : O) ≤ a := Order.one_le_iff_pos.mpr (src_pos lp)
  have hnext_lt : nextOf (level a εF 1) (zr εF (m + 1)) < twin_r := by
    have h1 := next_level_one_le (a := a) (m := m) hb1 (rB_ge epsilon_jump a m k)
    have h2 : nextOf (level a εF b) zB < twin_r := by
      rw [← offset_next (level_normal epsilon_jump.normal epsilon_jump.eps a b) zB]
      exact (level_normal epsilon_jump.normal epsilon_jump.eps a b).strictMono
        (lt_add_of_pos_right _ hδ)
    exact h1.trans_lt h2
  -- Step 1: descend from `family epsStep n` to `family epsStep 0`.
  obtain ⟨xs, hw⟩ := reach_walk hreach
  rcases frozen_len (rootAt epsilon_jump n).1 (ordered (Nat.zero_le n)) hw with hf0 | ⟨xs₀, _, _, hw0⟩
  · exact (not_family0_prefix hpre_g hf0).elim
  · -- Step 2: first step from `family epsStep 0` reaches `stem ++ pb epsStep (2 ^ (c + 1) - 1)`.
    cases xs₀ with
    | nil =>
      simp only [walk, Option.some.injEq] at hw0
      exact (not_family0_prefix hpre_g (hw0 ▸ List.prefix_refl _)).elim
    | cons c xs₁ =>
      simp only [walk] at hw0
      have hst0 : rawStep (family epsStep 0) c =
          some (stem ++ pb epsStep (2 ^ (c + 1) - 1)) := by
        have l : 0 < (movePosition epsStep (slot factorRows)).length :=
          (Segment.movePosition epsilon_jump.toSegment).pos (by rw [slot_eq]; decide)
        have st := close_child (bBlock epsilon_jump 0) l c
        have hl0 : lifted epsStep 0 = epsStep := by
          funext j; simp [lifted]
        rw [hl0] at st
        have eq : family epsStep 0 = stem ++ closeAt factorRows (movePosition epsStep (slot factorRows)) := by
          rw [← cap_eq]; rfl
        have hpow : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
        have hpb : Product.sequence factorRows (movePosition epsStep (slot factorRows)) (2 ^ (c + 1)) =
            pb epsStep (2 ^ (c + 1) - 1) := by
          unfold pb; congr 1; omega
        rw [eq, st, hpb]
      rw [hst0] at hw0
      -- Step 3: `m + 1 ≤ 2 ^ (c + 1) - 1`, otherwise `twin_r ≤ zr εF (m + 1)`.
      have hm_le : m + 1 ≤ 2 ^ (c + 1) - 1 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk
          (pb_block epsilon_jump (2 ^ (c + 1) - 1)).rank hw0
        have hreq := hasRankRaw_unique hrx hr_twin
        have hle_m : zr εF (2 ^ (c + 1) - 1 + 1) ≤ zr εF (m + 1) :=
          zr_mono epsilon_jump (by omega)
        exact absurd (hz_lt.trans_le ((hreq ▸ hxle).trans hle_m)) (lt_irrefl _)
      have hpb_pre : stem ++ pb epsStep (m + 1) <+: stem ++ pb epsStep (2 ^ (c + 1) - 1) :=
        (List.prefix_append_right_inj stem).mpr (sequence_mono (by omega))
      -- Step 4: descend from `pb (2^(c+1) - 1)` to `pb (m + 1)`.
      rcases frozen_len (pb_block epsilon_jump (2 ^ (c + 1) - 1)).root hpb_pre hw0 with hpb_twin | ⟨xs₂, _, _, hw2⟩
      · exact (not_pb_succ_prefix hpre_g hpb_twin).elim
      · -- Step 5: first step from `pb (m + 1)` is `self_step` (case `.M`), reaching `lay (posPivot m) (posA m) (pb epsStep m)`.
        cases xs₂ with
        | nil =>
          simp only [walk, Option.some.injEq] at hw2
          exact (not_pb_succ_prefix hpre_g (hw2 ▸ List.prefix_refl _)).elim
        | cons j ys =>
          simp only [walk] at hw2
          have hself0 : rawStep (stem ++ pb epsStep (m + 1)) 0 =
              some (lay (posPivot m) (posA m) (pb epsStep m)) := by
            rw [pb_succ epsilon_jump]
            have hs := self_step epsilon_jump (pb_block epsilon_jump m)
              (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)
            rwa [pos_lay] at hs
          have hcaseM : Raw.case (stem ++ pb epsStep (m + 1)) = .M := by
            rw [pb_succ epsilon_jump]
            have hhi : Upper (readAt (slot (pb epsStep m))
                (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
                (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)) := by
              have hp1 : slot (pb epsStep m) < slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) := by
                rw [slot_add]; exact Nat.lt_add_of_pos_right ((pair_frame.attach epsilon_jump.toSegment).pos (slot_gt (pb_len epsStep m)))
              have hp2 : slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) <
                  slot (pb epsStep m ++ Product.attach (atBlock []) epsStep (slot (pb epsStep m))) := by
                rw [atBlock, extend_open, slot_add (_ ++ _)]
                exact Nat.lt_add_of_pos_right (by simp [Product.placed, arityPair])
              rw [slot_add] at hp1
              rw [slot_add, slot_add] at hp2
              exact readAt_upper (slot_gt (pb_len epsStep m)) hp1 hp2
            have heq : pb epsStep m ++ movePosition epsStep (slot (pb epsStep m)) =
                posA m ++ [readAt (slot (pb epsStep m))
                  (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
                  (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)] := by
              unfold movePosition posA; simp [List.append_assoc]
            have hb1 : Block (posA m ++ [readAt (slot (pb epsStep m))
                (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
                (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)])
                (zr εF (m + 2)) := by
              rw [← heq, ← pb_succ epsilon_jump]; exact pb_block epsilon_jump (m + 1)
            rw [heq]
            exact (BOPath.Above.Product.upper_calls (pivot := 0) (posA_block m) hb1 hhi).1
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have htwin_zr : twin_r ≤ zr εF (m + 2) := by
              have hw2' : walk rawStep (stem ++ pb epsStep (m + 1)) (0 :: ys) = some twin := by
                simpa [walk] using hw2
              obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk (pb_block epsilon_jump (m + 1)).rank hw2'
              exact (hasRankRaw_unique hrx hr_twin) ▸ hxle
            rw [hself0] at hw2
            have hroot_lay : Root (lay (posPivot m) (posA m) (pb epsStep m)) :=
              (pb_block epsilon_jump (m + 1)).root.child hself0
            -- Step 6: apply `layer_exit`!
            rcases layer_exit m k hr_twin hpre_g ys.length le_rfl
                (pb_block epsilon_jump m) hroot_lay hw2 with hlow | ⟨D', d', hD', hD'V, hd'_le, htwin_lim⟩
            · exact absurd (hlow.trans (firstLevel_next_le_level ha1 m)) (not_le.mpr hnext_lt)
            · -- `D' <+: V` gives `d' ≤ a`, and `d' < a` is ruled out by `prior_limRank_le`, so `d' = a`!
              obtain ⟨hV, _⟩ := src_base lp
              have hd'_le_a : d' ≤ a := by
                have hpreV : stem ++ D' <+: stem ++ Src.im4 epsStep p :=
                  (List.prefix_append_right_inj stem).mpr hD'V
                have hrV := reach_pre hV.root hpreV (by rw [List.length_append, show stem.length = 3 from rfl]; omega)
                obtain ⟨zs, hwz⟩ := reach_walk hrV
                obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hV.rank hwz
                exact (hasRankRaw_unique hrx hD'.rank) ▸ hxle
              rcases lt_or_eq_of_le hd'_le_a with hd'_lt | rfl
              · exact absurd (htwin_lim.trans (prior_limRank_le hd'_lt m)) (not_le.mpr hnext_lt)
              · exact ⟨hd'_le, htwin_lim, htwin_zr⟩
          · simp [rawStep, hcaseM, show j ≠ 0 by omega] at hw2

/-! ## Section 3: Computable Ordinal Comparison & Bounding `(m, k)` -/

theorem rB_strictMono (a : O) (m : ℕ) {j k : ℕ} (h : j < k) : rB εF a m j < rB εF a m k := by
  have h1 : rB εF a m j < rB εF a m (j + 1) := by
    simp only [rB]
    rw [Function.iterate_succ_apply']
    unfold sliding afterAt
    exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a _) _).1.1
  exact h1.trans_le (rB_mono a m h)

theorem zr_strictMono {j k : ℕ} (h : j < k) : zr εF j < zr εF k := by
  have h1 : zr εF j < zr εF (j + 1) := by
    rw [zr_succ]
    exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps (zr εF j) 1) (zr εF j)).1.1
  exact h1.trans_le (zr_mono epsilon_jump h)

theorem pb_composite (m : ℕ) : CompositeInput (stem ++ pb epsStep m) :=
  .old (Covered.path (reached_of_inplace epsilon_jump m (.refl _)))

theorem family0_composite : CompositeInput (family epsStep 0) :=
  .old (Covered.path (n := 0) Relation.ReflTransGen.refl)

theorem family0_rank : HasRankRaw (family epsStep 0) (⨆ M : ℕ, zr εF (M + 1)) := by
  have hl0 : lifted epsStep 0 = epsStep := by funext j; simp [lifted]
  have hpos : 0 < (movePosition epsStep (slot factorRows)).length :=
    (Segment.movePosition epsilon_jump.toSegment).pos (by rw [slot_eq]; decide)
  have h0 : Block (factorRows ++ movePosition epsStep (slot factorRows))
      (nextOf (firstLevel (PointerCover.Stack.stage εF 0) coreBound) coreBound) := by
    have := bBlock epsilon_jump 0
    simpa [bRows, hl0] using this
  have hseq : ∀ k : ℕ,
      Block (Product.sequence factorRows (movePosition epsStep (slot factorRows)) (2 ^ (k + 1)))
        (zr εF (2 ^ (k + 1))) := fun k => by
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpb : Product.sequence factorRows (movePosition epsStep (slot factorRows)) (2 ^ (k + 1)) =
        pb epsStep (2 ^ (k + 1) - 1) := by unfold pb; congr 1; omega
    have hzr : zr εF (2 ^ (k + 1)) = zr εF (2 ^ (k + 1) - 1 + 1) := by congr 1; omega
    rw [hpb, hzr]
    exact pb_block epsilon_jump (2 ^ (k + 1) - 1)
  have hcl := Block.close h0 hpos hseq
  have heq : (⨆ k : ℕ, zr εF (2 ^ (k + 1))) = ⨆ M : ℕ, zr εF (M + 1) := by
    apply le_antisymm
    · exact ciSup_le fun k => by
        have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have h1 : zr εF (2 ^ (k + 1)) = zr εF (2 ^ (k + 1) - 1 + 1) := by congr 1; omega
        rw [h1]; exact le_ciSup Ordinal.bddAbove_of_small (2 ^ (k + 1) - 1)
    · exact ciSup_le fun M =>
        (zr_mono epsilon_jump (Nat.lt_two_pow_self (n := M + 1)).le).trans
          (le_ciSup Ordinal.bddAbove_of_small M)
  rw [heq] at hcl
  have hfam : family epsStep 0 = stem ++ closeAt factorRows (movePosition epsStep (slot factorRows)) := by
    rw [← cap_eq]; rfl
  rw [hfam]
  exact hcl.rank

/-- Shared inner `(m, k)` predicate for `ClosingG`, `ExprG`, and `IndexG` after `t`-elimination. -/
def ValidMK (U : Pat) (p q : Src) (m k : ℕ) (extra : Pat) : Prop :=
  CompositeInput (stem ++ gBase p m k) ∧
  CompositeInput (gTwin p q m k) ∧
  CompositeInput extra ∧
  ∃ z zB gR : O,
    HasRankRaw (stem ++ U) z ∧
    HasRankRaw (stem ++ gBase p m k) zB ∧
    HasRankRaw (gTwin p q m k) gR ∧
    z < gR ∧
    (zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank εF ≤ z))

/-- `gSeq p q m k t` is a `Block` with rank `level a εF b (offset ... zB + t)`. -/
theorem gSeq_block {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k t : ℕ) :
    Block (Product.sequence (gBase p m k) (gStep p q (slot (gBase p m k))) (t + 1))
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + t)) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  exact jump_seq (linked_level hV hW epsilon_jump) (seqB_block epsilon_jump hV m k)
    (rB_eps epsilon_jump _ m k) (seqB_len _ _ m k) t




theorem closingG_iff (P : Pat) :
    ClosingG P ↔
      (∃ n₀, goodBase (baseOf P) n₀ = true) ∧
      CompositeInput (stem ++ baseOf P) ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
        p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
        P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
        ∃ m k, ValidMK (baseOf P) p q m k (gTwin p q m k) := by
  constructor
  · rintro ⟨U, p, q, m, k, t, n₀, z, zB, y, lp, lq, eP, gb, cU, cB, cS, cT, rz, rb, ry, hi, lo⟩
    have hb : baseOf P = U := by rw [eP, baseOf_closing]
    rw [hb]
    have hplen : srcSize p + srcSize q ≤ P.length := by
      have h1 := gStep_len_ge p q (slot U)
      have h2 := srcSize_le_im4 p
      have h3 := srcSize_le_im4 q
      have h4 : P.length = (stem ++ closeAt U (gStep p q (slot U))).length := by
        rw [eP]; rfl
      simp only [List.length_append, closeAt_len] at h4
      omega
    have hS := gSeq_block lp lq m k t
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique ry hS.rank
    have hzg : z < level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (rB εF (p.term.rank εF) m k) + ω) :=
      (exists_t_lt_gSeq_iff m k).mp ⟨t, hi⟩
    exact ⟨⟨n₀, gb⟩, cU, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega),
      lp, lq, eP, m, k, cB, cT, cT, z, zB, _, rz, rb, hG.rank, hzg, lo⟩
  · rintro ⟨⟨n₀, gb⟩, cU, p, _, q, _, lp, lq, eP, m, k, cB, cG, _, z, zB, gR, rz, rb, rg, hzg, lo⟩
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique rg hG.rank
    obtain ⟨t, ht⟩ := (exists_t_lt_gSeq_iff m k).mpr hzg
    obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
    have cS := (gTwin_reaches_sub lp lq hreach).2 t
    have hS := gSeq_block lp lq m k t
    exact ⟨baseOf P, p, q, m, k, t, n₀, z, zB, _, lp, lq, eP, gb, cU, cB, cS, cG,
      rz, rb, hS.rank, ht, lo⟩

/-- **`ClosingG` is unconditionally decidable.** -/



theorem exprG_iff (P : Pat) :
    ExprG P ↔
      (∃ n₀, goodBase (baseOf P) n₀ = true) ∧
      CompositeInput (stem ++ baseOf P) ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
        ∃ e ∈ segBySz [()] P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
          ∃ m k, ValidMK (baseOf P) p q m k (xTwin p q m k e.ht) := by
  constructor
  · rintro ⟨U, p, q, m, k, t, n₀, e, z, zB, y, lp, lq, eP, gb, cU, cB, cS, cX, rz, rb, ry, hi, lo⟩
    have hb : baseOf P = U := by rw [eP, baseOf_close]
    rw [hb]
    have hplen : srcSize p + srcSize q ≤ P.length := by
      have h1 := segE_unit_gStep_len_ge p q (slot U) e
      have h2 := srcSize_le_im4 p
      have h3 := srcSize_le_im4 q
      have h4 : P.length = (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))).length :=
        congrArg List.length eP
      simp only [List.length_append, closeAt_len] at h4
      omega
    let e' := segNorm e
    have hden : e'.den (fun _ => gStep p q) (slot U) = e.den (fun _ => gStep p q) (slot U) :=
      congrFun (segNorm_den (fun _ => gStep p q) e) _
    have hht : e'.ht = e.ht := segNorm_ht e
    have he' : e' ∈ segBySz [()] P.length := by
      refine mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit e') ?_
      have h1 := segSz_le_den (A := fun _ : Unit => gStep p q)
        (fun _ j => gStep_pos p q j) e' (slot U)
      rw [hden] at h1
      have h4 : P.length = (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))).length :=
        congrArg List.length eP
      simp only [List.length_append, closeAt_len] at h4
      omega
    have cG := (xTwin_implies_gTwin lp lq cX).1
    have hS := gSeq_block lp lq m k t
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique ry hS.rank
    have hzg : z < level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (rB εF (p.term.rank εF) m k) + ω) :=
      (exists_t_lt_gSeq_iff m k).mp ⟨t, hi⟩
    exact ⟨⟨n₀, gb⟩, cU, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega), e', he',
      lp, lq, by rw [hden]; exact eP, m, k, cB, cG, by rw [hht]; exact cX,
      z, zB, _, rz, rb, hG.rank, hzg, lo⟩
  · rintro ⟨⟨n₀, gb⟩, cU, p, _, q, _, e, _, lp, lq, eP, m, k, cB, cG, cX, z, zB, gR, rz, rb, rg, hzg, lo⟩
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique rg hG.rank
    obtain ⟨t, ht⟩ := (exists_t_lt_gSeq_iff m k).mpr hzg
    obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
    have cS := (gTwin_reaches_sub lp lq hreach).2 t
    have hS := gSeq_block lp lq m k t
    exact ⟨baseOf P, p, q, m, k, t, n₀, e, z, zB, _, lp, lq, eP, gb, cU, cB, cS, cX,
      rz, rb, hS.rank, ht, lo⟩

/-- **`ExprG` is unconditionally decidable.** -/



theorem indexG_iff (P : Pat) :
    IndexG P ↔
      (∃ n₀, goodBase (baseOf P) n₀ = true) ∧
      CompositeInput (stem ++ baseOf P) ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length, ∃ r ∈ srcsBySize P.length,
        p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
        P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))) ∧
        ∃ m k, ValidMK (baseOf P) p q m k (iTwin p q r m k) := by
  constructor
  · rintro ⟨U, p, q, r, m, k, t, n₀, z, zB, y, lp, lq, lr, eP, gb, cU, cB, cS, cI, rz, rb, ry, hi, lo⟩
    have hb : baseOf P = U := by rw [eP, baseOf_close]
    rw [hb]
    have hplen : srcSize p + srcSize q + srcSize r ≤ P.length := by
      have h1 := gStep_len_ge p q (slot U)
      have h2 := placed_len_ge (gStep p q) (Src.im4 epsStep r) (slot U)
      have h3 := srcSize_le_im4 p
      have h4 := srcSize_le_im4 q
      have h5 := srcSize_le_im4 r
      have h6 : P.length = (stem ++ closeAt U (Product.placed (gStep p q) (Src.im4 epsStep r) (slot U))).length :=
        congrArg List.length eP
      simp only [List.length_append, closeAt_len] at h6
      omega
    have cG := (iTwin_implies_gTwin lp lq lr cI).1
    have hS := gSeq_block lp lq m k t
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique ry hS.rank
    have hzg : z < level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (rB εF (p.term.rank εF) m k) + ω) :=
      (exists_t_lt_gSeq_iff m k).mp ⟨t, hi⟩
    exact ⟨⟨n₀, gb⟩, cU, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega),
      r, mem_srcsBySize (by omega), lp, lq, lr, eP, m, k, cB, cG, cI,
      z, zB, _, rz, rb, hG.rank, hzg, lo⟩
  · rintro ⟨⟨n₀, gb⟩, cU, p, _, q, _, r, _, lp, lq, lr, eP, m, k, cB, cG, cI, z, zB, gR, rz, rb, rg, hzg, lo⟩
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique rg hG.rank
    obtain ⟨t, ht⟩ := (exists_t_lt_gSeq_iff m k).mpr hzg
    obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
    have cS := (gTwin_reaches_sub lp lq hreach).2 t
    have hS := gSeq_block lp lq m k t
    exact ⟨baseOf P, p, q, r, m, k, t, n₀, z, zB, _, lp, lq, lr, eP, gb, cU, cB, cS, cI,
      rz, rb, hS.rank, ht, lo⟩

/-! ## Section E: Computable `ClosingG`, `ExprG`, `IndexG`, `TwiceClosing`, `RestK`, `RestDecided`, and `OrdR` -/

/-- Pure ordinal bounds extracted from `twin_reaches_bound` (no `mBound`/`kBound` needed). -/
theorem gtwin_mk_facts {p q : Src} {mp m k : ℕ} {z zB gR : O}
    (hp : p.lv4 = some mp) (lq : q.lv4.isSome = true)
    (rb : HasRankRaw (stem ++ gBase p m k) zB)
    (cG : CompositeInput (gTwin p q m k)) (rg : HasRankRaw (gTwin p q m k) gR)
    (hzg : z < gR) :
    z < (⨆ M : ℕ, zr εF (M + 1)) ∧
    (m < mp → k = 0) ∧
    (mp ≤ m → z < limRank (p.term.rank εF) m) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
  have hG := gTwin_block lp lq m k
  obtain rfl := hasRankRaw_unique rg hG.rank
  obtain ⟨ha_le, hg_lim, hg_zr⟩ :=
    twin_reaches_bound lp lq Ordinal.omega0_pos (List.prefix_refl _) hG.rank hreach
  refine ⟨hzg.trans_le (hg_zr.trans (le_ciSup Ordinal.bddAbove_of_small (m + 1))), ?_, ?_⟩
  · intro hm_lt
    by_contra hk0
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨_, hzr_mp, _, _, _⟩ := Src.spec4 epsilon_jump p mp hp
    have ha_ge : zr εF (m + 1) ≤ p.term.rank εF :=
      (zr_mono epsilon_jump hm_lt).trans hzr_mp
    have ha_eq : p.term.rank εF = zr εF (m + 1) := le_antisymm ha_le ha_ge
    obtain ⟨hV, _⟩ := src_base lp
    have hzB_eq : zB = rB εF (p.term.rank εF) m k :=
      hasRankRaw_unique rb (seqB_block epsilon_jump hV m k).rank
    have hprops := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k Ordinal.omega0_pos
    have hrB1_lt : rB εF (p.term.rank εF) m 1 < zr εF (m + 2) :=
      ((rB_mono _ m hk1).trans_lt hprops.2.2.2).trans_le hg_zr
    have hzr2_le : zr εF (m + 2) ≤ rB εF (p.term.rank εF) m 1 := by
      rw [ha_eq, zr_succ]
      simp only [rB, Function.iterate_one]
      unfold sliding afterAt
      have h1_le : (1 : O) ≤ zr εF (m + 1) :=
        Order.one_le_iff_pos.mpr ((src_pos lp).trans_le ha_le)
      exact next_level_one_le (a := zr εF (m + 1)) (m := m) h1_le le_rfl
    exact not_lt.mpr hzr2_le hrB1_lt
  · intro _
    exact hzg.trans_le hg_lim

/-! ### E.1 Computable `CompositeInput` testers and canonical `CutAddr` names -/

private theorem chained_valid_ranked {U : Pat} (h : chainedB U = true) :
    Valid (stem ++ U) ∧ Ranked (stem ++ U) := by
  obtain ⟨s, m, k, hs, rfl⟩ := (chainedB_iff U).mp h
  have hr := (seqB_block epsilon_jump (src_base hs).1 m k).root
  exact ⟨hr.valid, hr.ranked⟩

noncomputable def compChainedB (U : Pat) : Bool :=
  chainedB U && compTestOf chainedB (fun U => stem ++ U) (fun _ h => chained_valid_ranked h) U

@[rcomp] theorem c_compChainedB : Computable compChainedB := by
  have hf : Computable fun U : Pat => stem ++ U := by comp
  exact comp_and c_chainedB (compTestOf_comp c_chainedB hf _)

noncomputable def compGoodBaseB (U : Pat) : Bool :=
  recognized epsStep (stem ++ U) ||
  (srcsBySize U.length).any (fun s => s.lv4.isSome && decide (U = s.im4 epsStep)) ||
  compChainedB U

@[rcomp] theorem c_compGoodBaseB : Computable compGoodBaseB := by
  have h : Computable fun U : Pat => compGoodBaseB U := by comp
  exact h

theorem compGoodBaseB_iff (U : Pat) :
    compGoodBaseB U = true ↔ (∃ n, goodBase U n = true) ∧ CompositeInput (stem ++ U) := by
  rw [← goodBaseB_iff]
  unfold compGoodBaseB goodBaseB compChainedB
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ((hrec | ⟨s, hs, hlv, rfl⟩) | ⟨hch, hc⟩)
    · exact ⟨.inl (.inl hrec), .old (Covered.mixed hrec)⟩
    · exact ⟨.inl (.inr ⟨s, hs, hlv, rfl⟩), (goodBase_src hlv).2⟩
    · exact ⟨.inr hch, (compTestOf_iff hch).mp hc⟩
  · rintro ⟨(hrec | ⟨s, hs, hlv, rfl⟩) | hch, hcomp⟩
    · exact .inl (.inl hrec)
    · exact .inl (.inr ⟨s, hs, hlv, rfl⟩)
    · exact .inr ⟨hch, (compTestOf_iff hch).mpr hcomp⟩

private theorem compGoodBaseB_named {U : Pat} (h : compGoodBaseB U = true) :
    NamedC tabS (stem ++ U) :=
  compositeInput_named ((compGoodBaseB_iff U).mp h).2

noncomputable def nameU (U : Pat) : Option CutAddr :=
  nameOf compGoodBaseB (fun U => stem ++ U) (fun _ h => compGoodBaseB_named h) U

@[rcomp] theorem c_nameU : Computable nameU :=
  nameOf_comp c_compGoodBaseB (by comp) (fun _ h => compGoodBaseB_named h)

theorem nameU_spec {U : Pat} (h : compGoodBaseB U = true) :
    ∃ i, nameU U = some i ∧ ∃ z, HasRankRaw (stem ++ U) z ∧ denotesE epsStep i z :=
  nameOf_spec h

private theorem fam0_named : NamedC tabS (family epsStep 0) :=
  compositeInput_named family0_composite

noncomputable def nameFam0 : Option CutAddr :=
  nameOf (fun _ : Unit => true) (fun _ => family epsStep 0) (fun _ _ => fam0_named) ()

theorem nameFam0_spec :
    ∃ i, nameFam0 = some i ∧ denotesE epsStep i (⨆ M : ℕ, zr εF (M + 1)) := by
  obtain ⟨i, hi, x, rx, dx⟩ := nameOf_spec (b := fun _ : Unit => true)
    (f := fun _ => family epsStep 0) (h := fun _ _ => fam0_named) rfl
  obtain rfl := hasRankRaw_unique rx family0_rank
  exact ⟨i, hi, dx⟩

private theorem pb_named (m : ℕ) : NamedC tabS (stem ++ pb epsStep m) :=
  compositeInput_named (pb_composite m)

noncomputable def namePB (m : ℕ) : Option CutAddr :=
  nameOf (fun _ : ℕ => true) (fun m => stem ++ pb epsStep m) (fun m _ => pb_named m) m

@[rcomp] theorem c_namePB : Computable namePB :=
  nameOf_comp (Computable.const true) (by comp) (fun m _ => pb_named m)

theorem namePB_spec (m : ℕ) :
    ∃ i, namePB m = some i ∧ denotesE epsStep i (zr εF (m + 1)) := by
  obtain ⟨i, hi, x, rx, dx⟩ := nameOf_spec (b := fun _ : ℕ => true)
    (f := fun m => stem ++ pb epsStep m) (h := fun m _ => pb_named m) (a := m) rfl
  obtain rfl := hasRankRaw_unique rx (pb_block epsilon_jump m).rank
  exact ⟨i, hi, dx⟩

private theorem src_named {p : Src} (lp : p.lv4.isSome = true) :
    NamedC tabS (stem ++ p.im4 epsStep) :=
  compositeInput_named (goodBase_src lp).2

noncomputable def nameSrc (p : Src) : Option CutAddr :=
  nameOf (fun p : Src => p.lv4.isSome) (fun p => stem ++ p.im4 epsStep) (fun _ h => src_named h) p

@[rcomp] theorem c_nameSrc : Computable nameSrc :=
  nameOf_comp (by comp) (by comp) (fun _ h => src_named h)

theorem nameSrc_spec {p : Src} (lp : p.lv4.isSome = true) :
    ∃ i, nameSrc p = some i ∧ denotesE epsStep i (p.term.rank εF) := by
  obtain ⟨i, hi, x, rx, dx⟩ := nameOf_spec (b := fun p : Src => p.lv4.isSome)
    (f := fun p => stem ++ p.im4 epsStep) (h := fun _ h => src_named h) (a := p) lp
  obtain rfl := hasRankRaw_unique rx (src_base lp).1.rank
  exact ⟨i, hi, dx⟩

private theorem limBase_named {x : Src × ℕ} (h : lvLeB x.1 x.2 = true) :
    NamedC tabS (limBase x.1 x.2) := by
  obtain ⟨mp, hp, hm⟩ := (lvLeB_iff x.1 x.2).mp h
  exact compositeInput_named (limBase_composite hp hm)

noncomputable def nameLimBase (x : Src × ℕ) : Option CutAddr :=
  nameOf (fun x : Src × ℕ => lvLeB x.1 x.2) (fun x => limBase x.1 x.2)
    (fun _ h => limBase_named h) x

@[rcomp] theorem c_nameLimBase : Computable nameLimBase :=
  nameOf_comp c_lvLeB (by comp) (fun _ h => limBase_named h)

theorem nameLimBase_spec {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    ∃ i, nameLimBase (p, m) = some i ∧ denotesE epsStep i (limRank (p.term.rank εF) m) := by
  have h : lvLeB p m = true := (lvLeB_iff p m).mpr ⟨mp, hp, hm⟩
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨i, hi, x, rx, dx⟩ := nameOf_spec (b := fun x : Src × ℕ => lvLeB x.1 x.2)
    (f := fun x => limBase x.1 x.2) (h := fun _ h => limBase_named h) (a := (p, m)) h
  obtain rfl := hasRankRaw_unique rx (limBase_block lp m).rank
  exact ⟨i, hi, dx⟩

private theorem gBase_valid_ranked {x : Src × ℕ × ℕ} (h : x.1.lv4.isSome = true) :
    Valid (stem ++ gBase x.1 x.2.1 x.2.2) ∧ Ranked (stem ++ gBase x.1 x.2.1 x.2.2) :=
  ⟨(seqB_block epsilon_jump (src_base h).1 x.2.1 x.2.2).root.valid,
   (seqB_block epsilon_jump (src_base h).1 x.2.1 x.2.2).root.ranked⟩

noncomputable def compGBaseB (x : Src × ℕ × ℕ) : Bool :=
  x.1.lv4.isSome &&
  compTestOf (fun x : Src × ℕ × ℕ => x.1.lv4.isSome) (fun x => stem ++ gBase x.1 x.2.1 x.2.2)
    (fun _ h => gBase_valid_ranked h) x

@[rcomp] theorem c_compGBaseB : Computable compGBaseB := by
  have hb : Computable fun x : Src × ℕ × ℕ => x.1.lv4.isSome := by comp
  have hf : Computable fun x : Src × ℕ × ℕ => stem ++ gBase x.1 x.2.1 x.2.2 := by comp
  exact comp_and hb (compTestOf_comp hb hf _)

theorem compGBaseB_iff {p : Src} (lp : p.lv4.isSome = true) (m k : ℕ) :
    compGBaseB (p, m, k) = true ↔ CompositeInput (stem ++ gBase p m k) := by
  simp only [compGBaseB, lp, Bool.true_and]
  exact compTestOf_iff lp

private theorem gBase_named {x : Src × ℕ × ℕ} (h : compGBaseB x = true) :
    NamedC tabS (stem ++ gBase x.1 x.2.1 x.2.2) := by
  have lp : x.1.lv4.isSome = true := (Bool.and_eq_true_iff.mp h).1
  exact compositeInput_named ((compGBaseB_iff lp x.2.1 x.2.2).mp h)

noncomputable def nameGBase (x : Src × ℕ × ℕ) : Option CutAddr :=
  nameOf compGBaseB (fun x => stem ++ gBase x.1 x.2.1 x.2.2) (fun _ h => gBase_named h) x

@[rcomp] theorem c_nameGBase : Computable nameGBase :=
  nameOf_comp c_compGBaseB (by comp) (fun _ h => gBase_named h)

theorem nameGBase_spec {p : Src} (lp : p.lv4.isSome = true) {m k : ℕ}
    (hc : CompositeInput (stem ++ gBase p m k)) :
    ∃ i, nameGBase (p, m, k) = some i ∧ denotesE epsStep i (rB εF (p.term.rank εF) m k) := by
  have h : compGBaseB (p, m, k) = true := (compGBaseB_iff lp m k).mpr hc
  obtain ⟨i, hi, x, rx, dx⟩ := nameOf_spec (b := compGBaseB)
    (f := fun x : Src × ℕ × ℕ => stem ++ gBase x.1 x.2.1 x.2.2)
    (h := fun _ h => gBase_named h) (a := (p, m, k)) h
  obtain rfl := hasRankRaw_unique rx (seqB_block epsilon_jump (src_base lp).1 m k).rank
  exact ⟨i, hi, dx⟩

private theorem gTwin_valid_ranked {x : Src × Src × ℕ × ℕ}
    (h : (x.1.lv4.isSome && x.2.1.lv4.isSome) = true) :
    Valid (gTwin x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ Ranked (gTwin x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  obtain ⟨lp, lq⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(gTwin_block lp lq x.2.2.1 x.2.2.2).root.valid,
    (gTwin_block lp lq x.2.2.1 x.2.2.2).root.ranked⟩

noncomputable def compGTwinB (x : Src × Src × ℕ × ℕ) : Bool :=
  (x.1.lv4.isSome && x.2.1.lv4.isSome) &&
  compTestOf (fun x : Src × Src × ℕ × ℕ => x.1.lv4.isSome && x.2.1.lv4.isSome)
    (fun x => gTwin x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ h => gTwin_valid_ranked h) x

@[rcomp] theorem c_compGTwinB : Computable compGTwinB := by
  have hb : Computable fun x : Src × Src × ℕ × ℕ => x.1.lv4.isSome && x.2.1.lv4.isSome := by comp
  have hf : Computable fun x : Src × Src × ℕ × ℕ => gTwin x.1 x.2.1 x.2.2.1 x.2.2.2 := by comp
  exact comp_and hb (compTestOf_comp hb hf _)

theorem compGTwinB_iff {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (m k : ℕ) :
    compGTwinB (p, q, m, k) = true ↔ CompositeInput (gTwin p q m k) := by
  have h : (p.lv4.isSome && q.lv4.isSome) = true := by simp [lp, lq]
  simp only [compGTwinB, h, Bool.true_and]
  exact compTestOf_iff h

private theorem gTwin_named {x : Src × Src × ℕ × ℕ} (h : compGTwinB x = true) :
    NamedC tabS (gTwin x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hpq := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨lp, lq⟩ := Bool.and_eq_true_iff.mp hpq
  exact compositeInput_named ((compGTwinB_iff lp lq x.2.2.1 x.2.2.2).mp h)

noncomputable def nameGTwin (x : Src × Src × ℕ × ℕ) : Option CutAddr :=
  nameOf compGTwinB (fun x => gTwin x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ h => gTwin_named h) x

@[rcomp] theorem c_nameGTwin : Computable nameGTwin :=
  nameOf_comp c_compGTwinB (by comp) (fun _ h => gTwin_named h)

theorem nameGTwin_spec {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) {m k : ℕ}
    (hc : CompositeInput (gTwin p q m k)) :
    ∃ i, nameGTwin (p, q, m, k) = some i ∧ ∃ gR, HasRankRaw (gTwin p q m k) gR ∧ denotesE epsStep i gR :=
  nameOf_spec ((compGTwinB_iff lp lq m k).mpr hc)

private theorem xTwin_valid_ranked {x : Src × Src × ℕ × ℕ × ℕ}
    (h : (x.1.lv4.isSome && x.2.1.lv4.isSome) = true) :
    Valid (xTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
    Ranked (xTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  obtain ⟨lp, lq⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(xTwin_block lp lq x.2.2.1 x.2.2.2.1 x.2.2.2.2).root.valid,
    (xTwin_block lp lq x.2.2.1 x.2.2.2.1 x.2.2.2.2).root.ranked⟩

noncomputable def compXTwinB (x : Src × Src × ℕ × ℕ × ℕ) : Bool :=
  (x.1.lv4.isSome && x.2.1.lv4.isSome) &&
  compTestOf (fun x : Src × Src × ℕ × ℕ × ℕ => x.1.lv4.isSome && x.2.1.lv4.isSome)
    (fun x => xTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _ h => xTwin_valid_ranked h) x

@[rcomp] theorem c_compXTwinB : Computable compXTwinB := by
  have hb : Computable fun x : Src × Src × ℕ × ℕ × ℕ => x.1.lv4.isSome && x.2.1.lv4.isSome := by comp
  have hf : Computable fun x : Src × Src × ℕ × ℕ × ℕ => xTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by comp
  exact comp_and hb (compTestOf_comp hb hf _)

theorem compXTwinB_iff {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (m k h : ℕ) :
    compXTwinB (p, q, m, k, h) = true ↔ CompositeInput (xTwin p q m k h) := by
  have hpq : (p.lv4.isSome && q.lv4.isSome) = true := by simp [lp, lq]
  simp only [compXTwinB, hpq, Bool.true_and]
  exact compTestOf_iff hpq

private theorem iTwin_valid_ranked {x : Src × Src × Src × ℕ × ℕ}
    (h : (x.1.lv4.isSome && x.2.1.lv4.isSome && x.2.2.1.lv4.isSome) = true) :
    Valid (iTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
    Ranked (iTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  obtain ⟨hpq, lr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨lp, lq⟩ := Bool.and_eq_true_iff.mp hpq
  exact ⟨(iTwin_block lp lq lr x.2.2.2.1 x.2.2.2.2).root.valid,
    (iTwin_block lp lq lr x.2.2.2.1 x.2.2.2.2).root.ranked⟩

noncomputable def compITwinB (x : Src × Src × Src × ℕ × ℕ) : Bool :=
  (x.1.lv4.isSome && x.2.1.lv4.isSome && x.2.2.1.lv4.isSome) &&
  compTestOf (fun x : Src × Src × Src × ℕ × ℕ => x.1.lv4.isSome && x.2.1.lv4.isSome && x.2.2.1.lv4.isSome)
    (fun x => iTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _ h => iTwin_valid_ranked h) x

@[rcomp] theorem c_compITwinB : Computable compITwinB := by
  have hb : Computable fun x : Src × Src × Src × ℕ × ℕ => x.1.lv4.isSome && x.2.1.lv4.isSome && x.2.2.1.lv4.isSome := by comp
  have hf : Computable fun x : Src × Src × Src × ℕ × ℕ => iTwin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by comp
  exact comp_and hb (compTestOf_comp hb hf _)

theorem compITwinB_iff {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) (m k : ℕ) :
    compITwinB (p, q, r, m, k) = true ↔ CompositeInput (iTwin p q r m k) := by
  have hpqr : (p.lv4.isSome && q.lv4.isSome && r.lv4.isSome) = true := by simp [lp, lq, lr]
  simp only [compITwinB, hpqr, Bool.true_and]
  exact compTestOf_iff hpqr

/-! ### E.2 Computable `mBoundOpt` and `kBoundOpt` -/

private theorem mBoundOpt_ex (U : Pat) (h : (compGoodBaseB U && ltOpt (nameU U) nameFam0) = true) :
    ∃ M, (if ltOpt (nameU U) (namePB M) then some M else none : Option ℕ).isSome = true := by
  obtain ⟨hU, hlt⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨iU, hiU, z, _, diU⟩ := nameU_spec hU
  obtain ⟨iF, hiF, diF⟩ := nameFam0_spec
  have hz : z < ⨆ M : ℕ, zr εF (M + 1) := (ltOpt_iff hiU hiF diU diF).mp hlt
  obtain ⟨M, hM⟩ := Ordinal.lt_iSup_iff.mp hz
  obtain ⟨iP, hiP, diP⟩ := namePB_spec M
  have hltM : ltOpt (nameU U) (namePB M) = true := (ltOpt_iff hiU hiP diU diP).mpr hM
  exact ⟨M, by rw [if_pos hltM]; rfl⟩

noncomputable def mBoundOpt (U : Pat) : Option ℕ :=
  findOpt (fun U M => if ltOpt (nameU U) (namePB M) then some M else none)
    (fun U => compGoodBaseB U && ltOpt (nameU U) nameFam0) mBoundOpt_ex U

@[rcomp] theorem c_mBoundOpt : Computable mBoundOpt := by
  have hp : Computable fun x : Pat × ℕ => if ltOpt (nameU x.1) (namePB x.2) then some x.2 else none := by comp
  have hb : Computable fun U : Pat => compGoodBaseB U && ltOpt (nameU U) nameFam0 := by comp
  exact findOpt_comp hp hb mBoundOpt_ex

theorem mBoundOpt_spec {U : Pat} {z : O} (hU : compGoodBaseB U = true)
    (rz : HasRankRaw (stem ++ U) z) (hz : z < ⨆ M : ℕ, zr εF (M + 1)) :
    ∃ M₀, mBoundOpt U = some M₀ ∧ z < zr εF (M₀ + 1) := by
  obtain ⟨iU, hiU, z', rz', diU⟩ := nameU_spec hU
  obtain rfl := hasRankRaw_unique rz rz'
  obtain ⟨iF, hiF, diF⟩ := nameFam0_spec
  have hb : (compGoodBaseB U && ltOpt (nameU U) nameFam0) = true := by
    rw [Bool.and_eq_true]; exact ⟨hU, (ltOpt_iff hiU hiF diU diF).mpr hz⟩
  obtain ⟨M₀, M₁, hfo, hpk⟩ := findOpt_some (h := mBoundOpt_ex) hb
  split_ifs at hpk with hlt
  · have hEq := Option.some.inj hpk
    subst hEq
    obtain ⟨iP, hiP, diP⟩ := namePB_spec M₁
    exact ⟨M₁, hfo, (ltOpt_iff hiU hiP diU diP).mp hlt⟩

private noncomputable def kBoundP (x : Pat × Src × ℕ) (j : ℕ) : Option ℕ :=
  if ltOpt (nameU x.1) (nameGBase (x.2.1, x.2.2, j)) then some j else none

private noncomputable def kBoundB (x : Pat × Src × ℕ) : Bool :=
  compGoodBaseB x.1 && lvLeB x.2.1 x.2.2 && ltOpt (nameU x.1) (nameLimBase (x.2.1, x.2.2))

private theorem kBoundOpt_ex (x : Pat × Src × ℕ) (h : kBoundB x = true) :
    ∃ j, (kBoundP x j).isSome = true := by
  unfold kBoundB at h
  obtain ⟨h1, hlt⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hU, hlv⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨mp, hp, hm⟩ := (lvLeB_iff x.2.1 x.2.2).mp hlv
  have lp : x.2.1.lv4.isSome = true := by simp [hp]
  obtain ⟨iU, hiU, z, _, diU⟩ := nameU_spec hU
  obtain ⟨iL, hiL, diL⟩ := nameLimBase_spec hp hm
  have hz : z < limRank (x.2.1.term.rank εF) x.2.2 := (ltOpt_iff hiU hiL diU diL).mp hlt
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
  obtain ⟨iG, hiG, diG⟩ := nameGBase_spec lp (goodBase_seq hp x.2.2 j hm).2
  have hltj : ltOpt (nameU x.1) (nameGBase (x.2.1, x.2.2, j)) = true :=
    (ltOpt_iff hiU hiG diU diG).mpr hj
  exact ⟨j, by simp only [kBoundP, if_pos hltj]; rfl⟩

noncomputable def kBoundOpt (x : Pat × Src × ℕ) : Option ℕ :=
  findOpt kBoundP kBoundB kBoundOpt_ex x

@[rcomp] theorem c_kBoundOpt : Computable kBoundOpt := by
  have hp : Computable fun x : (Pat × Src × ℕ) × ℕ => kBoundP x.1 x.2 := by
    unfold kBoundP; comp
  have hb : Computable kBoundB := by
    have h : Computable fun x : Pat × Src × ℕ => kBoundB x := by
      unfold kBoundB; comp
    exact h
  exact findOpt_comp hp hb kBoundOpt_ex

theorem kBoundOpt_spec {U : Pat} {p : Src} {mp m : ℕ} {z : O}
    (hU : compGoodBaseB U = true) (rz : HasRankRaw (stem ++ U) z)
    (hp : p.lv4 = some mp) (hm : mp ≤ m) (hz : z < limRank (p.term.rank εF) m) :
    ∃ K, kBoundOpt (U, p, m) = some K ∧ z < rB εF (p.term.rank εF) m K := by
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨iU, hiU, z', rz', diU⟩ := nameU_spec hU
  obtain rfl := hasRankRaw_unique rz rz'
  obtain ⟨iL, hiL, diL⟩ := nameLimBase_spec hp hm
  have hb : kBoundB (U, p, m) = true := by
    unfold kBoundB
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hU, (lvLeB_iff p m).mpr ⟨mp, hp, hm⟩⟩, (ltOpt_iff hiU hiL diU diL).mpr hz⟩
  obtain ⟨K, j, hfo, hpk⟩ := findOpt_some (p := kBoundP) (b := kBoundB) (h := kBoundOpt_ex) (a := (U, p, m)) hb
  unfold kBoundP at hpk
  split_ifs at hpk with hlt
  · have hEq := Option.some.inj hpk
    subst hEq
    obtain ⟨iG, hiG, diG⟩ := nameGBase_spec lp (goodBase_seq hp m j hm).2
    exact ⟨j, hfo, (ltOpt_iff hiU hiG diU diG).mp hlt⟩

/-! ### E.3 Computable `validMKB`, `existsMKB`, `closingGB`, `exprGB`, `indexGB` -/

noncomputable def validMKCoreB (U : Pat) (p q : Src) (m k : ℕ) : Bool :=
  compGBaseB (p, m, k) &&
  compGTwinB (p, q, m, k) &&
  ltOpt (nameU U) (nameGTwin (p, q, m, k)) &&
  (leOpt (nameGBase (p, m, k)) (nameU U) || (lvOK p q m k && leOpt (nameSrc p) (nameU U)))

@[rcomp] theorem c_validMKCoreB :
    Computable fun x : Pat × Src × Src × ℕ × ℕ => validMKCoreB x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  comp

theorem validMKCoreB_iff {U : Pat} {p q : Src} {m k : ℕ} {extra : Pat}
    (hU : compGoodBaseB U = true) (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) :
    (validMKCoreB U p q m k = true ∧ CompositeInput extra) ↔ ValidMK U p q m k extra := by
  unfold validMKCoreB ValidMK
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hB, hG⟩, hlt⟩, hlo⟩, cE⟩
    have cB := (compGBaseB_iff lp m k).mp hB
    have cG := (compGTwinB_iff lp lq m k).mp hG
    obtain ⟨iU, hiU, z, rz, diU⟩ := nameU_spec hU
    obtain ⟨iB, hiB, diB⟩ := nameGBase_spec lp cB
    obtain ⟨iG, hiG, gR, rg, diG⟩ := nameGTwin_spec lp lq cG
    obtain ⟨iS, hiS, diS⟩ := nameSrc_spec lp
    have rb := (seqB_block epsilon_jump (src_base lp).1 m k).rank
    refine ⟨cB, cG, cE, z, _, gR, rz, rb, rg, (ltOpt_iff hiU hiG diU diG).mp hlt, ?_⟩
    rcases hlo with h1 | ⟨hlv, h2⟩
    · exact .inl ((leOpt_iff hiB hiU diB diU).mp h1)
    · exact .inr ⟨hlv, (leOpt_iff hiS hiU diS diU).mp h2⟩
  · rintro ⟨cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
    have hB := (compGBaseB_iff lp m k).mpr cB
    have hG := (compGTwinB_iff lp lq m k).mpr cG
    obtain ⟨iU, hiU, z', rz', diU⟩ := nameU_spec hU
    obtain rfl := hasRankRaw_unique rz rz'
    obtain ⟨iB, hiB, diB⟩ := nameGBase_spec lp cB
    obtain ⟨iG, hiG, gR', rg', diG⟩ := nameGTwin_spec lp lq cG
    obtain rfl := hasRankRaw_unique rg rg'
    obtain ⟨iS, hiS, diS⟩ := nameSrc_spec lp
    have hzB_eq : zB = rB εF (p.term.rank εF) m k :=
      hasRankRaw_unique rb (seqB_block epsilon_jump (src_base lp).1 m k).rank
    refine ⟨⟨⟨⟨hB, hG⟩, (ltOpt_iff hiU hiG diU diG).mpr hzg⟩, ?_⟩, cE⟩
    rcases hlo with h1 | ⟨hlv, h2⟩
    · exact .inl ((leOpt_iff hiB hiU diB diU).mpr (hzB_eq ▸ h1))
    · exact .inr ⟨hlv, (leOpt_iff hiS hiU diS diU).mpr h2⟩

/-- Generic bounded `(m, k)` search over a computable extra-composite test `exB m k`. -/
noncomputable def existsMKGenB (exB : ℕ → ℕ → Bool) (U : Pat) (p q : Src) : Bool :=
  match p.lv4, mBoundOpt U with
  | some mp, some M₀ =>
    (List.range (max M₀ mp + 1)).any fun m =>
      if m < mp then
        validMKCoreB U p q m 0 && exB m 0
      else
        match kBoundOpt (U, p, m) with
        | some kMax => (List.range (kMax + 1)).any fun k => validMKCoreB U p q m k && exB m k
        | none => false
  | _, _ => false

theorem existsMKGenB_iff {U : Pat} {p q : Src} {extra : ℕ → ℕ → Pat} {exB : ℕ → ℕ → Bool}
    (hU : compGoodBaseB U = true) (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (hex : ∀ m k, exB m k = true ↔ CompositeInput (extra m k)) :
    existsMKGenB exB U p q = true ↔ ∃ m k, ValidMK U p q m k (extra m k) := by
  obtain ⟨mp, hp⟩ := Option.isSome_iff_exists.mp lp
  unfold existsMKGenB
  rw [hp]
  constructor
  · intro h
    cases hmB : mBoundOpt U with
    | none => rw [hmB] at h; cases h
    | some M₀ =>
      rw [hmB] at h
      obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h
      split_ifs at hm with hlt
      · obtain ⟨hc, he⟩ := Bool.and_eq_true_iff.mp hm
        exact ⟨m, 0, (validMKCoreB_iff hU lp lq).mp ⟨hc, (hex m 0).mp he⟩⟩
      · cases hkB : kBoundOpt (U, p, m) with
        | none => rw [hkB] at hm; cases hm
        | some kMax =>
          rw [hkB] at hm
          obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hm
          obtain ⟨hc, he⟩ := Bool.and_eq_true_iff.mp hk
          exact ⟨m, k, (validMKCoreB_iff hU lp lq).mp ⟨hc, (hex m k).mp he⟩⟩
  · rintro ⟨m, k, hV⟩
    have ⟨hc, cE⟩ := (validMKCoreB_iff hU lp lq).mpr hV
    obtain ⟨_, cG, _, z, zB, gR, rz, rb, rg, hzg, hlo⟩ := hV
    obtain ⟨hlt0, hk0, hlim⟩ := gtwin_mk_facts hp lq rb cG rg hzg
    obtain ⟨M₀, hmB, hM₀_lt⟩ := mBoundOpt_spec hU rz hlt0
    rw [hmB]
    have hm_le : m ≤ max M₀ mp := by
      rcases level_m_bound lp rb hM₀_lt hlo with hlt | ⟨_, hp'⟩
      · exact le_trans (Nat.le_of_lt_succ hlt) (le_max_left _ _)
      · rw [hp] at hp'; cases Option.some.inj hp'; exact le_max_right _ _
    refine List.any_eq_true.mpr ⟨m, List.mem_range.mpr (by omega), ?_⟩
    split_ifs with hlt
    · have rfl_k : k = 0 := hk0 hlt
      subst rfl_k
      exact Bool.and_eq_true_iff.mpr ⟨hc, (hex m 0).mpr cE⟩
    · have hm_ge : mp ≤ m := Nat.le_of_not_lt hlt
      obtain ⟨kMax, hkB, hK_lt⟩ := kBoundOpt_spec hU rz hp hm_ge (hlim hm_ge)
      rw [hkB]
      have hk_le : k ≤ kMax := by
        rcases hlo with hzB_le | ⟨hlv, _⟩
        · obtain ⟨hV', _⟩ := src_base lp
          have hzB_eq : zB = rB εF (p.term.rank εF) m k :=
            hasRankRaw_unique rb (seqB_block epsilon_jump hV' m k).rank
          have hlt_k : rB εF (p.term.rank εF) m k < rB εF (p.term.rank εF) m kMax :=
            (hzB_eq ▸ hzB_le).trans_lt hK_lt
          by_contra hnot
          exact not_lt.mpr (rB_mono _ m (by omega)) hlt_k
        · rw [(lvOK_spec hlv).1]; exact Nat.zero_le _
      refine List.any_eq_true.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
      exact Bool.and_eq_true_iff.mpr ⟨hc, (hex m k).mpr cE⟩

@[rcomb] theorem r_existsMKGenB {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ]
    {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
    {f0 : γ → ℕ → ℕ → Bool} {a1 : γ → Pat} {a2 a3 : γ → Src}
    (h0 : RC F (fun p : γ × ℕ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2)
    (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) :
    RC F I R fun c => existsMKGenB (f0 c) (a1 c) (a2 c) (a3 c) := by
  unfold existsMKGenB
  rc <;> tauto

noncomputable def closingGB (P : Pat) : Bool :=
  compGoodBaseB (baseOf P) &&
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      p.lv4.isSome && q.lv4.isSome &&
      decide (P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q)) &&
      existsMKGenB (fun m k => compGTwinB (p, q, m, k)) (baseOf P) p q

@[rcomp] theorem c_closingGB : Computable closingGB := by
  have h : Computable fun P : Pat => closingGB P := by comp
  exact h

theorem closingGB_iff (P : Pat) : closingGB P = true ↔ ClosingG P := by
  rw [closingG_iff]
  unfold closingGB
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, compGoodBaseB_iff, and_assoc]
  constructor
  · rintro ⟨hgb, cU, p, hp, q, hq, lp, lq, hP, hex⟩
    have hU : compGoodBaseB (baseOf P) = true := (compGoodBaseB_iff _).mpr ⟨hgb, cU⟩
    exact ⟨hgb, cU, p, hp, q, hq, lp, lq, hP,
      (existsMKGenB_iff hU lp lq (fun m k => compGTwinB_iff lp lq m k)).mp hex⟩
  · rintro ⟨hgb, cU, p, hp, q, hq, lp, lq, hP, hex⟩
    have hU : compGoodBaseB (baseOf P) = true := (compGoodBaseB_iff _).mpr ⟨hgb, cU⟩
    exact ⟨hgb, cU, p, hp, q, hq, lp, lq, hP,
      (existsMKGenB_iff hU lp lq (fun m k => compGTwinB_iff lp lq m k)).mpr hex⟩

noncomputable def exprGB (P : Pat) : Bool :=
  compGoodBaseB (baseOf P) &&
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      (segBySz [()] P.length).any fun e =>
        p.lv4.isSome && q.lv4.isSome &&
        decide (P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))) &&
        existsMKGenB (fun m k => compXTwinB (p, q, m, k, e.ht)) (baseOf P) p q

@[rcomp] theorem c_exprGB : Computable exprGB := by
  have h : Computable fun P : Pat => exprGB P := by comp
  exact h

theorem exprGB_iff (P : Pat) : exprGB P = true ↔ ExprG P := by
  rw [exprG_iff]
  unfold exprGB
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, compGoodBaseB_iff, and_assoc]
  constructor
  · rintro ⟨hgb, cU, p, hp, q, hq, e, he, lp, lq, hP, hex⟩
    have hU : compGoodBaseB (baseOf P) = true := (compGoodBaseB_iff _).mpr ⟨hgb, cU⟩
    exact ⟨hgb, cU, p, hp, q, hq, e, he, lp, lq, hP,
      (existsMKGenB_iff hU lp lq (fun m k => compXTwinB_iff lp lq m k e.ht)).mp hex⟩
  · rintro ⟨hgb, cU, p, hp, q, hq, e, he, lp, lq, hP, hex⟩
    have hU : compGoodBaseB (baseOf P) = true := (compGoodBaseB_iff _).mpr ⟨hgb, cU⟩
    exact ⟨hgb, cU, p, hp, q, hq, e, he, lp, lq, hP,
      (existsMKGenB_iff hU lp lq (fun m k => compXTwinB_iff lp lq m k e.ht)).mpr hex⟩

noncomputable def indexGB (P : Pat) : Bool :=
  compGoodBaseB (baseOf P) &&
  (srcsBySize P.length).any fun p =>
    (srcsBySize P.length).any fun q =>
      (srcsBySize P.length).any fun r =>
        p.lv4.isSome && q.lv4.isSome && r.lv4.isSome &&
        decide (P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P)))) &&
        existsMKGenB (fun m k => compITwinB (p, q, r, m, k)) (baseOf P) p q

@[rcomp] theorem c_indexGB : Computable indexGB := by
  have h : Computable fun P : Pat => indexGB P := by comp
  exact h

theorem indexGB_iff (P : Pat) : indexGB P = true ↔ IndexG P := by
  rw [indexG_iff]
  unfold indexGB
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_iff, compGoodBaseB_iff, and_assoc]
  constructor
  · rintro ⟨hgb, cU, p, hp, q, hq, r, hr, lp, lq, lr, hP, hex⟩
    have hU : compGoodBaseB (baseOf P) = true := (compGoodBaseB_iff _).mpr ⟨hgb, cU⟩
    exact ⟨hgb, cU, p, hp, q, hq, r, hr, lp, lq, lr, hP,
      (existsMKGenB_iff hU lp lq (fun m k => compITwinB_iff lp lq lr m k)).mp hex⟩
  · rintro ⟨hgb, cU, p, hp, q, hq, r, hr, lp, lq, lr, hP, hex⟩
    have hU : compGoodBaseB (baseOf P) = true := (compGoodBaseB_iff _).mpr ⟨hgb, cU⟩
    exact ⟨hgb, cU, p, hp, q, hq, r, hr, lp, lq, lr, hP,
      (existsMKGenB_iff hU lp lq (fun m k => compITwinB_iff lp lq lr m k)).mpr hex⟩

/-! ### E.4 `twiceClosingB`, `covered13B`, `restKB`, `restDecided`, and `ordR_test` -/

noncomputable def twiceClosingB (P : Pat) : Bool :=
  match twiceTwin P (twiceFuel P) with
  | none => false
  | some Q => closingGB Q

@[rcomp] theorem c_twiceClosingB : Computable twiceClosingB := by
  have h : Computable fun P : Pat => twiceClosingB P := by comp
  exact h

theorem twiceClosingB_iff (P : Pat) : twiceClosingB P = true ↔ TwiceClosing P := by
  unfold twiceClosingB TwiceClosing
  cases h : twiceTwin P (twiceFuel P) with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro n Q ⟨hn, _⟩
    have hQ := (twiceTwin_exists_iff P Q).mp ⟨n, hn⟩
    rw [h] at hQ; cases hQ
  | some Q =>
    rw [closingGB_iff]
    constructor
    · intro hC; exact ⟨twiceFuel P, Q, h, hC⟩
    · rintro ⟨n, Q', hn, hC⟩
      have hQ' := (twiceTwin_exists_iff P Q').mp ⟨n, hn⟩
      rw [h] at hQ'
      cases Option.some.inj hQ'
      exact hC

noncomputable def covered13B (P : Pat) : Bool :=
  closingGB P || selfClosingB P || indexClosingB P || readerClosingB P ||
  twiceClosingB P || exprClosingB P || exprGB P || indexGB P ||
  sameGB P || wordGB P || epsGB P || innerGB P ||
  epsCB P || innerCB P || fixGB P || allWB P || innerWB P

@[rcomp] theorem c_covered13B : Computable covered13B := by
  have h : Computable fun P : Pat => covered13B P := by comp
  exact h

theorem covered13B_iff (P : Pat) : covered13B P = true ↔ Covered13 P := by
  unfold covered13B Covered13 Covered12 Covered11 Covered10 Covered9 Covered8 Covered7
    Covered6 Covered5 Covered4 Covered3
  simp only [Bool.or_eq_true, closingGB_iff, selfClosingB_iff, indexClosingB_iff,
    readerClosingB_iff, twiceClosingB_iff, exprClosingB_iff, exprGB_iff, indexGB_iff,
    sameGB_iff, wordGB_iff, epsGB_iff, innerGB_iff, epsCB_iff, innerCB_iff, fixGB_iff,
    allWB_iff, innerWB_iff, or_assoc]

noncomputable def restKB (P : Pat) : Bool :=
  decide (Raw.case P = .limit) && covered13B P && (chainInB P || selfClosingB P || readInB P)

@[rcomp] theorem c_restKB : Computable restKB := by
  have h : Computable fun P : Pat => restKB P := by comp
  exact h

theorem restKB_iff (P : Pat) : restKB P = true ↔ RestK P := by
  unfold restKB RestK
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, covered13B_iff,
    chainInB_iff, selfClosingB_iff, readInB_iff, and_assoc, or_assoc]

/-- **`RestK` is unconditionally computable (Mathlib `ComputablePred`).** -/
theorem restK_computable : ComputablePred RestK :=
  pred_of c_restKB restKB_iff

/-- **Resolves `RoadCrossRoot.Open.RestDecided` (`BLOCKED-OPUS56` item #14).** -/
theorem restDecided : Open.RestDecided :=
  ⟨restKB, c_restKB, fun P _ _ _ => restKB_iff P⟩

/-- Leaf test for `OrdR`: `leafK P || restKB P`. -/
noncomputable def leafR (P : Pat) : Bool := leafK P || restKB P

@[rcomp] theorem c_leafR : Computable leafR := by
  have h : Computable fun P : Pat => leafR P := by comp
  exact h

private theorem jointInput_bind {L₁ L₂ : Pat → Prop} {P : Pat}
    (h : JointInput L₁ P) (f : ∀ Q, L₁ Q → JointInput L₂ Q) : JointInput L₂ P := by
  induction h with
  | leaf hL => exact f _ hL
  | _ => constructor <;> assumption

theorem clsR_iff (P : Pat) : Cls leafR P ↔ OrdR P := by
  constructor
  · intro h
    have h' : JointInput (fun Q => leafR Q = true) P := h
    exact jointInput_bind h' fun Q hQ => by
      rcases Bool.or_eq_true_iff.mp hQ with hK | hR
      · have hOrd : OrdK Q := cls_iff.mp (JointInput.leaf hK)
        exact hOrd.mono fun R hR => .inl hR
      · exact JointInput.leaf (.inr ((restKB_iff Q).mp hR))
  · intro h
    change JointInput (fun Q => leafR Q = true) P
    exact jointInput_bind h fun Q hQ => by
      rcases hQ with hW | hR
      · have hCls : JointInput (fun R => leafK R = true) Q := cls_iff.mpr (JointInput.leaf hW)
        exact hCls.mono fun R hR => Bool.or_eq_true_iff.mpr (.inl hR)
      · exact JointInput.leaf (Bool.or_eq_true_iff.mpr (.inr ((restKB_iff Q).mpr hR)))

/-- **One partial recursive test decides `OrdR` on every valid ranked tape.** -/
theorem ordR_test :
    ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧
      ∀ P, ∀ b ∈ f P, b = true ↔ OrdR P :=
  class_test c_leafR clsR_iff


end LogicUnity.CrossRepo.GeminiCrossRootRestComp

#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestComp.c_restKB
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestComp.restKB_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestComp.restK_computable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestComp.restDecided
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestComp.ordR_test

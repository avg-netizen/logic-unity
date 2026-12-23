import CoitGameDist
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakLong

/-!
# Orders closed under descending sequences

`ClosedDown P c`: a descending sequence in P of ordinal length, with at most c elements, has a lower bound.

* `ClosedDown.distrib`: such an order is distributive for c many open dense sets; it is enough that a dense part is closed (`distrib_of_dense`).
* `FilterSys.answers_long`: a closed system answers also in the game of length |Ω|⁺.
* `FilterSys.measure`: so if 2^κ = κ⁺, a closed system gives a normal measure on all subsets. Distributivity alone gives, by `CoitGameDist`,
  the games with at most |Ω| steps only.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u v

/-- Descending sequences of ordinal length with at most c elements have a lower bound. For length 0: P is not empty. -/
def ClosedDown (P : Type v) [Preorder P] (c : Cardinal.{u}) : Prop :=
  ∀ (a : Ordinal.{u}) (s : Iio a → P), a.card ≤ c → Antitone s → ∃ p, ∀ b, p ≤ s b

theorem ClosedDown.nonempty {P : Type v} [Preorder P] {c : Cardinal.{u}} (cl : ClosedDown P c) : Nonempty P := by
  obtain ⟨p, -⟩ := cl 0 (fun b => absurd (mem_Iio.mp b.2) not_lt_zero) (by simp) fun b => absurd (mem_Iio.mp b.2) not_lt_zero
  exact ⟨p⟩

section
variable {P : Type v} [Preorder P] {c : Cardinal.{u}} (Q : ∀ a : Ordinal.{u}, (Iio a → P) → P → Prop)

open Classical in
/-- An element with C, if there is one. -/
noncomputable def pick (p0 : P) (C : P → Prop) : P := if k : ∃ q, C q then k.choose else p0

omit [Preorder P] in
theorem pick_spec (p0 : P) {C : P → Prop} (k : ∃ q, C q) : C (pick p0 C) := by
  rw [pick, dif_pos k]; exact k.choose_spec

/-- At step a an element below the earlier ones that meets the requirement, if there is one. -/
noncomputable def dseq (p0 : P) : Ordinal.{u} → P := WellFoundedLT.fix fun a h =>
  pick p0 fun q => (∀ b : Iio a, q ≤ h b.1 b.2) ∧ Q a (fun b => h b.1 b.2) q

theorem dseq_def (p0 : P) (a : Ordinal.{u}) : dseq Q p0 a =
    pick p0 fun q => (∀ b : Iio a, q ≤ dseq Q p0 b) ∧ Q a (fun b => dseq Q p0 b) q := WellFoundedLT.fix_eq _ a

variable {Q}

/-- The value at a depends on the requirements up to a only. -/
theorem dseq_congr {Q' : ∀ a : Ordinal.{u}, (Iio a → P) → P → Prop} (p0 : P) {a : Ordinal.{u}} (h : ∀ b ≤ a, Q b = Q' b) :
    dseq Q p0 a = dseq Q' p0 a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have e : (fun b : Iio a => dseq Q p0 b) = fun b : Iio a => dseq Q' p0 b := funext fun b =>
      ih b.1 b.2 fun d hd => h d (hd.trans (mem_Iio.mp b.2).le)
    have e' : (fun q => (∀ b : Iio a, q ≤ dseq Q p0 b) ∧ Q a (fun b => dseq Q p0 b) q) =
        fun q => (∀ b : Iio a, q ≤ dseq Q' p0 b) ∧ Q' a (fun b => dseq Q' p0 b) q := by
      funext q; rw [e, h a le_rfl]
      exact congrArg (· ∧ _) (forall_congr fun b => congrArg (q ≤ ·) (congrFun e b))
    rw [dseq_def, dseq_def]
    exact congrArg (pick p0) e'

/-- **A descending sequence that meets requirements** which depend on the sequence so far. -/
theorem dseq_spec (cl : ClosedDown P c) (p0 : P) {δ : Ordinal.{u}} (small : ∀ a < δ, a.card ≤ c)
    (dense : ∀ a < δ, ∀ s p, ∃ q ≤ p, Q a s q) :
    (∀ a b, a ≤ b → b < δ → dseq Q p0 b ≤ dseq Q p0 a) ∧ ∀ a < δ, Q a (fun b => dseq Q p0 b) (dseq Q p0 a) := by
  have key (a : Ordinal.{u}) : a < δ → (∀ b : Iio a, dseq Q p0 a ≤ dseq Q p0 b) ∧ Q a (fun b => dseq Q p0 b) (dseq Q p0 a) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      obtain ⟨p, hp⟩ := cl a (fun b => dseq Q p0 b) (small a ha) fun b d l => by
        rcases l.lt_or_eq with l | l
        · exact (ih d.1 d.2 ((mem_Iio.mp d.2).trans ha)).1 ⟨b.1, l⟩
        · rw [l]
      obtain ⟨q, hq, hQ⟩ := dense a ha (fun b => dseq Q p0 b) p
      have k : ∃ q, (∀ b : Iio a, q ≤ dseq Q p0 b) ∧ Q a (fun b => dseq Q p0 b) q := ⟨q, fun b => hq.trans (hp b), hQ⟩
      rw [dseq_def Q p0 a]; exact pick_spec p0 k
  refine ⟨fun a b l hb => ?_, fun a ha => (key a ha).2⟩
  rcases l.lt_or_eq with l | l
  · exact (key b hb).1 ⟨a, l⟩
  · rw [l]

theorem descend (cl : ClosedDown P c) {δ : Ordinal.{u}} (small : ∀ a < δ, a.card ≤ c) (dense : ∀ a < δ, ∀ s p, ∃ q ≤ p, Q a s q) :
    ∃ s : Ordinal.{u} → P, (∀ a b, a ≤ b → b < δ → s b ≤ s a) ∧ ∀ a < δ, Q a (fun b => s b) (s a) := by
  obtain ⟨p0⟩ := cl.nonempty
  exact ⟨_, dseq_spec cl p0 small dense⟩

end

/-- **Closed orders are distributive.** -/
theorem ClosedDown.distrib {P : Type v} [Preorder P] {c : Cardinal.{u}} (cl : ClosedDown P c) : Distrib P c := by
  intro T D hT down dense p
  have cl' : ClosedDown (Iic p) c := fun a s ha hs => by
    rcases eq_or_ne a 0 with rfl | h0
    · exact ⟨⟨p, le_rfl⟩, fun b => absurd (mem_Iio.mp b.2) not_lt_zero⟩
    · obtain ⟨q, hq⟩ := cl a (fun b => (s b).1) ha hs
      exact ⟨⟨q, (hq ⟨0, pos_iff_ne_zero.mpr h0⟩).trans (s _).2⟩, hq⟩
  obtain ⟨i⟩ := Cardinal.eq.mp (mk_ord_toType #T)
  obtain ⟨s, h1, h2⟩ := descend cl' (Q := fun a _ q => ∀ ha : a < (#T).ord, q.1 ∈ D (i (ToType.mk ⟨a, ha⟩)))
    (δ := (#T).ord) (fun a ha => (lt_ord.mp ha).le.trans hT) fun a ha _ q => by
      obtain ⟨q', l, r⟩ := dense (i (ToType.mk ⟨a, ha⟩)) q.1
      exact ⟨⟨q', l.trans q.2⟩, l, fun _ => r⟩
  obtain ⟨q, hq⟩ := cl' (#T).ord (fun a => s a) (by rw [card_ord]; exact hT) fun a b l => h1 a b l b.2
  refine ⟨q.1, q.2, fun t => ?_⟩
  have := h2 (ToType.mk.symm (i.symm t)).1 (ToType.mk.symm (i.symm t)).2 (ToType.mk.symm (i.symm t)).2
  rw [Subtype.coe_eta, OrderIso.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact down _ _ _ (hq _) this

/-- **A closed dense part is enough** for distributivity. -/
theorem distrib_of_dense {P : Type v} [Preorder P] {c : Cardinal.{u}} (E : Set P) (dense : ∀ p, ∃ q ≤ p, q ∈ E) (cl : ClosedDown E c) :
    Distrib P c := by
  intro T D hT down hD p
  obtain ⟨e, l, he⟩ := dense p
  obtain ⟨q, l', k⟩ := cl.distrib T (fun t => {q | q.1 ∈ D t}) hT (fun t p q l => down t p.1 q.1 l) (fun t p => by
    obtain ⟨q, l, r⟩ := hD t p.1
    obtain ⟨q', l', r'⟩ := dense q
    exact ⟨⟨q', r'⟩, l'.trans l, down t _ _ l' r⟩) ⟨e, he⟩
  exact ⟨q.1, le_trans (show q.1 ≤ e from l') l, k⟩

section
variable {Ω : Type u} [LinearOrder Ω] {P : Type v} [Preorder P] {G : P → Filter Ω}

/-- A dense part of a system is a system. -/
theorem FilterSys.restrict (h : FilterSys Ω P G) (E : Set P) (dense : ∀ p, ∃ q ≤ p, q ∈ E) : FilterSys Ω E fun p => G p.1 where
  anti p q l := h.anti p.1 q.1 l
  tail p := h.tail p.1
  common p := h.common p.1
  ultra p S := by
    obtain ⟨q, l, k⟩ := h.ultra p.1 S
    obtain ⟨q', l', r'⟩ := dense q
    exact ⟨⟨q', r'⟩, l'.trans l, k.imp (fun m => h.anti _ _ l' m) fun m => h.anti _ _ l' m⟩
  press p f m := by
    obtain ⟨q, l, y, k⟩ := h.press p.1 f m
    obtain ⟨q', l', r'⟩ := dense q
    exact ⟨⟨q', r'⟩, l'.trans l, y, h.anti _ _ l' k⟩

/-- **A closed system answers in the game of length |Ω|⁺**, and in all shorter ones. -/
theorem FilterSys.answers_long (h : FilterSys Ω P G) (cl : ClosedDown P #Ω) (inf : ℵ₀ ≤ #Ω) : Answers Ω (Order.succ #Ω).ord := by
  intro σ hσ
  obtain ⟨s, h1, h2⟩ := descend cl (Q := fun a k q => Settles G q (σ a fun b => G (k b)))
    (fun a ha => Order.lt_succ_iff.mp (lt_ord.mp ha)) fun a ha k p => h.settle cl.distrib inf (hσ a ha _).1 (hσ a ha _).2 p
  refine ⟨fun a => G (s a), fun a b l hb => h.anti _ _ (h1 a b l hb), fun a ha => ⟨h.tail _, h.common _, fun S hS => ?_, fun f hf m => ?_⟩⟩
  · exact (h2 a ha).1 S (.inl (.inl (.inl hS)))
  · exact ((h2 a ha).2 f hf).resolve_left fun no => h.not_both m no

/-- **Under 2^κ = κ⁺ a closed system gives a normal measure on all subsets.** -/
theorem FilterSys.measure [WellFoundedLT Ω] (h : FilterSys Ω P G) (cl : ClosedDown P #Ω) (inf : ℵ₀ ≤ #Ω)
    (ch : 2 ^ #Ω = Order.succ #Ω) : Nonempty (NormalMeasure Ω) :=
  measure_of_answers inf ch (h.answers_long cl inf)

end

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.FilterSys.measure
#print axioms LogicUnity.CrossRepo.MainCoitPart.distrib_of_dense

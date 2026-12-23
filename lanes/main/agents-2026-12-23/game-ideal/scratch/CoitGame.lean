import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeak
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakLong

/-!
# Answers in the filter game from a closed system of filters
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u v

/-! ### Recursion along a closed order -/

/-- Descending sequences of ordinal length with at most c elements have a lower bound. For length 0: P is not empty. -/
def Closed' (P : Type v) [Preorder P] (c : Cardinal.{u}) : Prop :=
  ∀ (a : Ordinal.{u}) (s : Iio a → P), a.card ≤ c → Antitone s → ∃ p, ∀ b, p ≤ s b

/-- **A descending sequence that meets requirements** which depend on the sequence so far. -/
theorem descend {P : Type v} [Preorder P] {c : Cardinal.{u}} (cl : Closed' P c) (Q : ∀ a : Ordinal.{u}, (Iio a → P) → P → Prop)
    {δ : Ordinal.{u}} (small : ∀ a < δ, a.card ≤ c) (dense : ∀ a < δ, ∀ s p, ∃ q ≤ p, Q a s q) :
    ∃ s : Ordinal.{u} → P, (∀ a b, a ≤ b → b < δ → s b ≤ s a) ∧ ∀ a < δ, Q a (fun b => s b) (s a) := by
  classical
  obtain ⟨p0, -⟩ := cl 0 (fun b => absurd (mem_Iio.mp b.2) not_lt_zero) (by simp) fun b => absurd (mem_Iio.mp b.2) not_lt_zero
  let good (a : Ordinal.{u}) (h : Iio a → P) (q : P) : Prop := (∀ b, q ≤ h b) ∧ Q a h q
  let s : Ordinal.{u} → P := WellFoundedLT.fix (C := fun _ => P) fun a h =>
    if k : ∃ q, good a (fun b => h b.1 b.2) q then k.choose else p0
  have eq (a : Ordinal.{u}) : s a = if k : ∃ q, good a (fun b : Iio a => s b) q then k.choose else p0 :=
    WellFoundedLT.fix_eq _ a
  have key (a : Ordinal.{u}) : a < δ → good a (fun b => s b) (s a) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      obtain ⟨p, hp⟩ := cl a (fun b => s b) (small a ha) fun b d l => by
        rcases l.lt_or_eq with l | l
        · exact (ih d.1 d.2 (d.2.trans ha)).1 ⟨b.1, l⟩
        · rw [l]
      obtain ⟨q, hq, hQ⟩ := dense a ha (fun b => s b) p
      have k : ∃ q, good a (fun b : Iio a => s b) q := ⟨q, fun b => hq.trans (hp b), hQ⟩
      rw [eq a, dif_pos k]; exact k.choose_spec
  refine ⟨s, fun a b l hb => ?_, fun a ha => (key a ha).2⟩
  rcases l.lt_or_eq with l | l
  · exact (key b hb).1 ⟨a, l⟩
  · rw [l]

/-! ### Closed systems of filters -/

/-- **A closed system of filters**: an order P in which descending sequences of length below |Ω|⁺ have lower bounds, and to each p a
filter on Ω, larger for smaller p. Each set can be decided, and each regressive function made constant, by passing to a smaller p. -/
structure FilterSys (Ω : Type u) [LinearOrder Ω] (P : Type v) [Preorder P] (G : P → Filter Ω) : Prop where
  closed : Closed' P #Ω
  anti : ∀ p q, q ≤ p → G q ≤ G p
  tail : ∀ p a, Ioi a ∈ G p
  common : ∀ p, ∀ S : ℕ → Set Ω, (∀ n, S n ∈ G p) → (⋂ n, S n).Nonempty
  ultra : ∀ p S, ∃ q ≤ p, S ∈ G q ∨ Sᶜ ∈ G q
  press : ∀ p, ∀ f : Ω → Ω, {x | f x < x} ∈ G p → ∃ q ≤ p, ∃ y, {x | f x = y} ∈ G q

section
variable {Ω : Type u} [LinearOrder Ω] {P : Type v} [Preorder P] {G : P → Filter Ω}

/-- At most |Ω| requirements at once. -/
theorem FilterSys.many (h : FilterSys Ω P G) {T : Type u} (hT : #T ≤ #Ω) (R : T → P → Prop) (down : ∀ t p q, q ≤ p → R t p → R t q)
    (dense : ∀ t p, ∃ q ≤ p, R t q) (p : P) : ∃ q ≤ p, ∀ t, R t q := by
  -- the order below p
  have cl : Closed' (Iic p) #Ω := fun a s ha hs => by
    rcases eq_or_ne a 0 with rfl | h0
    · exact ⟨⟨p, le_rfl⟩, fun b => absurd (mem_Iio.mp b.2) not_lt_zero⟩
    · obtain ⟨q, hq⟩ := h.closed a (fun b => (s b).1) ha hs
      exact ⟨⟨q, (hq ⟨0, pos_iff_ne_zero.mpr h0⟩).trans (s _).2⟩, hq⟩
  let e (a : Iio (#T).ord) : T := Classical.choice (Cardinal.eq.mp (mk_ord_toType #T)) (ToType.mk a)
  have onto (t : T) : ∃ a, e a = t := ⟨ToType.mk.symm ((Classical.choice (Cardinal.eq.mp (mk_ord_toType #T))).symm t), by simp [e]⟩
  have small (a : Ordinal.{u}) (ha : a < (#T).ord) : a.card ≤ #Ω := (lt_ord.mp ha).le.trans hT
  obtain ⟨s, h1, h2⟩ := descend cl (fun a _ q => ∀ ha : a < (#T).ord, R (e ⟨a, ha⟩) q.1) small fun a ha _ q => by
    obtain ⟨q', l, r⟩ := dense (e ⟨a, ha⟩) q.1
    exact ⟨⟨q', l.trans q.2⟩, l, fun _ => r⟩
  obtain ⟨q, hq⟩ := cl (#T).ord (fun a => s a) (by rw [card_ord]; exact hT) fun a b l => h1 a b l b.2
  refine ⟨q.1, q.2, fun t => ?_⟩
  obtain ⟨a, rfl⟩ := onto t
  exact down _ _ _ (hq a) (h2 a a.2 a.2)

/-- One answer: below each p there is a q whose filter does what is asked for given sets and functions. -/
theorem FilterSys.decides (h : FilterSys Ω P G) (inf : ℵ₀ ≤ #Ω) (X : Set (Set Ω)) (Y : Set (Ω → Ω)) (hX : #X ≤ #Ω) (hY : #Y ≤ #Ω) (p : P) :
    ∃ q ≤ p, Decides (G q) X Y := by
  have hT : #(X ⊕ Y) ≤ #Ω := by
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id]; exact (add_le_add hX hY).trans (add_eq_self inf).le
  obtain ⟨q, hq, k⟩ := h.many hT (Sum.elim (fun S q => S.1 ∈ G q ∨ S.1ᶜ ∈ G q)
      fun f q => {x | f.1 x < x}ᶜ ∈ G q ∨ ∃ y, {x | f.1 x = y} ∈ G q)
    (by
      rintro (S | f) p q l r
      · exact r.imp (fun m => h.anti _ _ l m) fun m => h.anti _ _ l m
      · exact r.imp (fun m => h.anti _ _ l m) fun ⟨y, m⟩ => ⟨y, h.anti _ _ l m⟩)
    (by
      rintro (S | f) p
      · exact h.ultra p S.1
      · obtain ⟨q, l, m | m⟩ := h.ultra p {x | f.1 x < x}
        · obtain ⟨q', l', y, m'⟩ := h.press q f.1 m
          exact ⟨q', l'.trans l, .inr ⟨y, m'⟩⟩
        · exact ⟨q, l, .inl m⟩) p
  refine ⟨q, hq, h.tail q, h.common q, fun S hS => k (.inl ⟨S, hS⟩), fun f hf m => ?_⟩
  refine (k (.inr ⟨f, hf⟩)).resolve_left fun no => ?_
  obtain ⟨x, hx⟩ := h.common q (fun _ => ∅) fun _ => by
    have := Filter.inter_mem m no
    rwa [inter_compl_self] at this
  exact mem_iInter.mp hx 0

/-- **A closed system answers**, for each length whose elements have at most |Ω| elements; so also for the length |Ω|⁺. -/
theorem FilterSys.answers (h : FilterSys Ω P G) (inf : ℵ₀ ≤ #Ω) {δ : Ordinal.{u}} (small : ∀ a < δ, a.card ≤ #Ω) : Answers Ω δ := by
  intro σ hσ
  obtain ⟨s, h1, h2⟩ := descend h.closed (fun a k q => Decides (G q) (σ a fun b => G (k b)).1 (σ a fun b => G (k b)).2) small
    fun a ha k p => h.decides inf _ _ (hσ a ha _).1 (hσ a ha _).2 p
  exact ⟨fun a => G (s a), fun a b l hb => h.anti _ _ (h1 a b l hb), h2⟩

theorem FilterSys.answers_succ (h : FilterSys Ω P G) (inf : ℵ₀ ≤ #Ω) : Answers Ω (Order.succ #Ω).ord :=
  h.answers inf fun _ ha => Order.lt_succ_iff.mp (lt_ord.mp ha)

/-- **Under 2^κ = κ⁺ a closed system gives a normal measure on all subsets.** -/
theorem FilterSys.measure [WellFoundedLT Ω] (h : FilterSys Ω P G) (inf : ℵ₀ ≤ #Ω) (ch : 2 ^ #Ω = Order.succ #Ω) : Nonempty (NormalMeasure Ω) :=
  measure_of_answers inf ch (h.answers_succ inf)

end

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.FilterSys.measure

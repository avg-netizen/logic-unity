import LogicUnity.CrossRepo.RoadCrossRootFoothillNontrivial
import LogicUnity.CrossRepo.AppRank

/-!
# Local measures for left division chains

R. Dougherty's proof of the Laver–Steel theorem (P. Dehornoy, Handbook of Set Theory, chapter on
elementary embeddings and algebra, 1.29 and 1.30) measures an embedding below `γ` by the order
type of a set of ordinals. `Measure` lists what the proof uses of it.

* `Measure.no_chain`: the laws of a measure exclude chains with all critical points below `γ`.
* `escape_iff`: in the inverse limit of the dyadic Laver tables, which has a chain bounded by
  `ω`, the law `Escape` holds if and only if Laver's function is not total.
* `chains_iff`: a model of the laws without trivial elements in which chains pass every critical
  point exists if and only if Laver's function is total, for critical points of any order type.
* `orderMeasure`: a measure on a simple model with any well-order of critical points; there most
  products are trivial.
-/

namespace LogicUnity.FoothillMeasure

open FoothillChain FoothillModel FoothillNontrivial CrossRepo.LaverFBridge

section Abstract

variable {A K : Type*} [LinearOrder K] [OrderTop K]

/-- Above its critical point an element has no closed point: below each `γ` there is a `δ` that
is moved to `γ` or beyond. For embeddings this follows from Kunen's theorem. -/
def Escape (L : Weak A K) : Prop :=
  ∀ a γ, L.crit a < γ → γ < ⊤ → ∃ δ, δ < γ ∧ γ ≤ L.act a δ

/-- The laws of a local measure. For embeddings: `good γ` means that `γ` is inaccessible,
`size a γ` is the order type of the set `S γ a` of the ordinals `a(f)(x)`, `f, x ∈ V_γ`,
`Small γ β` is `β < γ`, and `place a γ β` is the order type of `S γ a` below `a(β)`. -/
structure Measure (L : Weak A K) (M : Type*) [Preorder M] where
  good : K → Prop
  size : A → K → M
  Small : K → M → Prop
  place : A → K → M → M
  small : ∀ b δ γ, good γ → δ < γ → Small γ (size b δ)
  place_lt : ∀ a γ β, good γ → L.crit a < γ → Small γ β → place a γ β < size a γ
  shift : ∀ a b δ γ, good γ → δ < γ → γ ≤ L.act a δ → size (L.op a b) γ ≤ place a γ (size b δ)

variable {L : Weak A K} {M : Type*} [Preorder M]

/-- The measure falls along a product. -/
theorem Measure.size_lt (S : Measure L M) (hE : Escape L) {γ : K} (hγ : S.good γ) (ht : γ < ⊤)
    (a b : A) (ha : L.crit a < γ) : S.size (L.op a b) γ < S.size a γ := by
  obtain ⟨δ, h1, h2⟩ := hE a γ ha ht
  exact (S.shift a b δ γ hγ h1 h2).trans_lt (S.place_lt a γ _ hγ ha (S.small b δ γ hγ h1))

/-- No chain stays below a good point. -/
theorem Measure.no_chain [WellFoundedLT M] (S : Measure L M) (hE : Escape L) {γ : K}
    (hγ : S.good γ) (ht : γ < ⊤) (a b : ℕ → A) (hab : ∀ n, a (n + 1) = L.op (a n) (b n)) :
    ∃ n, γ ≤ L.crit (a n) := by
  by_contra h
  push Not at h
  have hd : ∀ n, S.size (a (n + 1)) γ < S.size (a n) γ := fun n => by
    rw [hab]; exact S.size_lt hE hγ ht _ _ (h n)
  exact (RelEmbedding.natGT (fun n => S.size (a n) γ) hd).not_wellFounded wellFounded_lt

/-- Chains pass every critical point. -/
def ChainsPass (L : Weak A K) : Prop :=
  ∀ a b : ℕ → A, (∀ n, a (n + 1) = L.op (a n) (b n)) → ∀ c, ∃ n, L.crit c ≤ L.crit (a n)

/-- Restriction to a subset closed under the operation. -/
def restrict (L : Laws A K) (P : A → Prop) (hP : ∀ a b, P a → P b → P (L.op a b)) :
    Laws {a // P a} K where
  op a b := ⟨L.op a.1 b.1, hP _ _ a.2 b.2⟩
  act a := L.act a.1
  crit a := L.crit a.1
  agree γ a b := L.agree γ a.1 b.1
  lt_act a := L.lt_act a.1
  act_top a := L.act_top a.1
  crit_op a b := L.crit_op a.1 b.1
  refl γ a := L.refl γ a.1
  symm γ a b := L.symm γ a.1 b.1
  trans γ a b c := L.trans γ a.1 b.1 c.1
  mono γ δ a b := L.mono γ δ a.1 b.1
  op_left γ a a' b := L.op_left γ a.1 a'.1 b.1
  op_right γ a b b' := L.op_right γ a.1 b.1 b'.1
  coherent γ a b := L.coherent γ a.1 b.1
  agree_crit γ a b := L.agree_crit γ a.1 b.1
  ld a b c := Subtype.ext (L.ld a.1 b.1 c.1)

end Abstract

/-! ### Without trivial elements the cost is the same for every order type -/

/-- Laver's function is total, in the form "each term is nontrivial in some table". -/
def Total : Prop := ∀ t : LTerm, ∃ n, evalL n t ≠ 2 ^ n

theorem total_of_chains {A K : Type*} [LinearOrder K] [OrderTop K] [Nonempty A] (L : Laws A K)
    (hnt : ∀ x, L.crit x < ⊤) (h : ChainsPass L.toWeak) : Total :=
  levels_of_unbounded L hnt (Classical.arbitrary A) fun c => h _ (fun _ => _) (fun _ => rfl) c

theorem chains_of_tame {A K : Type*} [LinearOrder K] [OrderTop K] (L : Laws A K) (hT : Tame L) :
    ChainsPass L.toWeak := by
  intro a b hab c
  by_contra h
  push Not at h
  have := L.length_lt a b hab (hT.2 c).toFinset
    (by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact fun hh => absurd hh.1 (not_le.mpr (hT.1 c)))
    0 (2 ^ (hT.2 c).toFinset.card)
    (fun j _ => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨(h _).le, _, rfl⟩)
  exact lt_irrefl _ this

/-- No trivial element and no chain stuck below a critical point: possible exactly if Laver's
function is total, whatever the order type of the critical points. -/
theorem chains_iff :
    (∃ (A K : Type) (_ : LinearOrder K) (_ : OrderTop K) (L : Laws A K), Nonempty A ∧
      (∀ x, L.crit x < ⊤) ∧ ChainsPass L.toWeak) ↔ Total := by
  constructor
  · rintro ⟨A, K, _, _, L, hA, hnt, h⟩
    exact total_of_chains L hnt h
  · intro h
    have hT := tame_termLaws h
    exact ⟨_, _, _, _, termLaws, ⟨⟨seqOf .gen, .gen, rfl⟩⟩, hT.1, chains_of_tame _ hT⟩

/-! ### The model with a bounded chain -/

theorem nat_eq (k : ℕ) : nat (k + 1) = seqOf (CrossRepo.AppRank.rT k) := by
  induction k with
  | zero =>
    exact Subtype.ext (funext fun n =>
      Proofs.III25.positiveResidue_identity Nat.one_pos (Nat.two_pow_pos n))
  | succ k ih =>
    rw [nat_step _ (Nat.succ_pos k), ih]
    have h1 : nat 1 = seqOf .gen := Subtype.ext (funext fun n =>
      Proofs.III25.positiveResidue_identity Nat.one_pos (Nat.two_pow_pos n))
    rw [h1]
    rfl

theorem unit_eq (n : ℕ) : ∃ t, unit n = seqOf t :=
  ⟨CrossRepo.AppRank.rT (2 ^ (n - 1) - 1), by
    rw [← nat_eq, Nat.sub_add_cancel (Nat.two_pow_pos _)]; rfl⟩

theorem crit_unit {n : ℕ} (hn : 0 < n) : crit (unit n) = pt n := by
  have h : ∀ i, pt i < crit (unit n) ↔ i < n := fun i => by rw [lt_crit, unit_triv hn]
  rcases crit_cases (unit n) with ⟨m, hm⟩ | hm
  · rw [hm] at h ⊢
    have h1 := h n
    have h2 := h m
    rw [pt_lt] at h1 h2
    congr 1
    omega
  · exact absurd ((h n).1 (hm ▸ pt_lt_top n)) (lt_irrefl _)

theorem lt_om_of_total (h : Total) (t : LTerm) : crit (seqOf t) < om := by
  rcases crit_cases (seqOf t) with ⟨m, hm⟩ | hm
  · rw [hm]; exact pt_lt_om m
  · obtain ⟨n, hn⟩ := h t
    exact absurd ((crit_eq_top _).1 hm n) hn

theorem tame_of_closed (P : Seq → Prop) (hP : ∀ a b, P a → P b → P (laws.op a b))
    (hlt : ∀ a, P a → crit a < om) : Tame (restrict laws P hP) := by
  refine ⟨fun a => (hlt a.1 a.2).trans om_lt_top, fun c => ?_⟩
  have hc := hlt c.1 c.2
  rcases crit_cases c.1 with ⟨n, hn⟩ | hn
  · refine ((Set.finite_Iic n).image pt).subset ?_
    rintro γ ⟨hγ, x, rfl⟩
    change crit x.1 ≤ crit c.1 at hγ
    change crit x.1 ∈ _
    rcases crit_cases x.1 with ⟨m, hm⟩ | hm
    · rw [hm, hn] at hγ
      rw [hm]
      exact ⟨m, by simpa [pt] using hγ, rfl⟩
    · exact absurd (hlt x.1 x.2) (by rw [hm]; exact not_lt.mpr le_top)
  · exact absurd hc (by rw [hn]; exact not_lt.mpr le_top)

/-- An element that maps `ω` into itself makes Laver's function total. -/
theorem total_of_closed (a : Seq) (ha : crit a < om) (h : ∀ n, act a (pt n) < om) : Total := by
  let P : Seq → Prop := fun x => crit x < om ∧ ∀ n, act x (pt n) < om
  have key : ∀ x, P x → ∀ γ, γ < om → act x γ < om := by
    intro x hx γ hγ
    rcases K_cases γ with ⟨n, rfl⟩ | rfl | rfl
    · exact hx.2 n
    · exact absurd hγ (lt_irrefl _)
    · exact absurd hγ (not_lt.mpr le_top)
  have hP : ∀ x y, P x → P y → P (laws.op x y) := by
    intro x y hx hy
    refine ⟨?_, fun n => ?_⟩
    · change crit (op x y) < om
      rw [crit_op]; exact key x hx _ hy.1
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [act_pt, if_pos rfl]; exact pt_lt_om 0
      · have e : act (op x y) (act x (pt n)) = act x (act y (pt n)) := by
          rw [← crit_unit hn, ← crit_op, ← crit_op, ← crit_op, ← crit_op]
          exact congrArg crit (laws.ld x y (unit n)).symm
        have hle : pt n ≤ act x (pt n) := by
          have := le_act laws x (unit n)
          change crit (unit n) ≤ act x (crit (unit n)) at this
          rwa [crit_unit hn] at this
        calc act (op x y) (pt n) ≤ act (op x y) (act x (pt n)) := act_mono _ hle
          _ = act x (act y (pt n)) := e
          _ < om := key x hx _ (hy.2 n)
  haveI : Nonempty {x // P x} := ⟨⟨a, ha, h⟩⟩
  exact levels_of_tame (restrict laws P hP) (tame_of_closed P hP fun x hx => hx.1)

/-- The model with a chain bounded by `ω` satisfies `Escape` exactly if Laver's function is not
total. -/
theorem escape_iff : Escape laws.toWeak ↔ ¬ Total := by
  constructor
  · intro hE hT
    have h1 : nat 1 = seqOf .gen := nat_eq 0
    obtain ⟨δ, hδ, hle⟩ := hE (nat 1) om (by
      change crit (nat 1) < om
      rw [h1]; exact lt_om_of_total hT _) om_lt_top
    change om ≤ act (nat 1) δ at hle
    rcases K_cases δ with ⟨n, rfl⟩ | rfl | rfl
    · rw [act_pt] at hle
      split_ifs at hle with h0
      · exact absurd hle (not_le.mpr (pt_lt_om 0))
      · obtain ⟨t, ht⟩ := unit_eq n
        rw [ht, h1] at hle
        exact absurd (lt_om_of_total hT (.dot .gen t)) (not_lt.mpr hle)
    · exact absurd hδ (lt_irrefl _)
    · exact absurd hδ (not_lt.mpr le_top)
  · intro hT a γ ha hγ
    rcases K_cases γ with ⟨n, rfl⟩ | rfl | rfl
    · rcases crit_cases a with ⟨m, hm⟩ | hm
      · change crit a < pt n at ha
        rw [hm, pt_lt] at ha
        refine ⟨pt (n - 1), pt_lt.2 (by omega), ?_⟩
        have h := lt_act a (pt (n - 1)) (by
          rw [hm]; exact not_lt.mp fun hh => by rw [pt_lt] at hh; omega) (pt_lt_top _)
        change pt n ≤ act a (pt (n - 1))
        rcases K_cases (act a (pt (n - 1))) with ⟨k, hk⟩ | hk | hk
        · rw [hk, pt_lt] at h
          rw [hk]; exact not_lt.mp fun hh => by rw [pt_lt] at hh; omega
        · rw [hk]; exact (pt_lt_om n).le
        · rw [hk]; exact le_top
      · exact absurd ha (by change ¬ crit a < _; rw [hm]; exact not_lt.mpr le_top)
    · by_contra hc
      push Not at hc
      exact hT (total_of_closed a ha fun n => hc _ (pt_lt_om n))
    · exact absurd hγ (lt_irrefl _)

/-- If the laws with `Escape`, a well-order and a monotone action excluded chains bounded below
`⊤`, then Laver's function would be total. -/
theorem total_of_escape_principle
    (H : ∀ (A K : Type) [LinearOrder K] [OrderTop K] [WellFoundedLT K] (L : Laws A K),
      (∀ a, Monotone (L.act a)) → Escape L.toWeak →
      ∀ a b : ℕ → A, (∀ n, a (n + 1) = L.op (a n) (b n)) → ∀ γ, γ < ⊤ → ∃ n, γ ≤ L.crit (a n)) :
    Total := by
  by_contra hT
  obtain ⟨-, hm, a, b, hab, hlt⟩ := exists_bounded_chain
  obtain ⟨n, hn⟩ := H Seq K laws hm (escape_iff.2 hT) a b hab om om_lt_top
  exact absurd (hlt n) (not_lt.mpr hn)

/-! ### A measure on any well-order -/

section Order

variable (K : Type*) [LinearOrder K] [OrderTop K]

open Classical in
/-- The operation `a · b = b` for `b < a`, and `⊤` otherwise. -/
noncomputable def orderLaws : Laws K K where
  op a b := if b < a then b else ⊤
  act a b := if b < a then b else ⊤
  crit := id
  agree γ a b := a = b ∨ (γ ≤ a ∧ γ ≤ b)
  lt_act a γ h ht := by simp only [id] at h; rw [if_neg (not_lt.mpr h)]; exact ht
  act_top a := by simp
  crit_op _ _ := rfl
  refl _ _ := Or.inl rfl
  symm _ _ _ h := by rcases h with h | h; exacts [Or.inl h.symm, Or.inr h.symm]
  trans γ a b c h h' := by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2⟩
  mono γ δ a b h h' := by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h.trans h'.1, h.trans h'.2⟩
  op_left γ a a' b h := by
    rcases h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · by_cases hb : b < γ
      · left; rw [if_pos (hb.trans_le h1), if_pos (hb.trans_le h2)]
      · right; rw [not_lt] at hb
        constructor <;> split_ifs
        exacts [hb, le_top, hb, le_top]
  op_right γ a b b' h := by
    rcases h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · by_cases ha : γ < a
      · right; rw [if_pos ha]
        constructor <;> split_ifs
        exacts [h1, le_top, h2, le_top]
      · rw [not_lt] at ha
        left; rw [if_neg (not_lt.mpr (ha.trans h1)), if_neg (not_lt.mpr (ha.trans h2))]
  coherent γ a b h := by
    by_cases hb : b < a
    · left; rw [if_pos hb]
    · right; rw [if_neg hb]; exact ⟨le_top, h.trans (not_lt.mp hb)⟩
  agree_crit γ a b h hl := by
    rcases h with rfl | h
    · rfl
    · exact absurd hl (not_lt.mpr h.1)
  ld a b c := by
    by_cases h1 : c < b <;> by_cases h2 : c < a <;> by_cases h3 : b < a <;>
      simp only [h1, h2, h3, if_true, if_false, not_top_lt]
    · exact (if_pos (h1.trans_le le_top)).symm
    · exact absurd (h2.trans_le (not_lt.mp h3)) h1

theorem escape_order : Escape (orderLaws K).toWeak := by
  intro a γ ha _
  refine ⟨a, ha, ?_⟩
  change γ ≤ (if a < a then a else ⊤)
  simp

open Classical in
/-- The measure: the critical point itself. -/
noncomputable def orderMeasure : Measure (orderLaws K).toWeak (WithBot K) where
  good _ := True
  size a γ := if a < γ then (a : WithBot K) else ⊥
  Small γ β := β < (γ : WithBot K)
  place a _ β := if β < (a : WithBot K) then β else ⊥
  small b δ γ _ h := by
    split_ifs with hb
    · exact WithBot.coe_lt_coe.2 (hb.trans h)
    · exact WithBot.bot_lt_coe _
  place_lt a γ β _ ha _ := by
    change a < γ at ha
    rw [if_pos ha]
    split_ifs with h
    · exact h
    · exact WithBot.bot_lt_coe _
  shift a b δ γ _ h1 h2 := by
    change (if (if b < a then b else ⊤) < γ then ((if b < a then b else ⊤ : K) : WithBot K) else ⊥)
      ≤ _
    change γ ≤ (if δ < a then δ else ⊤) at h2
    have had : a ≤ δ := by
      by_contra hh
      rw [not_le] at hh
      rw [if_pos hh] at h2
      exact absurd h1 (not_lt.mpr h2)
    by_cases hb : b < a
    · simp only [if_pos hb, if_pos (hb.trans_le had), WithBot.coe_lt_coe]
      split_ifs <;> simp
    · simp only [if_neg hb]
      rw [if_neg (not_lt.mpr le_top)]
      exact bot_le

end Order

end LogicUnity.FoothillMeasure

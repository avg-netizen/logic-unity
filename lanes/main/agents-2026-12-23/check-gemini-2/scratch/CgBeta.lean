import LogicUnity.CrossRepo.PointerCoverBetaCalculus

/-! check-gemini-2, module 2: the calculus of A-R2313 written out, and its main statements derived from the module. -/

namespace CheckGemini2
open Classical Ordinal
open LogicUnity.CrossRepo.CarlsonRankedBetaCalculus
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
open LogicUnity.CrossRepo.BOPath.Above.Product
set_option autoImplicit false

/-- Derivations with ranks in W. Propositional formulas, five rules, premises have smaller rank. -/
inductive Pr {W : Type*} (r : W → W → Prop) (cuts : Set IFormula) : Finset IFormula → W → Prop
  | ax {Γ w} (n : ℕ) : IFormula.atom n ∈ Γ → IFormula.negAtom n ∈ Γ → Pr r cuts Γ w
  | disj {Γ w v} (f : ℕ → IFormula) (i : ℕ) : IFormula.disj f ∈ Γ → r v w → Pr r cuts (insert (f i) Γ) v → Pr r cuts Γ w
  | conj {Γ w} (f : ℕ → IFormula) (v : ℕ → W) : IFormula.conj f ∈ Γ → (∀ i, r (v i) w) →
      (∀ i, Pr r cuts (insert (f i) Γ) (v i)) → Pr r cuts Γ w
  | wait {Γ w v} : r v w → Pr r cuts Γ v → Pr r cuts Γ w
  | cut {Γ w v v'} (A : IFormula) : A ∈ cuts → r v w → r v' w → Pr r cuts (insert A.neg Γ) v →
      Pr r cuts (insert A Γ) v' → Pr r cuts Γ w

variable {W : Type*} {r : W → W → Prop} {cuts : Set IFormula}

theorem pr_iff (Γ : Finset IFormula) (w : W) :
    Derivable (RankedProd (CInf cuts) r) (Γ, w) ↔ Pr r cuts Γ w := by
  constructor
  · intro h
    have key : ∀ p, Derivable (RankedProd (CInf cuts) r) p → Pr r cuts p.1 p.2 := by
      intro p hp
      induction hp with
      | @step P' s hR _ ih =>
        obtain ⟨Δ, u⟩ := s
        obtain ⟨P, hP, hf, hl⟩ := hR
        have q : ∀ Θ ∈ P, ∃ v, r v u ∧ Pr r cuts Θ v := by
          intro Θ hΘ
          rw [← hf] at hΘ
          obtain ⟨⟨Θ', v⟩, m, rfl⟩ := hΘ
          exact ⟨v, hl _ m, ih _ m⟩
        change CInfRule cuts P Δ at hP
        cases hP with
        | ax n a b => exact .ax n a b
        | disj f i a => obtain ⟨v, l, d⟩ := q _ rfl; exact .disj f i a l d
        | conj f a =>
          choose v l d using fun i => q (insert (f i) Δ) ⟨i, trivial, rfl⟩
          exact .conj f v a l d
        | wait => obtain ⟨v, l, d⟩ := q _ rfl; exact .wait l d
        | cut A a =>
          obtain ⟨v, l, d⟩ := q (insert A.neg Δ) (Or.inl rfl)
          obtain ⟨v', l', d'⟩ := q (insert A Δ) (Or.inr rfl)
          exact .cut A a l l' d d'
    exact key _ h
  · intro h
    induction h with
    | ax n a b => exact .step (P := ∅) ⟨∅, CInfRule.ax n a b, by simp, by simp⟩ (by simp)
    | @disj Γ w v f i a l _ ih =>
      refine .step (P := {(insert (f i) Γ, v)}) ⟨_, CInfRule.disj f i a, by simp, by simpa using l⟩ ?_
      rintro _ rfl; exact ih
    | @conj Γ w f v a l _ ih =>
      refine .step (P := Set.range fun i => (insert (f i) Γ, v i)) ⟨_, CInfRule.conj f a, ?_, ?_⟩ ?_
      · ext Θ
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, trivial, rfl⟩
        · rintro ⟨i, _, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
      · rintro _ ⟨i, rfl⟩; exact l i
      · rintro _ ⟨i, rfl⟩; exact ih i
    | @wait Γ w v l _ ih =>
      refine .step (P := {(Γ, v)}) ⟨_, CInfRule.wait, by simp, by simpa using l⟩ ?_
      rintro _ rfl; exact ih
    | @cut Γ w v v' A a l l' _ _ ih ih' =>
      refine .step (P := {(insert A.neg Γ, v), (insert A Γ, v')}) ⟨_, CInfRule.cut A a, by simp [Set.image_insert_eq], ?_⟩ ?_
      · rintro _ (rfl | rfl); exacts [l, l']
      · rintro _ (rfl | rfl); exacts [ih, ih']

/-- Truth under a valuation. -/
def Tr (v : ℕ → Prop) : IFormula → Prop
  | .atom n => v n
  | .negAtom n => ¬ v n
  | .conj f => ∀ i, Tr v (f i)
  | .disj f => ∃ i, Tr v (f i)

theorem tr_neg (v : ℕ → Prop) : ∀ A : IFormula, Tr v A.neg ↔ ¬ Tr v A
  | .atom _ => Iff.rfl
  | .negAtom _ => not_not.symm
  | .conj f => by simp only [IFormula.neg, Tr, not_forall, tr_neg v (f _)]
  | .disj f => by simp only [IFormula.neg, Tr, not_exists, tr_neg v (f _)]

/-- Soundness for truth: no hypothesis on W or r. -/
theorem sound (v : ℕ → Prop) {Γ : Finset IFormula} {w : W} (h : Pr r cuts Γ w) : ∃ A ∈ Γ, Tr v A := by
  induction h with
  | ax n a b =>
    by_cases q : v n
    exacts [⟨_, a, q⟩, ⟨_, b, q⟩]
  | disj f i a _ _ ih =>
    obtain ⟨A, m, t⟩ := ih
    rcases Finset.mem_insert.mp m with rfl | m
    exacts [⟨_, a, i, t⟩, ⟨A, m, t⟩]
  | conj f _ a _ _ ih =>
    by_contra n
    refine n ⟨_, a, fun i => ?_⟩
    obtain ⟨A, m, t⟩ := ih i
    rcases Finset.mem_insert.mp m with rfl | m
    exacts [t, absurd ⟨A, m, t⟩ n]
  | wait _ _ ih => exact ih
  | cut A _ _ _ _ _ ih ih' =>
    obtain ⟨B, m, t⟩ := ih
    obtain ⟨C, m', t'⟩ := ih'
    rcases Finset.mem_insert.mp m with rfl | m
    · rcases Finset.mem_insert.mp m' with rfl | m'
      exacts [absurd t' ((tr_neg v _).mp t), ⟨C, m', t'⟩]
    · exact ⟨B, m, t⟩

/-- A derivation (without infinite branches) never ends in the empty sequent, for any W and any r at all.
So with `Derivable` in place of pseudoderivations the "reversal" would be false. -/
theorem empty_never (w : W) : ¬ Pr r cuts ∅ w := fun h => by
  obtain ⟨A, m, _⟩ := sound (fun _ => True) h
  exact absurd m (Finset.notMem_empty A)

/-- The reversal uses the waiting rule only: with this single rule, over any set S with an element,
the ranks from r are well-founded iff nothing is pseudoderivable. Neither tapes nor formulas occur. -/
theorem wait_only {S : Type*} [Nonempty S] (r : W → W → Prop) :
    WellFounded r ↔ PseudoderivableSet (RankedProd (WaitRules S) r) = ∅ := by
  constructor
  · intro h
    rw [pseudoderivableSet_rankedProd_eq_derivableSet _ h]
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro d
    change Derivable _ p at d
    induction d with
    | @step P s hR _ ih =>
      obtain ⟨Q, ⟨x, e⟩, f, _⟩ := hR
      have hx : x ∈ Prod.fst '' P := by rw [f, (Prod.mk.inj e).1]; rfl
      obtain ⟨q, m, _⟩ := hx
      exact ih q m
  · intro h
    refine ⟨fun w => by_contra fun bad => ?_⟩
    obtain ⟨x⟩ := ‹Nonempty S›
    have : (x, w) ∈ PseudoderivableSet (RankedProd (WaitRules S) r) := by
      refine ⟨{q | ¬ Acc r q.2}, ?_, bad⟩
      rintro ⟨y, u⟩ hu
      have k : ∃ z, r z u ∧ ¬ Acc r z := by
        by_contra! a
        exact hu (Acc.intro u a)
      obtain ⟨z, l, m⟩ := k
      exact ⟨{(y, z)}, ⟨{y}, ⟨y, rfl⟩, by simp, by simpa using l⟩, by simpa using m⟩
    rw [h] at this
    exact this

/-! ### The statements on tapes -/

/-- `beta_ranks` for the base ε: a tape as rank is worth its position in the order of the tapes. -/
theorem tapes_as_ranks (Γ : Finset IFormula) (u : QiCode) :
    Pr before cuts Γ u ↔ Pr (· < ·) cuts Γ (idx u) := by
  rw [← pr_iff, ← pr_iff]
  have h := moving_derivable_iff epsilon_jump (CInf cuts) Γ u
  rwa [idxOf_epsilon] at h

/-- `beta_cut_free` for the base ε. The bound depends on the depths of u and v only. -/
theorem no_cuts (Γ : Finset IFormula) (u v : QiCode) (h : Pr before {A | A.rank < idx v} Γ u) :
    Pr before ∅ Γ (fence (max (unpack u).depth (unpack v).depth)) := by
  rw [← pr_iff] at h ⊢
  exact qi_cut_free u v (derivableSet_subset_pseudoderivableSet _ h)

/-! ### The tapes do not replace all ordinals -/

noncomputable def T0 : IFormula := .disj fun n => if n = 0 then .atom 0 else .negAtom 0

theorem enum_exists (α : Ordinal.{0}) : ∃ e : ℕ → Option (Set.Iio α), Countable (Set.Iio α) → Function.Surjective e := by
  by_cases h : Countable (Set.Iio α)
  · obtain ⟨e, he⟩ := exists_surjective_nat (Option (Set.Iio α))
    exact ⟨e, fun _ => he⟩
  · exact ⟨fun _ => none, fun k => absurd k h⟩

noncomputable def en (α : Ordinal.{0}) := (enum_exists α).choose
theorem en_sur {α : Ordinal.{0}} (h : Countable (Set.Iio α)) : Function.Surjective (en α) := (enum_exists α).choose_spec h

/-- A true formula that is the conjunction of all earlier ones. -/
noncomputable def Tall (α : Ordinal.{0}) : IFormula :=
  Ordinal.lt_wf.fix (C := fun _ => IFormula)
    (fun α prev => .conj fun n => match en α n with | none => T0 | some b => prev b.1 b.2) α

theorem tall_eq (α : Ordinal.{0}) : Tall α = .conj fun n => match en α n with | none => T0 | some b => Tall b.1 := by
  unfold Tall
  rw [WellFounded.fix_eq]

theorem tall_low {Γ : Finset IFormula} {w : Ordinal.{0}} (h : Pr (· < ·) ∅ Γ w) :
    ∀ γ, (∀ A ∈ Γ, ∃ β, γ ≤ β ∧ Countable (Set.Iio β) ∧ A = Tall β) → γ ≤ w := by
  induction h with
  | ax n a _ =>
    intro γ k
    obtain ⟨β, _, _, e⟩ := k _ a
    rw [tall_eq] at e
    exact absurd e (by simp)
  | disj f i a _ _ _ =>
    intro γ k
    obtain ⟨β, _, _, e⟩ := k _ a
    rw [tall_eq] at e
    exact absurd e (by simp)
  | @conj Γ w f v a l _ ih =>
    intro γ k
    obtain ⟨β, hβ, c, e⟩ := k _ a
    refine le_of_forall_lt fun δ hδ => ?_
    have hb : δ < β := hδ.trans_le hβ
    obtain ⟨n, hn⟩ := en_sur c (some ⟨δ, hb⟩)
    rw [tall_eq] at e
    have fn : f n = Tall δ := by
      rw [IFormula.conj.inj e]
      simp only [hn]
    refine (ih n δ fun A m => ?_).trans_lt (l n)
    rcases Finset.mem_insert.mp m with rfl | m
    · refine ⟨δ, le_rfl, ?_, fn⟩
      exact Set.Countable.mono (fun x (hx : x < δ) => (lt_trans hx hb : x < β)) (show (Set.Iio β).Countable from c)
    · obtain ⟨β', h1, h2, h3⟩ := k A m
      exact ⟨β', hδ.le.trans h1, h2, h3⟩
  | wait l _ ih => exact fun γ k => (ih γ k).trans l.le
  | cut A a => exact absurd a (Set.notMem_empty A)

theorem t0_up (Γ : Finset IFormula) (h : T0 ∈ Γ) : Pr (· < ·) ∅ Γ (2 : Ordinal.{0}) := by
  refine .disj _ 0 h (v := 1) (by exact_mod_cast one_lt_two) (.disj _ 1 (Finset.mem_insert_of_mem h) (v := 0) zero_lt_one ?_)
  exact .ax 0 (by simp) (by simp)

theorem tall_up (β : Ordinal.{0}) : ∀ Γ : Finset IFormula, Tall β ∈ Γ → ∃ w : Ordinal.{0}, Pr (· < ·) ∅ Γ w := by
  induction β using Ordinal.lt_wf.induction with
  | h β ih =>
    intro Γ h
    rw [tall_eq] at h
    have k : ∀ n, ∃ w : Ordinal.{0}, Pr (· < ·) ∅ (insert (match en β n with | none => T0 | some b => Tall b.1) Γ) w := by
      intro n
      cases en β n with
      | none => exact ⟨2, t0_up _ (Finset.mem_insert_self _ _)⟩
      | some b => exact ih b.1 b.2 _ (Finset.mem_insert_self _ _)
    choose w hw using k
    exact ⟨_, .conj _ w h (fun i => (Ordinal.le_iSup w i).trans_lt (Order.lt_succ _)) hw⟩

/-- There is a sequent with a cut-free derivation of some ordinal rank and with no derivation whose rank is a tape,
also none with cuts below the position of a tape. -/
theorem tapes_not_enough : ∃ Γ : Finset IFormula, (∃ w : Ordinal.{0}, Pr (· < ·) ∅ Γ w) ∧
    ∀ u v : QiCode, ¬ Pr before {A | A.rank < idx v} Γ u := by
  refine ⟨{Tall size}, tall_up size _ (Finset.mem_singleton_self _), fun u v h => ?_⟩
  have h' := (tapes_as_ranks _ _).mp (no_cuts _ u v h)
  refine absurd (tall_low h' size ?_) (not_le.mpr (idx_lt _))
  intro A m
  refine ⟨size, le_rfl, ?_, Finset.mem_singleton.mp m⟩
  have : Function.Surjective (fun A : QiCode => (⟨idx A, idx_lt A⟩ : Set.Iio size)) := fun x => by
    obtain ⟨A, hA⟩ := exists_at x.2
    exact ⟨A, Subtype.ext hA⟩
  exact this.countable

#print axioms pr_iff
#print axioms empty_never
#print axioms wait_only
#print axioms tapes_as_ranks
#print axioms no_cuts
#print axioms tapes_not_enough
end CheckGemini2

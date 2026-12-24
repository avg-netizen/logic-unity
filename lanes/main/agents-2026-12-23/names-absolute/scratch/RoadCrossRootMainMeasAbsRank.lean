import LogicUnity.CrossRepo.RoadCrossRootMainMeasTwoAbs

/-!
# Functions for ranks above the successor cardinal of `#Ω`

`Canon α f`: over every normal measure `U`, the measure of a name `w` has rank at least `α` iff `w x` has rank at least `f x` for almost all `x`. `plus Ω` is the successor cardinal of `#Ω`.

* `Canon.add`: functions for `α` and `β` give one for `α + β`, by adding the values.
* `exists_canon_sq`: every ordinal below `plus Ω · plus Ω` has a function. `absolute_of_few_sq`: so `absolute_of_few` holds for these ranks.
* `exists_rank_no_function`: if any two normal measures lie below a common one and every ordinal below the successor cardinal of `2 ^ #Ω` is at most the rank of a normal measure, then for some rank `α`, at least
  `plus Ω · plus Ω`, no measure of rank `α` has a function that gives its rank over all measures above it. So none has a name for all measures above it, however few measures of rank `α` there are.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellRankTransfinite (o o_lt_of_mitchellLT exists_pred_of_lt_rank)
open Cardinal

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `f` is a function for `α` over `U`. -/
def CanonAt (U : NormalMeasure Ω) (α : Ordinal.{u}) (f : Ω → Ordinal.{u}) : Prop :=
  ∀ w : Name U, α ≤ o (value U w).1 ↔ {x | ∃ h : x ∈ w.1.dom, f x ≤ o (w.1.localM x h)} ∈ U.U

theorem CanonAt.lt_iff {U : NormalMeasure Ω} {α : Ordinal.{u}} {f : Ω → Ordinal.{u}} (c : CanonAt U α f) (w : Name U) :
    α < o (value U w).1 ↔ {x | ∃ h : x ∈ w.1.dom, f x < o (w.1.localM x h)} ∈ U.U := by
  constructor
  · intro h
    obtain ⟨V, hV, le⟩ := exists_pred_of_lt_rank h
    obtain ⟨z, hz⟩ := value_surjective U ⟨V, mitchellLT_trans hV (value U w).2⟩
    have hz' : (value U z).1 = V := congrArg Subtype.val hz
    have b : below z.1 w.1 ∈ U.U := value_lt_iff.mp (by rw [hz']; exact hV)
    refine Filter.mem_of_superset (Filter.inter_mem b ((c z).mp (by rw [hz']; exact le))) ?_
    rintro x ⟨⟨_, k, l⟩, ⟨_, m⟩⟩
    exact ⟨k, m.trans_lt (o_lt_of_mitchellLT l)⟩
  · intro h
    obtain ⟨n, lt, hn⟩ := exists_below h
    exact ((c n).mpr hn).trans_lt (o_lt_of_mitchellLT lt)

/-- Below a name `v` there is a name for each function below the ranks of `v`. -/
theorem exists_name_lt {U : NormalMeasure Ω} (v : Name U) (d : Ω → Ordinal.{u}) (h : {x | ∃ k : x ∈ v.1.dom, d x < o (v.1.localM x k)} ∈ U.U) :
    ∃ n : Name U, o (value U n).1 < o (value U v).1 ∧ ∀ x (k : x ∈ n.1.dom), o (n.1.localM x k) = d x := by
  obtain ⟨n, hn⟩ := exists_name U (fun x N => o N = d x) (Filter.mem_of_superset h fun x ⟨k, l⟩ => by
    obtain ⟨N, -, e⟩ := exists_rank_eq (v.1.localM x k) _ l
    exact ⟨N, e⟩)
  refine ⟨n, rank_lt_iff.mpr (Filter.mem_of_superset (Filter.inter_mem n.2 h) ?_), hn⟩
  rintro x ⟨a, k, l⟩
  exact ⟨a, k, by rw [hn x a]; exact l⟩

/-- **Sums, over one measure.** -/
theorem CanonAt.add {U : NormalMeasure Ω} {α : Ordinal.{u}} {f : Ω → Ordinal.{u}} (c : CanonAt U α f) (β : Ordinal.{u}) :
    ∀ v : Name U, o (value U v).1 = β → CanonAt U (α + β) fun x => f x + rankFn v.1 x := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro v hv w
    constructor
    · intro h
      by_contra no
      have base := (c w).mp (le_self_add.trans h)
      have bad : {x | ∃ k : x ∈ w.1.dom, f x ≤ o (w.1.localM x k) ∧ o (w.1.localM x k) < f x + rankFn v.1 x} ∈ U.U := by
        refine Filter.mem_of_superset (Filter.inter_mem base (Ultrafilter.compl_mem_iff_notMem.mpr no)) ?_
        rintro x ⟨⟨k, a⟩, q⟩
        exact ⟨k, a, not_le.mp fun l => q ⟨k, l⟩⟩
      obtain ⟨n, ln, en⟩ := exists_name_lt v (fun x => rankFn w.1 x - f x) (by
        refine Filter.mem_of_superset (Filter.inter_mem bad v.2) ?_
        rintro x ⟨⟨k, a, b⟩, m⟩
        refine ⟨m, ?_⟩
        rw [rankFn_of_mem m, ← Ordinal.add_sub_cancel_of_le a] at b
        rw [rankFn_of_mem k]
        exact (add_lt_add_iff_left _).mp b)
      have l : α + o (value U n).1 < o (value U w).1 := ((add_lt_add_iff_left α).mpr (hv ▸ ln)).trans_le h
      have big := ((ih _ (hv ▸ ln) n rfl).lt_iff w).mp l
      obtain ⟨x, ⟨k, a⟩, ⟨_, b, _⟩, m⟩ := U.U.nonempty_of_mem (Filter.inter_mem big (Filter.inter_mem bad n.2))
      have m : x ∈ n.1.dom := m
      rw [rankFn_of_mem m, en x m, rankFn_of_mem k, Ordinal.add_sub_cancel_of_le b] at a
      exact lt_irrefl _ a
    · intro h
      have base : α ≤ o (value U w).1 := (c w).mpr (Filter.mem_of_superset h fun x ⟨k, l⟩ => ⟨k, le_self_add.trans l⟩)
      refine le_of_forall_lt fun γ hγ => ?_
      rcases lt_or_ge γ α with l | l
      · exact l.trans_le base
      obtain ⟨δ, rfl⟩ := exists_add_of_le l
      have lδ : δ < β := (add_lt_add_iff_left α).mp hγ
      obtain ⟨V, hV, eV⟩ := exists_rank_eq (value U v).1 δ (hv ▸ lδ)
      obtain ⟨n, hn⟩ := value_surjective U ⟨V, mitchellLT_trans hV (value U v).2⟩
      have en : o (value U n).1 = δ := by rw [hn]; exact eV
      refine ((ih δ lδ n en).lt_iff w).mpr ?_
      have lt := rank_lt_iff.mp (show o (value U n).1 < o (value U v).1 by rw [en, hv]; exact lδ)
      refine Filter.mem_of_superset (Filter.inter_mem h lt) ?_
      rintro x ⟨⟨k, a⟩, m, m', b⟩
      refine ⟨k, lt_of_lt_of_le ?_ a⟩
      change _ < f x + rankFn v.1 x
      rw [rankFn_of_mem m, rankFn_of_mem m']
      exact (add_lt_add_iff_left _).mpr b

/-- **Functions add.** -/
theorem Canon.add {α β : Ordinal.{u}} {f g : Ω → Ordinal.{u}} (c : Canon α f) (d : Canon β g) : Canon (α + β) fun x => f x + g x := by
  intro U w
  have key : β ≤ o (value U w).1 → (α + β ≤ o (value U w).1 ↔ {x | ∃ h : x ∈ w.1.dom, f x + g x ≤ o (w.1.localM x h)} ∈ U.U) := by
    intro h
    obtain ⟨V, hV, eV⟩ := exists_rank_eq U β (h.trans_lt (o_lt_of_mitchellLT (value U w).2))
    obtain ⟨v, hv⟩ := value_surjective U ⟨V, hV⟩
    have ev : o (value U v).1 = β := by rw [hv]; exact eV
    have same := (d.eq_iff U v).mp ev
    refine (CanonAt.add (c U) β v ev w).trans ⟨fun m => ?_, fun m => ?_⟩
    all_goals
      refine Filter.mem_of_superset (Filter.inter_mem m same) ?_
      rintro x ⟨⟨k, l⟩, k', e⟩
      refine ⟨k, ?_⟩
      first
        | (change f x + rankFn v.1 x ≤ _ at l; rw [rankFn_of_mem k', e] at l; exact l)
        | (change f x + rankFn v.1 x ≤ _; rw [rankFn_of_mem k', e]; exact l)
  constructor
  · intro h; exact (key (le_add_self.trans h)).mp h
  · intro h
    exact (key ((d U w).mpr (Filter.mem_of_superset h fun x ⟨k, l⟩ => ⟨k, le_add_self.trans l⟩))).mpr h

variable (Ω) in
/-- The successor cardinal of `#Ω`. -/
noncomputable def plus : Ordinal.{u} := (Order.succ #Ω).ord

/-- Multiples of `plus Ω`. -/
theorem canon_mul (β : Ordinal.{u}) (h : β < plus Ω) : ∃ f : Ω → Ordinal.{u}, Canon (plus Ω * β) f := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [mul_zero]; exact exists_canon_le bot_le
  | add_one β ih =>
    rw [← Order.succ_eq_add_one] at h
    obtain ⟨f, hf⟩ := ih ((Order.lt_succ β).trans h)
    obtain ⟨g, hg⟩ := exists_canon_le (Ω := Ω) (α := plus Ω) le_rfl
    rw [mul_add, mul_one]
    exact ⟨_, hf.add hg⟩
  | limit β hβ ih =>
    obtain ⟨g, g1, g2⟩ := exists_onto (Λ := Ω) hβ.bot_lt.ne' (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp h))
    choose f hf using fun b => ih (g b) (g1 b) ((g1 b).trans h)
    have e : (⨆ b : {_b : Ω // True}, Order.succ (plus Ω * g b.1)) = plus Ω * β := by
      have Kp : 0 < plus Ω := bot_le.trans_lt h
      refine le_antisymm (Ordinal.iSup_le fun b => Order.succ_le_of_lt ((mul_lt_mul_iff_right₀ Kp).mpr (g1 b.1))) (le_of_forall_lt fun γ hγ => ?_)
      obtain ⟨δ, l, m⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit hβ).mp hγ
      obtain ⟨b, rfl⟩ := g2 δ l
      exact Ordinal.lt_iSup_iff.mpr ⟨⟨b, trivial⟩, m.trans (Order.lt_succ _)⟩
    exact ⟨_, e ▸ Canon.sup (p := fun _ : Ω => True) fun b _ => hf b⟩

/-- **Every ordinal below `plus Ω · plus Ω` has a function over all normal measures.** -/
theorem exists_canon_sq {α : Ordinal.{u}} (h : α < plus Ω * plus Ω) : ∃ f : Ω → Ordinal.{u}, Canon α f := by
  have K0 : plus Ω ≠ 0 := by rintro e; rw [e, zero_mul] at h; exact absurd h (not_lt.mpr bot_le)
  obtain ⟨f, hf⟩ := canon_mul (Ω := Ω) (α / plus Ω) ((Ordinal.lt_mul_iff_div_lt K0).mp h)
  obtain ⟨g, hg⟩ := exists_canon_le (Ω := Ω) (α := α % plus Ω) (Ordinal.mod_lt α K0).le
  have := hf.add hg
  rw [Ordinal.div_add_mod] at this
  exact ⟨_, this⟩

/-- **Few measures of a rank below `plus Ω · plus Ω`**: names for all measures above. -/
theorem absolute_of_few_sq {W : NormalMeasure Ω} (low : o W < plus Ω * plus Ω) (few : #{V : NormalMeasure Ω | o V = o W} ≤ #Ω) : ∃ w, Absolute W w := by
  obtain ⟨f, hf⟩ := exists_canon_sq low
  obtain ⟨A, hA, apart⟩ := exists_set_apart W {V | o V = o W ∧ V ≠ W} ((mk_le_mk_of_subset fun _ h => h.1).trans few) fun h => h.2 rfl
  refine absolute_of_set (fun U n e => (hf.eq_iff U n).mp (congrArg o e)) hA fun U V _ _ m e => ?_
  by_contra ne
  exact apart V ⟨e, ne⟩ m

/-- The name with the ranks `f`, where measures of these ranks exist. -/
noncomputable def ofRank (f : Ω → Ordinal.{u}) : DepMeasureName Ω := ⟨{x | ∃ N : NormalMeasure (Set.Iio x), o N = f x}, fun _ h => h.choose⟩

/-- A function that gives the rank of `W` over all measures above it gives a name whose measure has this rank over all of them. -/
theorem AbsRank.ofRank {W U : NormalMeasure Ω} {f : Ω → Ordinal.{u}} (h : AbsRank W f) (lt : MitchellLT W U) :
    ∃ d : (ofRank f).dom ∈ U.U, o (value U ⟨MainMeas.ofRank f, d⟩).1 = o W := by
  obtain ⟨n, hn⟩ := value_surjective U ⟨W, lt⟩
  have hn : (value U n).1 = W := congrArg Subtype.val hn
  have r := h U n hn
  have d : (MainMeas.ofRank f).dom ∈ U.U := Filter.mem_of_superset r fun x ⟨k, e⟩ => ⟨_, e⟩
  refine ⟨d, ?_⟩
  rw [← hn]
  refine le_antisymm (rank_le_iff.mpr (Filter.mem_of_superset r ?_)) (rank_le_iff.mpr (Filter.mem_of_superset r ?_))
  all_goals
    rintro x ⟨k, e⟩
    have q : ∃ N : NormalMeasure (Set.Iio x), o N = f x := ⟨_, e⟩
    have s : o ((MainMeas.ofRank f).localM x q) = f x := q.choose_spec
  · exact ⟨q, k, (s.trans e.symm).le⟩
  · exact ⟨k, q, (e.trans s.symm).le⟩

/-- **A rank without a function.** -/
theorem exists_rank_no_function (dir : ∀ W₁ W₂ : NormalMeasure Ω, ∃ U, MitchellLT W₁ U ∧ MitchellLT W₂ U)
    (high : ∀ β < (Order.succ ((2 : Cardinal.{u}) ^ #Ω)).ord, ∃ W : NormalMeasure Ω, β ≤ o W) :
    ∃ α : Ordinal.{u}, plus Ω * plus Ω ≤ α ∧ (∃ W : NormalMeasure Ω, o W = α) ∧
      ∀ W : NormalMeasure Ω, o W = α → (∀ f, ¬ AbsRank W f) ∧ ∀ w, ¬ Absolute W w := by
  let θ := (Order.succ ((2 : Cardinal.{u}) ^ #Ω)).ord
  have ex : ∀ β < θ, ∃ W : NormalMeasure Ω, o W = β := by
    intro β hβ
    obtain ⟨W, hW⟩ := high β hβ
    rcases hW.eq_or_lt with e | l
    · exact ⟨W, e.symm⟩
    · obtain ⟨V, -, e⟩ := exists_rank_eq W β l; exact ⟨V, e⟩
  suffices H : ∃ α, (∃ W : NormalMeasure Ω, o W = α) ∧ ∀ W : NormalMeasure Ω, o W = α → ∀ f, ¬ AbsRank W f by
    obtain ⟨α, ⟨W, e⟩, h⟩ := H
    refine ⟨α, not_lt.mp fun l => ?_, ⟨W, e⟩, fun V k => ⟨h V k, fun w hw => h V k _ (absolute_rank hw)⟩⟩
    obtain ⟨f, hf⟩ := exists_canon_sq l
    exact h W e f fun U n q => (hf.eq_iff U n).mp ((congrArg o q).trans e)
  by_contra no
  push Not at no
  have all (β : Set.Iio θ) : ∃ W : NormalMeasure Ω, o W = β.1 ∧ ∃ f, AbsRank W f := no β.1 (ex β.1 β.2)
  choose W hW f hf using all
  let t (y : θ.ToType) : Set.Iio θ := ⟨Ordinal.typein (α := θ.ToType) (· < ·) y, Ordinal.typein_lt_self y⟩
  have inj : Function.Injective fun y => ofRank (f (t y)) := by
    intro y z h
    have h : ofRank (f (t y)) = ofRank (f (t z)) := h
    obtain ⟨U, a, b⟩ := dir (W (t y)) (W (t z))
    obtain ⟨d, p⟩ := (hf (t y)).ofRank a
    obtain ⟨d', p'⟩ := (hf (t z)).ofRank b
    have e : (⟨_, d⟩ : Name U) = ⟨_, d'⟩ := Subtype.ext h
    rw [e, p', hW, hW] at p
    exact (Ordinal.typein_injective (α := θ.ToType) (· < ·) p).symm
  obtain ⟨U, -⟩ := ex 0 (Cardinal.ord_pos.mpr (bot_le.trans_lt (Order.lt_succ _)))
  have := (mk_le_of_injective inj).trans (card_names_le U)
  rw [mk_toType, card_ord] at this
  exact (Order.lt_succ _).not_ge this

end LogicUnity.CrossRepo.MainMeas

import LogicUnity.CrossRepo.RoadCrossRootMainMeasNames
import Mathlib.Order.Filter.FilterProduct

/-!
# The Mitchell rank and the names

`Ω` is a well-order, `U` a normal measure on it, `o` the Mitchell rank. For a name `w` let `rankFn w x` be the
rank of the measure `w x`, and let `height x` be the least ordinal above the ranks of all normal measures
on the points below `x`.

* `rank_le_iff`, `rank_lt_iff`: ranks of measures below `U` compare like the ranks of the names at almost all
  points, with no bound on the ranks.
* `const_le_rank_iff`: for `α` below the order type of `Ω`: `α ≤ o W` iff `α ≤ o (w x)` for almost all `x`.
* `const_le_height_iff`: for such `α`: `α ≤ o U` iff `α ≤ height x` for almost all `x`.
* `rankIso`: the ordinals below `o U` are, in order, the germs of functions below `height`, and the rank of a
  measure corresponds to the germ of `rankFn` of its name. So `o U` is the class of `height`.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellRankTransfinite (o mitchellLT_wf o_lt_of_mitchellLT
  exists_pred_of_lt_rank Complete complete_of_lt_type)

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every ordinal below the rank of `U` is the rank of a measure below `U`. -/
theorem exists_rank_eq (U : NormalMeasure Ω) :
    ∀ β < o U, ∃ W, MitchellLT W U ∧ o W = β := by
  have wf := mitchellLT_wf (Ω := Ω)
  induction U using wf.induction with
  | _ U ih =>
    intro β hβ
    obtain ⟨W, hW, le⟩ := exists_pred_of_lt_rank hβ
    rcases le.eq_or_lt with e | l
    · exact ⟨W, hW, e.symm⟩
    · obtain ⟨V, hV, e⟩ := ih W hW β l
      exact ⟨V, mitchellLT_trans hV hW, e⟩

omit [WellFoundedLT Ω] in
/-- A condition on measures that can be met at almost all points is met by a name. -/
theorem exists_name (U : NormalMeasure Ω) (P : ∀ x : Ω, NormalMeasure (Set.Iio x) → Prop)
    (h : {x | ∃ N, P x N} ∈ U.U) : ∃ n : Name U, ∀ x k, P x (n.1.localM x k) :=
  ⟨⟨⟨{x | ∃ N, P x N}, fun _ k => k.choose⟩, h⟩, fun _ k => k.choose_spec⟩

/-- The points at which the ranks of two names satisfy a relation. -/
def ranks (R : Ordinal.{u} → Ordinal.{u} → Prop) (w v : DepMeasureName Ω) : Set Ω :=
  {x | ∃ (h : x ∈ w.dom) (k : x ∈ v.dom), R (o (w.localM x h)) (o (v.localM x k))}

theorem rank_le_of (U : NormalMeasure Ω) (W : NormalMeasure Ω) :
    ∀ w v : Name U, (value U w).1 = W → ranks (· ≤ ·) w.1 v.1 ∈ U.U →
      o W ≤ o (value U v).1 := by
  have wf := mitchellLT_wf (Ω := Ω)
  induction W using wf.induction with
  | _ W ih =>
    intro w v e h
    by_contra lt
    obtain ⟨W', hW', le⟩ := exists_pred_of_lt_rank (not_le.mp lt)
    obtain ⟨z, hz⟩ := value_surjective U ⟨W', mitchellLT_trans hW' (e ▸ (value U w).2)⟩
    have hz' : (value U z).1 = W' := congrArg Subtype.val hz
    have b : below z.1 w.1 ∈ U.U := value_lt_iff.mp (by rw [hz', e]; exact hW')
    obtain ⟨n, hn⟩ := exists_name U
      (fun x N => ∃ (a : x ∈ z.1.dom) (k : x ∈ v.1.dom),
        MitchellLT N (v.1.localM x k) ∧ o (z.1.localM x a) ≤ o N) (by
      refine Filter.mem_of_superset (Filter.inter_mem b h) ?_
      rintro x ⟨⟨a, _, l⟩, ⟨_, k, m⟩⟩
      obtain ⟨N, hN, q⟩ := exists_pred_of_lt_rank ((o_lt_of_mitchellLT l).trans_le m)
      exact ⟨N, a, k, hN, q⟩)
    have n1 : MitchellLT (value U n).1 (value U v).1 := value_lt_iff.mpr
      (Filter.mem_of_superset n.2 fun x hx => ⟨hx, (hn x hx).choose_spec.choose,
        (hn x hx).choose_spec.choose_spec.1⟩)
    have n2 := ih W' hW' z n hz' (Filter.mem_of_superset n.2 fun x hx =>
      ⟨(hn x hx).choose, hx, (hn x hx).choose_spec.choose_spec.2⟩)
    exact ((le.trans n2).trans_lt (o_lt_of_mitchellLT n1)).false

theorem rank_lt_of {U : NormalMeasure Ω} {w v : Name U} (h : ranks (· < ·) w.1 v.1 ∈ U.U) :
    o (value U w).1 < o (value U v).1 := by
  obtain ⟨n, hn⟩ := exists_name U
    (fun x N => ∃ (a : x ∈ w.1.dom) (k : x ∈ v.1.dom),
      MitchellLT N (v.1.localM x k) ∧ o (w.1.localM x a) ≤ o N) (by
    refine Filter.mem_of_superset h ?_
    rintro x ⟨a, k, l⟩
    obtain ⟨N, hN, q⟩ := exists_pred_of_lt_rank l
    exact ⟨N, a, k, hN, q⟩)
  refine (rank_le_of U _ w n rfl (Filter.mem_of_superset n.2 fun x hx =>
    ⟨(hn x hx).choose, hx, (hn x hx).choose_spec.choose_spec.2⟩)).trans_lt (o_lt_of_mitchellLT ?_)
  exact value_lt_iff.mpr (Filter.mem_of_superset n.2 fun x hx => ⟨hx,
    (hn x hx).choose_spec.choose, (hn x hx).choose_spec.choose_spec.1⟩)

/-- **Ranks of measures below `U` compare like the ranks of their names at almost all points.** -/
theorem rank_le_iff {U : NormalMeasure Ω} {w v : Name U} :
    o (value U w).1 ≤ o (value U v).1 ↔ ranks (· ≤ ·) w.1 v.1 ∈ U.U := by
  refine ⟨fun h => ?_, rank_le_of U _ w v rfl⟩
  by_contra no
  refine (rank_lt_of (w := v) (v := w) (Filter.mem_of_superset (Filter.inter_mem
    (Ultrafilter.compl_mem_iff_notMem.mpr no) (Filter.inter_mem w.2 v.2)) ?_)).not_ge h
  rintro x ⟨n, a, b⟩
  exact ⟨b, a, not_le.mp fun l => n ⟨a, b, l⟩⟩

theorem rank_lt_iff {U : NormalMeasure Ω} {w v : Name U} :
    o (value U w).1 < o (value U v).1 ↔ ranks (· < ·) w.1 v.1 ∈ U.U := by
  refine ⟨fun h => ?_, rank_lt_of⟩
  by_contra no
  refine (rank_le_iff.mpr (Filter.mem_of_superset (Filter.inter_mem
    (Ultrafilter.compl_mem_iff_notMem.mpr no) (Filter.inter_mem w.2 v.2)) ?_)).not_gt h
  rintro x ⟨n, a, b⟩
  exact ⟨b, a, not_lt.mp fun l => n ⟨a, b, l⟩⟩

/-- **A rank below the order type is read off the name**: `α ≤ o W` iff `α ≤ o (w x)` for almost all `x`. -/
theorem const_le_rank_iff (U : NormalMeasure Ω) (α : Ordinal.{u})
    (hα : α < Ordinal.type (α := Ω) (· < ·)) : ∀ w : Name U,
      α ≤ o (value U w).1 ↔ {x | ∃ h : x ∈ w.1.dom, α ≤ o (w.1.localM x h)} ∈ U.U := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro w
    constructor
    · intro h
      refine Filter.mem_of_superset (Filter.inter_mem w.2 (complete_of_lt_type hα U
        (fun γ => {x | ∃ h : x ∈ w.1.dom, γ < o (w.1.localM x h)}) fun γ hγ => ?_)) ?_
      · obtain ⟨V, hV, le⟩ := exists_pred_of_lt_rank (hγ.trans_le h)
        obtain ⟨z, hz⟩ := value_surjective U ⟨V, mitchellLT_trans hV (value U w).2⟩
        have hz' : (value U z).1 = V := congrArg Subtype.val hz
        have b : below z.1 w.1 ∈ U.U := value_lt_iff.mp (by rw [hz']; exact hV)
        have c := (ih γ hγ (hγ.trans hα) z).mp (by rw [hz']; exact le)
        refine Filter.mem_of_superset (Filter.inter_mem b c) ?_
        rintro x ⟨⟨_, k, l⟩, ⟨_, m⟩⟩
        exact ⟨k, m.trans_lt (o_lt_of_mitchellLT l)⟩
      · rintro x ⟨hx, all⟩
        refine ⟨hx, le_of_forall_lt fun γ hγ => ?_⟩
        exact (all γ hγ).2
    · intro h
      refine le_of_forall_lt fun γ hγ => ?_
      obtain ⟨n, hn⟩ := exists_name U
        (fun x N => ∃ k : x ∈ w.1.dom, MitchellLT N (w.1.localM x k) ∧ γ ≤ o N) (by
        refine Filter.mem_of_superset h ?_
        rintro x ⟨k, l⟩
        obtain ⟨N, hN, q⟩ := exists_pred_of_lt_rank (hγ.trans_le l)
        exact ⟨N, k, hN, q⟩)
      have a := (ih γ hγ (hγ.trans hα) n).mpr (Filter.mem_of_superset n.2 fun x hx =>
        ⟨hx, (hn x hx).choose_spec.2⟩)
      refine a.trans_lt (o_lt_of_mitchellLT (value_lt_iff.mpr ?_))
      exact Filter.mem_of_superset n.2 fun x hx => ⟨hx, (hn x hx).choose, (hn x hx).choose_spec.1⟩

/-! ### The rank of `U` as the class of one function -/

/-- The least ordinal above the ranks of the normal measures on the points below `x`. -/
noncomputable def height (x : Ω) : Ordinal.{u} :=
  ⨆ N : NormalMeasure (Set.Iio x), Order.succ (o N)

theorem lt_height {x : Ω} {β : Ordinal.{u}} :
    β < height x ↔ ∃ N : NormalMeasure (Set.Iio x), β ≤ o N := by
  unfold height
  rw [Ordinal.lt_iSup_iff]
  simp only [Order.lt_succ_iff]

/-- Every ordinal below `height x` is the rank of a measure on the points below `x`. -/
theorem exists_of_lt_height {x : Ω} {β : Ordinal.{u}} (h : β < height x) :
    ∃ N : NormalMeasure (Set.Iio x), o N = β := by
  obtain ⟨N, hN⟩ := lt_height.mp h
  rcases hN.eq_or_lt with e | l
  · exact ⟨N, e.symm⟩
  · obtain ⟨W, _, e⟩ := exists_rank_eq N β l
    exact ⟨W, e⟩

open Classical in
/-- The rank of the name at each point. -/
noncomputable def rankFn (w : DepMeasureName Ω) (x : Ω) : Ordinal.{u} :=
  if h : x ∈ w.dom then o (w.localM x h) else 0

theorem rankFn_of_mem {w : DepMeasureName Ω} {x : Ω} (h : x ∈ w.dom) :
    rankFn w x = o (w.localM x h) := dif_pos h

theorem rankFn_lt_height {w : DepMeasureName Ω} {x : Ω} (h : x ∈ w.dom) : rankFn w x < height x :=
  rankFn_of_mem h ▸ lt_height.mpr ⟨_, le_rfl⟩

/-- For `α` below the order type of `Ω`: the rank of `U` is at least `α` iff `α ≤ height x` for almost
all `x`. -/
theorem const_le_height_iff (U : NormalMeasure Ω) {α : Ordinal.{u}}
    (hα : α < Ordinal.type (α := Ω) (· < ·)) : α ≤ o U ↔ {x | α ≤ height x} ∈ U.U := by
  constructor
  · intro h
    refine Filter.mem_of_superset (complete_of_lt_type hα U
      (fun γ => {x : Ω | γ < height x}) fun γ hγ => ?_) fun x hx => le_of_forall_lt hx
    obtain ⟨V, hV, le⟩ := exists_pred_of_lt_rank (hγ.trans_le h)
    obtain ⟨z, hz⟩ := value_surjective U ⟨V, hV⟩
    have c := (const_le_rank_iff U γ (hγ.trans hα) z).mp (by rw [hz]; exact le)
    exact Filter.mem_of_superset c fun x ⟨_, m⟩ => lt_height.mpr ⟨_, m⟩
  · intro h
    refine le_of_forall_lt fun γ hγ => ?_
    obtain ⟨n, hn⟩ := exists_name U (fun _ N => γ ≤ o N)
      (Filter.mem_of_superset h fun x hx => lt_height.mp (hγ.trans_le hx))
    exact ((const_le_rank_iff U γ (hγ.trans hα) n).mpr
      (Filter.mem_of_superset n.2 fun x hx => ⟨hx, hn x hx⟩)).trans_lt (o_lt_of_mitchellLT (value U n).2)

/-- Classes of functions from `Ω` to the ordinals modulo `U`. -/
abbrev OrdGerm (U : NormalMeasure Ω) := Filter.Germ (U.U : Filter Ω) Ordinal.{u}

theorem germ_lt_iff {U : NormalMeasure Ω} {w v : Name U} :
    ((rankFn w.1 : Ω → Ordinal.{u}) : OrdGerm U) < (rankFn v.1 : Ω → Ordinal.{u}) ↔
      o (value U w).1 < o (value U v).1 := by
  rw [rank_lt_iff, Filter.Germ.coe_lt]
  constructor
  · intro h
    refine Filter.mem_of_superset (Filter.inter_mem h (Filter.inter_mem w.2 v.2)) ?_
    rintro x ⟨l, a, b⟩
    refine ⟨a, b, ?_⟩
    rw [← rankFn_of_mem a, ← rankFn_of_mem b]
    exact l
  · intro h
    refine Filter.mem_of_superset h ?_
    rintro x ⟨a, b, l⟩
    change rankFn w.1 x < rankFn v.1 x
    rw [rankFn_of_mem a, rankFn_of_mem b]
    exact l

theorem germ_eq_iff {U : NormalMeasure Ω} {w v : Name U} :
    ((rankFn w.1 : Ω → Ordinal.{u}) : OrdGerm U) = (rankFn v.1 : Ω → Ordinal.{u}) ↔
      o (value U w).1 = o (value U v).1 := by
  constructor
  · intro h
    exact le_antisymm (not_lt.mp fun l => ((germ_lt_iff.mpr l).ne h.symm))
      (not_lt.mp fun l => ((germ_lt_iff.mpr l).ne h))
  · intro h
    exact le_antisymm (not_lt.mp fun l => (germ_lt_iff.mp l).ne h.symm)
      (not_lt.mp fun l => (germ_lt_iff.mp l).ne h)

/-- **The rank of `U` is the class of `height`**: the ordinals below `o U` correspond, in order, to the
classes of functions below `height`, and the rank of a measure below `U` goes to the class of the ranks
of its name. -/
theorem rankIso (U : NormalMeasure Ω) :
    ∃ e : Set.Iio (o U) ≃o Set.Iio ((height : Ω → Ordinal.{u}) : OrdGerm U), ∀ w : Name U,
      (e ⟨o (value U w).1, o_lt_of_mitchellLT (value U w).2⟩).1 =
        ((rankFn w.1 : Ω → Ordinal.{u}) : OrdGerm U) := by
  have ex : ∀ β : Set.Iio (o U), ∃ w : Name U, o (value U w).1 = β.1 := by
    rintro ⟨β, hβ⟩
    obtain ⟨W, hW, e⟩ := exists_rank_eq U β hβ
    obtain ⟨w, hw⟩ := value_surjective U ⟨W, hW⟩
    exact ⟨w, by rw [hw]; exact e⟩
  choose n hn using ex
  have lt : ∀ w : Name U, ((rankFn w.1 : Ω → Ordinal.{u}) : OrdGerm U) < (height : Ω → Ordinal.{u}) :=
    fun w => Filter.Germ.coe_lt.mpr (Filter.mem_of_superset w.2 fun x hx => rankFn_lt_height hx)
  let f : Set.Iio (o U) → Set.Iio ((height : Ω → Ordinal.{u}) : OrdGerm U) :=
    fun β => ⟨_, lt (n β)⟩
  have mono : StrictMono f := fun β γ h => by
    refine Subtype.mk_lt_mk.mpr (germ_lt_iff.mpr ?_)
    rw [hn, hn]
    exact h
  have surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    induction g using Filter.Germ.inductionOn with
    | _ g =>
      have hg' : {x | g x < height x} ∈ U.U := Filter.Germ.coe_lt.mp hg
      obtain ⟨w, hw⟩ := exists_name U (fun x N => o N = g x)
        (Filter.mem_of_superset hg' fun x hx => exists_of_lt_height hx)
      refine ⟨⟨o (value U w).1, o_lt_of_mitchellLT (value U w).2⟩, Subtype.ext ?_⟩
      refine (germ_eq_iff.mpr (hn _)).trans (Filter.Germ.coe_eq.mpr ?_)
      exact Filter.mem_of_superset w.2 fun x hx => (rankFn_of_mem hx).trans (hw x hx)
  refine ⟨mono.orderIsoOfSurjective f surj, fun w => ?_⟩
  exact germ_eq_iff.mpr (hn _)

end LogicUnity.CrossRepo.MainMeas

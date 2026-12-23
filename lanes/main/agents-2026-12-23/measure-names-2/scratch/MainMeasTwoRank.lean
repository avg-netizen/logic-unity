import LogicUnity.CrossRepo.RoadCrossRootMainMeasCount

/-!
# Ordinals that have one function over all normal measures

`Ω` is a well-order. `Canon α f`: over every normal measure `U`, and for every name `w`, the measure of `w` has
rank at least `α` iff `w x` has rank at least `f x` for almost all `x`. The function does not depend on `U`.

* `Canon.eq_iff`: then the rank is `α` iff the rank of `w x` is `f x` for almost all `x`.
* `Canon.sup`: a supremum of successors, indexed by `Ω`.
* `exists_canon`: every ordinal below the successor cardinal of `#Ω` has such a function.
* `canon_succ`: so has the successor cardinal itself, by `x ↦` the successor cardinal of the number of points
  below `x`.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellRankTransfinite (o o_lt_of_mitchellLT exists_pred_of_lt_rank)
open Cardinal

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `f` is a function for `α`, over all normal measures. -/
def Canon (α : Ordinal.{u}) (f : Ω → Ordinal.{u}) : Prop :=
  ∀ (U : NormalMeasure Ω) (w : Name U),
    α ≤ o (value U w).1 ↔ {x | ∃ h : x ∈ w.1.dom, f x ≤ o (w.1.localM x h)} ∈ U.U

/-- Below a name whose ranks exceed `g` there is a name whose ranks are at least `g`. -/
theorem exists_below {U : NormalMeasure Ω} {w : Name U} {g : Ω → Ordinal.{u}}
    (h : {x | ∃ k : x ∈ w.1.dom, g x < o (w.1.localM x k)} ∈ U.U) :
    ∃ n : Name U, MitchellLT (value U n).1 (value U w).1 ∧
      {x | ∃ k : x ∈ n.1.dom, g x ≤ o (n.1.localM x k)} ∈ U.U := by
  obtain ⟨n, hn⟩ := exists_name U
    (fun x N => ∃ k : x ∈ w.1.dom, MitchellLT N (w.1.localM x k) ∧ g x ≤ o N) (by
    refine Filter.mem_of_superset h ?_
    rintro x ⟨k, l⟩
    obtain ⟨N, hN, q⟩ := exists_pred_of_lt_rank l
    exact ⟨N, k, hN, q⟩)
  exact ⟨n, value_lt_iff.mpr (Filter.mem_of_superset n.2 fun x hx =>
    ⟨hx, (hn x hx).choose, (hn x hx).choose_spec.1⟩),
    Filter.mem_of_superset n.2 fun x hx => ⟨hx, (hn x hx).choose_spec.2⟩⟩

theorem Canon.lt_iff {α : Ordinal.{u}} {f : Ω → Ordinal.{u}} (c : Canon α f)
    (U : NormalMeasure Ω) (w : Name U) :
    α < o (value U w).1 ↔ {x | ∃ h : x ∈ w.1.dom, f x < o (w.1.localM x h)} ∈ U.U := by
  constructor
  · intro h
    obtain ⟨V, hV, le⟩ := exists_pred_of_lt_rank h
    obtain ⟨z, hz⟩ := value_surjective U ⟨V, mitchellLT_trans hV (value U w).2⟩
    have hz' : (value U z).1 = V := congrArg Subtype.val hz
    have b : below z.1 w.1 ∈ U.U := value_lt_iff.mp (by rw [hz']; exact hV)
    refine Filter.mem_of_superset (Filter.inter_mem b ((c U z).mp (by rw [hz']; exact le))) ?_
    rintro x ⟨⟨_, k, l⟩, ⟨_, m⟩⟩
    exact ⟨k, m.trans_lt (o_lt_of_mitchellLT l)⟩
  · intro h
    obtain ⟨n, lt, hn⟩ := exists_below h
    exact ((c U n).mpr hn).trans_lt (o_lt_of_mitchellLT lt)

/-- The exact rank. -/
theorem Canon.eq_iff {α : Ordinal.{u}} {f : Ω → Ordinal.{u}} (c : Canon α f)
    (U : NormalMeasure Ω) (w : Name U) :
    o (value U w).1 = α ↔ {x | ∃ h : x ∈ w.1.dom, o (w.1.localM x h) = f x} ∈ U.U := by
  constructor
  · intro e
    refine Filter.mem_of_superset (Filter.inter_mem ((c U w).mp e.ge)
      (Ultrafilter.compl_mem_iff_notMem.mpr fun h => ((c.lt_iff U w).mpr h).ne' e)) ?_
    rintro x ⟨⟨k, l⟩, n⟩
    exact ⟨k, le_antisymm (not_lt.mp fun m => n ⟨k, m⟩) l⟩
  · intro h
    refine le_antisymm (not_lt.mp fun l => ?_)
      ((c U w).mpr (Filter.mem_of_superset h fun x ⟨k, e⟩ => ⟨k, e.ge⟩))
    obtain ⟨x, ⟨k, e⟩, ⟨_, m⟩⟩ := U.U.nonempty_of_mem (Filter.inter_mem h ((c.lt_iff U w).mp l))
    exact m.ne' e

/-- **Suprema along `Ω`**, by normality. -/
theorem Canon.sup {p : Ω → Prop} {α : Ω → Ordinal.{u}} {f : Ω → Ω → Ordinal.{u}}
    (c : ∀ b, p b → Canon (α b) (f b)) :
    Canon (⨆ b : {b // p b}, Order.succ (α b))
      (fun x => ⨆ b : {b // p b ∧ b < x}, Order.succ (f b x)) := by
  intro U w
  constructor
  · intro h
    have all : {x | ∀ b < x, p b → ∃ k : x ∈ w.1.dom, f b x < o (w.1.localM x k)} ∈ U.U := by
      refine U.diag (fun b => {x | p b → ∃ k : x ∈ w.1.dom, f b x < o (w.1.localM x k)}) fun b => ?_
      by_cases pb : p b
      · have l : α b < o (value U w).1 := lt_of_lt_of_le
          (Ordinal.lt_iSup_iff.mpr ⟨⟨b, pb⟩, Order.lt_succ _⟩) h
        exact Filter.mem_of_superset (((c b pb).lt_iff U w).mp l) fun x hx _ => hx
      · exact Filter.mem_of_superset Filter.univ_mem fun x _ k => absurd k pb
    refine Filter.mem_of_superset (Filter.inter_mem w.2 all) ?_
    rintro x ⟨k, hx⟩
    refine ⟨k, Ordinal.iSup_le fun b => Order.succ_le_of_lt ?_⟩
    exact (hx b.1 b.2.2 b.2.1).2
  · intro h
    refine Ordinal.iSup_le fun b => Order.succ_le_of_lt (((c b.1 b.2).lt_iff U w).mpr ?_)
    refine Filter.mem_of_superset (Filter.inter_mem h (U.tail b.1)) ?_
    rintro x ⟨⟨k, l⟩, bx⟩
    exact ⟨k, lt_of_lt_of_le (Ordinal.lt_iSup_iff.mpr ⟨⟨b.1, b.2, bx⟩, Order.lt_succ _⟩) l⟩

/-- The relation `R` between points below `x`. -/
def cut (R : Ω → Ω → Prop) (x : Ω) (b c : Ω) : Prop := R b c ∧ b < x

omit [WellFoundedLT Ω] in
theorem cut_wf (R : Ω → Ω → Prop) [h : IsWellFounded Ω R] (x : Ω) : IsWellFounded Ω (cut R x) :=
  ⟨Subrelation.wf (fun h => h.1) h.wf⟩

attribute [local instance] cut_wf

/-- **The ranks of a well-founded relation on `Ω`** have as functions the ranks of its parts. -/
theorem canon_rank (R : Ω → Ω → Prop) [IsWellFounded Ω R] (a : Ω) :
    Canon (IsWellFounded.rank R a) (fun x => IsWellFounded.rank (cut R x) a) := by
  induction a using IsWellFounded.induction R with
  | _ a ih =>
    have e := Canon.sup (p := fun b => R b a) ih
    rw [← IsWellFounded.rank_eq] at e
    have f : (fun x => IsWellFounded.rank (cut R x) a) = fun x =>
        ⨆ b : {b // R b a ∧ b < x}, Order.succ (IsWellFounded.rank (cut R x) b.1) :=
      funext fun x => IsWellFounded.rank_eq (cut R x) a
    rw [f]
    exact e

omit [LinearOrder Ω] [WellFoundedLT Ω] in
/-- The rank of a relation pulled back along a function onto an initial part of the ordinals. -/
theorem rank_pull {Λ : Type u} (g : Λ → Ordinal.{u}) (hg : ∀ b, ∀ γ < g b, ∃ c, g c = γ) (b : Λ) :
    @IsWellFounded.rank Λ (fun c d => g c < g d) ⟨InvImage.wf g Ordinal.lt_wf⟩ b = g b := by
  haveI : IsWellFounded Λ (fun c d => g c < g d) := ⟨InvImage.wf g Ordinal.lt_wf⟩
  induction b using IsWellFounded.induction (fun c d => g c < g d) with
  | _ b ih =>
    rw [IsWellFounded.rank_eq]
    refine le_antisymm (Ordinal.iSup_le fun c => ?_) (le_of_forall_lt fun γ hγ => ?_)
    · rw [ih c.1 c.2]
      exact Order.succ_le_of_lt c.2
    · obtain ⟨c, rfl⟩ := hg b γ hγ
      exact Ordinal.lt_iSup_iff.mpr ⟨⟨c, hγ⟩, by rw [ih c hγ]; exact Order.lt_succ _⟩

/-- A type maps onto the ordinals below `δ` if it has at least as many elements. -/
theorem exists_onto {Λ : Type u} {δ : Ordinal.{u}} (h0 : δ ≠ 0) (h : δ.card ≤ #Λ) :
    ∃ g : Λ → Ordinal.{u}, (∀ b, g b < δ) ∧ ∀ γ < δ, ∃ b, g b = γ := by
  haveI : Nonempty δ.ToType := Ordinal.nonempty_toType_iff.mpr h0
  rw [← Cardinal.mk_toType] at h
  obtain ⟨i⟩ := h
  have sur := Function.invFun_surjective i.injective
  refine ⟨fun b => Ordinal.typein (α := δ.ToType) (· < ·) (Function.invFun i b), fun b => ?_,
    fun γ hγ => ?_⟩
  · exact Ordinal.typein_lt_self _
  · obtain ⟨y, hy⟩ := Ordinal.typein_surj (α := δ.ToType) (· < ·) (by rwa [Ordinal.type_toType])
    obtain ⟨b, hb⟩ := sur y
    exact ⟨b, (congrArg _ hb).trans hy⟩

omit [WellFoundedLT Ω] in
/-- Every ordinal with at most `#Ω` elements has a function, which can be given by a relation on `Ω`. -/
theorem exists_canon_rel (U : NormalMeasure Ω) {α : Ordinal.{u}} (h : α.card ≤ #Ω) :
    ∃ (R : Ω → Ω → Prop) (_ : IsWellFounded Ω R) (a : Ω), IsWellFounded.rank R a = α := by
  have inf := infinite_of_measure U
  obtain ⟨g, g1, g2⟩ := exists_onto (Λ := Ω) (δ := Order.succ α) (Order.succ_ne_bot α) (by
    rw [Order.succ_eq_add_one, Ordinal.card_add_one]
    exact add_le_of_le inf h (one_le_aleph0.trans inf))
  obtain ⟨a, ha⟩ := g2 α (Order.lt_succ α)
  exact ⟨_, ⟨InvImage.wf g Ordinal.lt_wf⟩, a,
    (rank_pull g (fun b γ hγ => g2 γ (hγ.trans (g1 b))) a).trans ha⟩

theorem exists_canon {α : Ordinal.{u}} (h : α.card ≤ #Ω) : ∃ f : Ω → Ordinal.{u}, Canon α f := by
  by_cases hU : Nonempty (NormalMeasure Ω)
  · obtain ⟨U⟩ := hU
    obtain ⟨R, hR, a, rfl⟩ := exists_canon_rel U h
    exact ⟨_, canon_rank R a⟩
  · exact ⟨fun _ => 0, fun U => absurd ⟨U⟩ hU⟩

/-! ### The successor cardinal of `#Ω` -/

omit [WellFoundedLT Ω] in
/-- Relations on the segments come from one relation on `Ω`. -/
theorem rel_of_family (U : NormalMeasure Ω) (E : ∀ x : Ω, Set.Iio x → Set.Iio x → Prop) :
    ∃ R : Ω → Ω → Prop, {x | ∀ a b : Set.Iio x, R a b ↔ E x a b} ∈ U.U := by
  let Q : Ω → Ω → Ω → Prop := fun a b x => ∃ (h : a < x) (k : b < x), E x ⟨a, h⟩ ⟨b, k⟩
  refine ⟨fun a b => {x | Q a b x} ∈ U.U, ?_⟩
  refine Filter.mem_of_superset (U.diag (fun a => {x | ∀ b < x, (Q a b x ↔ {y | Q a b y} ∈ U.U)})
    fun a => U.diag (fun b => {x | Q a b x ↔ {y | Q a b y} ∈ U.U}) fun b => ae_iff_limit U _) ?_
  intro x hx a b
  exact (hx a.1 a.2 b.1 b.2).symm.trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨a.2, b.2, h⟩⟩

/-- The bound on the number of ordinals below `δ` by a function onto them. -/
theorem card_le_of_onto {Λ : Type u} {δ : Ordinal.{u}} (g : Λ → Ordinal.{u})
    (h : ∀ γ < δ, ∃ b, g b = γ) : δ.card ≤ #Λ := by
  choose f hf using h
  have inj : Function.Injective fun γ : Set.Iio δ => f γ.1 γ.2 := fun γ β e => by
    refine Subtype.ext ?_
    rw [← hf γ.1 γ.2, ← hf β.1 β.2]
    exact congrArg g e
  have := Cardinal.mk_le_of_injective (β := ULift.{u + 1} Λ)
    (f := fun γ : Set.Iio δ => ULift.up (f γ.1 γ.2)) fun _ _ e => inj (congrArg ULift.down e)
  rwa [Cardinal.mk_Iio_ordinal, mk_uLift, lift_le] at this

omit [WellFoundedLT Ω] in
theorem exists_rank_cut (R : Ω → Ω → Prop) [IsWellFounded Ω R] (x a : Ω) :
    ∀ γ < IsWellFounded.rank (cut R x) a,
      ∃ b : Set.Iio x, IsWellFounded.rank (cut R x) b.1 = γ := by
  induction a using IsWellFounded.induction (cut R x) with
  | _ a ih =>
    intro γ hγ
    rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at hγ
    obtain ⟨⟨c, hc⟩, l⟩ := hγ
    rcases (Order.lt_succ_iff.mp l).eq_or_lt with e | l
    · exact ⟨⟨c, hc.2⟩, e.symm⟩
    · exact ih c hc γ l

omit [WellFoundedLT Ω] in
/-- Ranks computed below `x` have at most as many elements as there are points below `x`. -/
theorem card_rank_cut (R : Ω → Ω → Prop) [IsWellFounded Ω R] (x a : Ω) :
    (IsWellFounded.rank (cut R x) a).card ≤ #(Set.Iio x) :=
  card_le_of_onto _ (exists_rank_cut R x a)

omit [WellFoundedLT Ω] in
theorem rank_cut_eq (R : Ω → Ω → Prop) [IsWellFounded Ω R] {x : Ω} (g : Set.Iio x → Ordinal.{u})
    (hg : ∀ b, ∀ γ < g b, ∃ c, g c = γ) (hR : ∀ a b : Set.Iio x, R a b ↔ g a < g b) (a : Ω) :
    ∀ h : a < x, IsWellFounded.rank (cut R x) a = g ⟨a, h⟩ := by
  induction a using IsWellFounded.induction (cut R x) with
  | _ a ih =>
    intro h
    rw [IsWellFounded.rank_eq]
    refine le_antisymm (Ordinal.iSup_le fun c => ?_) (le_of_forall_lt fun γ hγ => ?_)
    · rw [ih c.1 c.2 c.2.2]
      exact Order.succ_le_of_lt ((hR ⟨c.1, c.2.2⟩ ⟨a, h⟩).mp c.2.1)
    · obtain ⟨c, rfl⟩ := hg _ γ hγ
      have k : cut R x c.1 a := ⟨(hR c ⟨a, h⟩).mpr hγ, c.2⟩
      exact Ordinal.lt_iSup_iff.mpr ⟨⟨c.1, k⟩, by rw [ih c.1 k c.2]; exact Order.lt_succ _⟩

/-- **The successor cardinal of `#Ω` has the function `x ↦` successor cardinal of the number of points
below `x`.** -/
theorem canon_succ :
    Canon (Order.succ #Ω).ord (fun x : Ω => (Order.succ #(Set.Iio x)).ord) := by
  classical
  intro U w
  constructor
  · intro h
    by_contra no
    have small : {x | ∃ k : x ∈ w.1.dom, (o (w.1.localM x k)).card ≤ #(Set.Iio x)} ∈ U.U := by
      refine Filter.mem_of_superset
        (Filter.inter_mem w.2 (Ultrafilter.compl_mem_iff_notMem.mpr no)) ?_
      rintro x ⟨k, n⟩
      exact ⟨k, Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (not_le.mp fun l => n ⟨k, l⟩))⟩
    have ex : ∀ x : Ω, ∃ g : Set.Iio x → Ordinal.{u}, (∀ b, ∀ γ < g b, ∃ c, g c = γ) ∧
        ∀ k : x ∈ w.1.dom, (o (w.1.localM x k)).card ≤ #(Set.Iio x) →
          ∀ γ < o (w.1.localM x k), ∃ b, g b = γ := by
      intro x
      by_cases k : ∃ k : x ∈ w.1.dom, (o (w.1.localM x k)).card ≤ #(Set.Iio x) ∧
          o (w.1.localM x k) ≠ 0
      · obtain ⟨k, c, h0⟩ := k
        obtain ⟨g, g1, g2⟩ := exists_onto h0 c
        exact ⟨g, fun b γ l => g2 γ (l.trans (g1 b)), fun _ _ => g2⟩
      · refine ⟨fun _ => 0, fun _ γ l => absurd l (not_lt.mpr bot_le), fun a c γ l => ?_⟩
        have : o (w.1.localM x a) = 0 := by
          by_contra h0
          exact k ⟨a, c, h0⟩
        rw [this] at l
        exact absurd l (not_lt.mpr bot_le)
    choose g g1 g2 using ex
    obtain ⟨R, hR⟩ := rel_of_family U fun x a b => g x a < g x b
    haveI wf : IsWellFounded Ω R := by
      refine ⟨wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨s, hs⟩ => ?_⟩⟩
      obtain ⟨x, hx, sx⟩ := U.U.nonempty_of_mem
        (Filter.inter_mem hR (U.countable _ fun n => U.tail (s n)))
      have sx' : ∀ n, s n < x := fun n => Set.mem_iInter.mp sx n
      exact (wellFounded_iff_isEmpty_descending_chain.mp Ordinal.lt_wf).false
        ⟨fun n => g x ⟨s n, sx' n⟩, fun n => (hx ⟨s (n + 1), sx' _⟩ ⟨s n, sx' n⟩).mp (hs n)⟩
    have c := Canon.sup (p := fun _ : Ω => True) fun b _ => canon_rank R b
    have card : (⨆ b : {_b : Ω // True}, Order.succ (IsWellFounded.rank R b.1)).card ≤ #Ω := by
      refine card_le_of_onto (IsWellFounded.rank R) fun γ hγ => ?_
      obtain ⟨b, l⟩ := Ordinal.lt_iSup_iff.mp hγ
      exact IsWellFounded.mem_range_rank_of_le (Order.lt_succ_iff.mp l)
    have lt := (c.lt_iff U w).mp
      (lt_of_lt_of_le (Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr card)) h)
    obtain ⟨x, hx, ⟨k, cx⟩, ⟨_, l⟩⟩ :=
      U.U.nonempty_of_mem (Filter.inter_mem hR (Filter.inter_mem small lt))
    obtain ⟨b, hb⟩ := g2 x k cx _ l
    have e := rank_cut_eq R (g x) (g1 x) hx b.1 b.2
    refine (Ordinal.lt_iSup_iff.mpr ⟨⟨b.1, trivial, b.2⟩, ?_⟩ :
      _ < ⨆ b : {b : Ω // True ∧ b < x}, Order.succ (IsWellFounded.rank (cut R x) b.1)).ne hb
    rw [e]
    exact Order.lt_succ _
  · intro h
    refine le_of_forall_lt fun γ hγ => ?_
    obtain ⟨R, hR, a, rfl⟩ := exists_canon_rel U
      (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hγ))
    refine ((canon_rank R a).lt_iff U w).mpr (Filter.mem_of_superset h ?_)
    rintro x ⟨k, l⟩
    exact ⟨k, (Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr (card_rank_cut R x a))).trans_le l⟩

/-- **Every ordinal up to the successor cardinal of `#Ω` has a function over all normal measures.** -/
theorem exists_canon_le {α : Ordinal.{u}} (h : α ≤ (Order.succ #Ω).ord) :
    ∃ f : Ω → Ordinal.{u}, Canon α f := by
  rcases h.eq_or_lt with rfl | l
  · exact ⟨_, canon_succ⟩
  · exact exists_canon (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp l))

end LogicUnity.CrossRepo.MainMeas

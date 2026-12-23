import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepIter

/-!
# Small levels from a normal measure on all subsets

`nm_card`: if U is a normal measure on all subsets of κ, then κ is a regular uncountable cardinal θ. `clubs_mem`: U contains the clubs.

`small_levels`: **U is a normal measure on all subsets of κ, the members of `fixC κ` are unbounded in δ, P ⊆ L_δ[U] is countable. Then there are countable κ' < d, a family W and an elementary map
J : L_d[W] → L_δ[U] with J κ' = κ and P in its range, such that W is normal on κ' at d, d is ample, and all iterates of (L_d[W], ∈, W) along well-orders are well-founded.** No normal measure on all subsets
of κ' exists (`not_countable`), and countably many elements of W have an empty intersection (`empty_inter`).

`lev_extend`: a family W' ⊇ W that is normal on κ' at some e ≥ d has L_d[W'] = L_d[W].

`compare_full`: **the iterate of (L_d[W], ∈, W) of length κ is (L_E[U], ∈, U) for an ample E with κ < E < κ⁺**: an initial part of the L_δ[U], δ ≥ κ⁺, which do not move.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Normal measures on all subsets -/

/-- **There is none on a countable set.** -/
theorem not_countable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω) : ¬ Countable Ω := by
  intro h
  obtain ⟨a, -⟩ := U.U.nonempty_of_mem Filter.univ_mem
  have : Nonempty Ω := ⟨a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Ω
  obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable (fun n => Ioi (e n)) fun n => U.tail _)
  obtain ⟨n, rfl⟩ := he x
  exact lt_irrefl _ (mem_iInter.mp hx n)

section Full
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c))

/-- The type of the elements below c is the place of c. -/
theorem type_below (c : A) : typeLT (Iio c) = place c := rfl

include U in
/-- **κ is a regular uncountable cardinal.** -/
theorem nm_card : ∃ θ : Cardinal.{u}, θ.IsRegular ∧ ℵ₀ < θ ∧ θ.ord = place c := by
  obtain ⟨a0, -⟩ := U.U.nonempty_of_mem Filter.univ_mem
  have up (a : Iio c) : ∃ b, a < b := U.U.nonempty_of_mem (U.tail a)
  have lim : Order.IsSuccLimit (place c) := by
    refine ⟨not_isMin_iff.mpr ⟨_, place_lt.mpr a0.2⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => ?_⟩
    obtain ⟨x, rfl⟩ := below ho
    obtain ⟨y, hy⟩ := up x
    exact (Order.succ_le_of_lt (place_lt.mpr (show x.1 < y.1 from hy))).trans_lt (place_lt.mpr (show y.1 < c from y.2))
  have r : (place c).cof.IsRegular := isRegular_cof lim
  have e : (place c).cof.ord = place c := by
    refine (Ordinal.ord_cof_le _).eq_of_not_lt fun l => ?_
    obtain ⟨S, hS, tS⟩ := Ordinal.exists_ord_cof_eq (Iio c)
    rw [← cof_type, type_below] at tS
    obtain ⟨x, hx⟩ := below l
    have tx : typeLT (Iio x.1) = typeLT S := by rw [type_below, hx, tS]
    obtain ⟨f⟩ := Ordinal.type_eq.mp tx
    let H : Iio c → Set (Iio c) := fun a => if h : a.1 < x.1 then Ioi (f ⟨a.1, h⟩).1 else univ
    have hH (a) : H a ∈ U.U := by
      by_cases h : a.1 < x.1
      · simp only [H, dif_pos h]; exact U.tail _
      · simp only [H, dif_neg h]; exact Filter.univ_mem
    obtain ⟨y, hy, xy⟩ := U.above (U.diag H hH) x
    obtain ⟨s, sS, ys⟩ := hS y
    obtain ⟨b, hb⟩ := f.surjective ⟨s, sS⟩
    have := hy ⟨b.1, (show b.1 < x.1 from b.2).trans x.2⟩ (lt_trans (show b.1 < x.1 from b.2) xy)
    simp only [H, dif_pos (show b.1 < x.1 from b.2)] at this
    rw [show f ⟨b.1, b.2⟩ = _ from hb] at this
    exact absurd (show s < y from this) (not_lt.mpr ys)
  refine ⟨_, r, r.aleph0_le.lt_of_ne fun k => ?_, e⟩
  refine not_countable U ?_
  have h1 : (place c).card = ℵ₀ := by rw [← e, ← k]; exact Cardinal.card_ord _
  have h2 : #(Iio c) = (place c).card := by rw [← type_below c]; exact (Ordinal.card_type (α := Iio c) (· < ·)).symm
  exact Cardinal.mk_le_aleph0_iff.mp (h2.trans h1).le

/-- **The clubs are in U.** -/
theorem clubs_mem {θ : Cardinal.{u}} (hθ : θ.ord = place c) {C : Set Ordinal.{u}} (hC : C ∈ clubs θ) : {x : Iio c | place x.1 ∈ C} ∈ U.U := by
  obtain ⟨D, ⟨h1, h2⟩, s⟩ := hC
  have ex (a : Iio c) : ∃ b : Iio c, place b.1 ∈ D ∧ a < b := by
    obtain ⟨a', ha'⟩ : ∃ b, a < b := U.U.nonempty_of_mem (U.tail a)
    obtain ⟨⟨b, hb⟩, k1, k2⟩ := h2.isCofinal ⟨place a'.1, by rw [mem_Iio, hθ]; exact place_lt.mpr a'.2⟩
    obtain ⟨y, rfl⟩ := below (c := c) (by rw [← hθ]; exact hb)
    exact ⟨y, k1, lt_of_lt_of_le ha' (not_lt.mp fun l => absurd (place_lt.mpr (show y.1 < a'.1 from l)) (not_lt.mpr k2))⟩
  choose m m1 m2 using ex
  obtain ⟨a0, -⟩ := U.U.nonempty_of_mem Filter.univ_mem
  refine Filter.mem_of_superset (Filter.inter_mem (U.diag (fun a => Ioi (m a)) fun a => U.tail _) (U.tail a0)) fun x hx => s ?_
  have xθ : place x.1 < θ.ord := by rw [hθ]; exact place_lt.mpr x.2
  refine h2.dirSupClosed (d := {y | y.1 ∈ D ∧ y.1 < place x.1}) (fun y hy => hy.1) ⟨⟨place (m a0).1, by rw [mem_Iio, hθ]; exact place_lt.mpr (m a0).2⟩, m1 a0, place_lt.mpr (hx.1 a0 hx.2)⟩ (fun y hy z hz => ?_)
    (a := ⟨place x.1, xθ⟩) ⟨fun y hy => hy.2.le, fun z hz => ?_⟩
  · rcases le_total y z with l | l
    · exact ⟨z, hz, l, le_rfl⟩
    · exact ⟨y, hy, le_rfl, l⟩
  · by_contra l
    have l : z.1 < place x.1 := not_le.mp l
    obtain ⟨a, ha⟩ := below (c := c) (l.trans (place_lt.mpr x.2))
    have ax : a < x := show a.1 < x.1 from place_lt.mp (by rw [ha]; exact l)
    have h3 : place (m a).1 ≤ z.1 := hz (a := ⟨place (m a).1, by rw [mem_Iio, hθ]; exact place_lt.mpr (m a).2⟩) ⟨m1 a, place_lt.mpr (hx.1 a ax)⟩
    rw [← ha] at h3
    exact absurd (place_lt.mpr (show a.1 < (m a).1 from m2 a)) (not_lt.mpr h3)

theorem clubZ_sub {θ : Cardinal.{u}} (hθ : θ.ord = place c) : clubZ θ ⊆ ofZ U := fun y ⟨h1, h2⟩ => ⟨by rwa [← hθ], clubs_mem U hθ h2⟩

/-! ### Small levels -/

/-- Countably many elements of a normal family on a countable κ have an empty intersection. -/
theorem empty_inter {W : Set ZFSet.{u}} {κ d : Ordinal.{u}} (H : NormalAt W κ d) (h : (Iio κ).Countable) (h0 : 0 < κ) : ∃ G : ℕ → ZFSet.{u}, (∀ n, G n ∈ W) ∧ ∀ z, ∃ n, z ∉ G n := by
  obtain ⟨e, he⟩ := h.exists_eq_range ⟨0, h0⟩
  refine ⟨fun n => ZFSet.sep (fun x => (e n).toZFSet ∈ x) κ.toZFSet, fun n => H.tail _ (by have : e n ∈ Iio κ := he ▸ mem_range_self n; exact this), fun z => ?_⟩
  by_contra k
  push Not at k
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.mem_sep.mp (k 0)).1
  obtain ⟨n, rfl⟩ : a ∈ range e := he ▸ (show a ∈ Iio κ from ha)
  exact ZFSet.mem_irrefl _ (ZFSet.mem_sep.mp (k n)).2

/-- **Extensions keep the level**: W ⊆ W', both normal on κ, at d and at a limit e ≥ d, e > κ. -/
theorem lev_extend {W W' : Set ZFSet.{u}} {κ d e : Ordinal.{u}} (H : NormalAt W κ d) (H' : NormalAt W' κ e) (de : d ≤ e) (le : Order.IsSuccLimit e) (κe : κ < e) (s : W ⊆ W') :
    (∀ x ∈ Lev W d, x ∈ W ↔ x ∈ W') ∧ ∀ a ≤ d, Lev W a = Lev W' a := by
  have key : ∀ a ≤ d, Lev W a = Lev W' a ∧ ∀ x ∈ Lev W a, x ∈ W ↔ x ∈ W' := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    intro ha
    have e1 : Lev W a = Lev W' a := by
      ext y
      rw [mem_lev, mem_lev]
      refine exists_congr fun b => and_congr_right fun hb => ?_
      obtain ⟨h1, h2⟩ := ih b hb (hb.le.trans ha)
      rw [← h1, def_congr h2]
    refine ⟨e1, fun x hx => ⟨fun k => s k, fun k => ?_⟩⟩
    by_contra no
    have h1 := s ((H.ultra x (lev_mono ha hx) (H'.sub x k)).resolve_left no)
    have hx' : x ∈ Lev W' e := lev_mono (ha.trans de) (e1 ▸ hx)
    have h2 : κ.toZFSet \ x ∈ Lev W' e := lev_sep le (Q := fun S x => ¬ S.E (x 1) (x 0)) (Bd.not (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩)) ![x] (fun i => by rw [Subsingleton.elim i 0]; exact hx') ((ord_mem _ _).mpr κe)
    have := H'.inter _ hx' _ h2 k h1
    rw [show x ∩ (κ.toZFSet \ x) = ∅ from by ext w; simp only [ZFSet.mem_inter, ZFSet.mem_sdiff, ZFSet.notMem_empty, iff_false]; tauto] at this
    exact H'.empty this
  exact ⟨(key d le_rfl).2, fun a ha => (key a ha).1⟩

/-- **The example.** The only assumption on κ is a normal measure U on all its subsets; δ is such that the members of `fixC κ` are unbounded in δ, for example a limit cardinal above κ (`long_card`). -/
theorem small_levels (l : LongC (place c) (typeLT A)) {P : Set ZFSet.{u}} (hP : P ⊆ Lev (ofZ U) (typeLT A)) (cP : P.Countable) :
    ∃ (W : Set ZFSet.{u}) (κ' d : Ordinal.{u}) (J : Lev W d → Lev (ofZ U) (typeLT A)), EMap W d (ofZ U) (typeLT A) J ∧ d.card ≤ ℵ₀ ∧ (Lev W d).Countable ∧ LongC κ' d ∧ Ample d ∧ NormalAt W κ' d ∧
      (∃ k : κ' < d, (J ⟨κ'.toZFSet, (ord_mem _ _).mpr k⟩).1 = (place c).toZFSet) ∧ (∀ p ∈ P, ∃ x, (J x).1 = p) ∧
      ∀ (A' : Type u) [LinearOrder A'] [WellFoundedLT A'] (c' : A') (hE' : Ample (typeLT A')) (H' : NormalAt W (place c') (typeLT A')), typeLT A' = d → place c' = κ' →
        ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE' H' I) := by
  have hE := l.ample
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨W, κ', d, J, h, -, -, Ld, cd, cL, hW, -, ⟨kd, hk⟩, hp⟩ := exists_level H.sub hE (typein_lt_type _ c) hP cP
  have l' := h.long Ld LE H.sub kd hk l
  refine ⟨W, κ', d, J, h, cd, cL, l', l'.ample, h.normal Ld LE hW kd hk H, ⟨kd, hk⟩, hp, fun A' _ _ c' hE' H' eA ec I _ _ => ?_⟩
  subst eA ec
  exact wf_down hE H hE' H' h (Subtype.ext hk) I (siter_wf_of_common hE H I fun S hS => by
    choose Y h1 _ h2 using hS
    obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
    exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)

end Full

/-! ### Comparison -/

section Compare
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {θ : Cardinal.{u}}

/-- `iterate_small`, with the normality of the club filter at E. -/
theorem iterate_club (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).size < θ) (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ NormalAt (clubZ θ) θ.ord E ∧ ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  have hV := ((normalAt_iff hE).mp H).1
  let m := ((normalAt_iff hE).mp H).2
  let hδ := hE.limC (pos_type c)
  have := wf_ord hE H (Stage θ) wf
  have l : θ.ord < typeLT ((innerShort hδ m).Iter (Stage θ)) := (jc_kappa hδ m h small).symm.trans_lt (typein_lt_type _ _)
  refine ⟨typeLT ((innerShort hδ m).Iter (Stage θ)), iter_ample hE m r h small, inner_long hδ m (Stage θ), l, club_iterate hE m r h small l, ?_⟩
  choose y hy using fun F : SName c V (Stage θ) => exists_den hV hE m (θ := θ) F.2
  have eqv (F F' : SName c V (Stage θ)) : (sset hE H (Stage θ)).r F F' ↔ y F = y F' :=
    (den_bin hV hE m r h small 2 F.2 F'.2 (hy F) (hy F')).symm
  let f : SIter hE H (Stage θ) → Lev (clubZ θ) (typeLT ((innerShort hδ m).Iter (Stage θ))) := fun p =>
    Quotient.liftOn p (fun F => ⟨y F, lev_clubs θ _ ▸ (den_onto hV hE m r h small _).mp ⟨F.1, F.2, hy F⟩⟩) fun F F' k => Subtype.ext ((eqv F F').mp k)
  have bij : Function.Bijective f := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun F F' k => ?_
      exact Quotient.sound ((eqv F F').mpr (congrArg Subtype.val k))
    · rintro ⟨x, hx⟩
      obtain ⟨F, hF, k⟩ := (den_onto hV hE m r h small x).mpr (by rwa [lev_clubs])
      exact ⟨Quotient.mk _ ⟨F, hF⟩, Subtype.ext (den_unique hV hE m r h small (hy ⟨F, hF⟩) k)⟩
  refine ⟨Equiv.ofBijective f bij, fun p q => ?_, fun p => ?_⟩
  · refine Quotient.inductionOn₂ p q fun F F' => ?_
    exact (den_bin hV hE m r h small 0 F.2 F'.2 (hy F) (hy F')).symm
  · refine Quotient.inductionOn p fun F => ?_
    exact (den_pred hV hE m r h small F.2 (hy F)).symm

/-- The number of the elements of an iterate. -/
theorem card_iter (I : Type u) [LinearOrder I] {μ : Cardinal.{u}} (h : ℵ₀ ≤ μ) (hL : #(Lev V (typeLT A)) ≤ Cardinal.lift.{u+1} μ) (hI : #I ≤ μ) : #(SIter hE H I) ≤ Cardinal.lift.{u+1} μ := by
  classical
  let T := Σ n : ℕ, Fin n → I
  let g : Lev V (typeLT A) × T → SIter hE H I := fun x =>
    if k : ∃ f : (Fin x.2.1 → Iio c) → ZFSet.{u}, IsCode x.1 f then SIter.cl hE H ⟨fun s => k.choose (s ∘ x.2.2), _, _, x.2.2, k.choose_spec.sfun, rfl⟩ else SIter.cst hE H I x.1
  have hg : Function.Surjective g := fun p => by
    obtain ⟨F, rfl⟩ := exists_cl hE H p
    obtain ⟨n, f, a, ⟨y, hy, k⟩, e⟩ := F.2
    have ex : ∃ f' : (Fin n → Iio c) → ZFSet.{u}, IsCode (V := V) ⟨y, hy⟩ f' := ⟨f, k⟩
    refine ⟨(⟨y, hy⟩, ⟨n, a⟩), ?_⟩
    simp only [g, dif_pos ex]
    refine congrArg _ (Subtype.ext ?_)
    rw [e]
    funext s
    exact ((IsCode.at (V := V) (y := ⟨y, hy⟩) k (s ∘ a) _).mp ((ex.choose_spec.at (s ∘ a) _).mpr rfl))
  refine (Cardinal.mk_le_of_surjective hg).trans ?_
  have h1 : #T ≤ μ := by
    rw [show #T = #(List I) from Cardinal.mk_congr List.equivSigmaTuple.symm]
    exact (Cardinal.mk_list_le_max I).trans (max_le h hI)
  rw [Cardinal.mk_prod]
  calc _ ≤ Cardinal.lift.{u+1} μ * Cardinal.lift.{u+1} μ := mul_le_mul' ((Cardinal.lift_id'.{u, u+1} _).le.trans hL) (by simpa using Cardinal.lift_le.{u+1}.mpr h1)
    _ = Cardinal.lift.{u+1} μ := Cardinal.mul_eq_self (by simpa using h)

/-- **Comparison with a measure on all subsets.** U is a normal measure on all subsets of κ = θ; the level L_δ[V] has at most θ elements and fewer than θ functions, and its iterate of length θ is well-founded. Then this
iterate is (L_E[U], ∈, U) with E ample, θ < E < θ⁺. -/
theorem compare_full {B : Type u} [LinearOrder B] [WellFoundedLT B] {k : B} (U : NormalMeasure (Iio k)) (hθ : θ.ord = place k)
    (small : (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).size < θ) (hL : #(Lev V (typeLT A)) ≤ Cardinal.lift.{u+1} θ) (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ place k < E ∧ E < (Order.succ θ).ord ∧ Nonempty (Str.Iso (siterS hE H (Stage θ)) (levZ (ofZ U) E)) := by
  obtain ⟨θ', r, h, e'⟩ := nm_card U
  obtain rfl : θ' = θ := Cardinal.ord_injective (e'.trans hθ.symm)
  obtain ⟨E, aE, AE, kE, HE, e, he⟩ := iterate_club hE H r h small wf
  have HU := normalAt_ofZ U E
  rw [← hθ] at HU
  obtain ⟨h1, h2⟩ := lev_extend HE HU le_rfl (aE.closed (pos_of_gt kE)).limit kE (clubZ_sub U hθ)
  have eL := h2 E le_rfl
  refine ⟨E, aE, AE, hθ ▸ kE, ?_, ⟨⟨e.trans (Equiv.setCongr eL), fun p q => he.mem p q, fun p => (he.big p).trans (h1 _ (e p).2)⟩⟩⟩
  have c1 := card_iter hE H (Stage θ') h.le hL (by simp)
  have c2 : #(Iio E) ≤ #(SIter hE H (Stage θ')) := Cardinal.mk_le_of_injective (f := fun o => e.symm ⟨o.1.toZFSet, (ord_mem _ _).mpr o.2⟩) fun o o' k =>
    Subtype.ext (Ordinal.toZFSet_injective (congrArg Subtype.val (e.symm.injective k)))
  have c3 := c2.trans c1
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at c3
  exact Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr c3)

/-- **For countable levels**, with κ = θ. -/
theorem compare_countable {B : Type u} [LinearOrder B] [WellFoundedLT B] {k : B} (U : NormalMeasure (Iio k)) (hθ : θ.ord = place k) (cL : (Lev V (typeLT A)).Countable) (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ place k < E ∧ E < (Order.succ θ).ord ∧ Nonempty (Str.Iso (siterS hE H (Stage θ)) (levZ (ofZ U) E)) := by
  obtain ⟨θ', r, h, e'⟩ := nm_card U
  obtain rfl : θ' = θ := Cardinal.ord_injective (e'.trans hθ.symm)
  have hA : #A < θ' := by
    have := card_level cL
    rw [Ordinal.card_type] at this
    exact this.trans_lt h
  obtain ⟨E, h1, -, h2⟩ := compare_full hE H U hθ (inner_size _ _ h hA) (cL.le_aleph0.trans (by simpa using h.le)) wf
  exact ⟨E, h1, h2⟩

end Compare
end LogicUnity.CrossRepo.MainCoitPart

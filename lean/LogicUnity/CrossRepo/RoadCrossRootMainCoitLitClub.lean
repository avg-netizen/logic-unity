import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLong
import LogicUnity.CrossRepo.RoadCrossRootMainStageThreeLev
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnNormal

/-!
# Normal measures of L_δ[V]: completeness and examples

All proofs of this module were written by audit 24 (`audit-24/scratch/Ex.lean`) and are moved here.

`NormalAt.complete`: V is κ-complete for sequences in L_δ[V]. `normalAt_ofZ`: a normal measure on all subsets of κ is an example for
every δ. `not_principal`, `not_omega`: principal families and families on κ ≤ ω are not. `normalAt_tails`: for δ ≤ κ the condition is
weak. `club_measure`: the club filter on θ is a normal measure for the level at the length of an iterate along θ. `club_normal`: there
are such θ and E if there is a normal measure on all subsets of some Ω. `club_iterate`: the same for the iterates of L_δ[V].
`hypotheses_met`: the hypotheses of `iter_ample` and `iter_sets` can be met.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel (Lev cls os Dl low lev_transitive lev_mono ord_mem mem_lev def_sub)
open MainCoit (Stage clubs ClubIn)
open SubtleOmega (NormalMeasure)
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A}

/-! ### 1. A normal measure on all subsets, any δ -/

/-- The subsets of κ in W, as sets. -/
def ofZ (W : NormalMeasure (Iio c)) : Set ZFSet.{u} :=
  {y | y ⊆ (place c).toZFSet ∧ {x : Iio c | (place x.1).toZFSet ∈ y} ∈ W.U}

theorem os_sub (X : Set (Iio c)) : os (place c) (im c X) ⊆ (place c).toZFSet := fun z hz => by
  obtain ⟨x, -, rfl⟩ := mem_oim.mp hz; exact mem_kap.mpr ⟨x, rfl⟩

theorem mem_ofZ (W : NormalMeasure (Iio c)) (X : Set (Iio c)) : os (place c) (im c X) ∈ ofZ W ↔ X ∈ W.U := by
  have : {x : Iio c | (place x.1).toZFSet ∈ os (place c) (im c X)} = X := by
    ext x; rw [mem_setOf_eq, mem_oim]
    exact ⟨fun ⟨y, hy, e⟩ => zpl_inj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  exact ⟨fun h => this ▸ h.2, fun h => ⟨os_sub X, this.symm ▸ h⟩⟩

/-- **Example**, for every δ. -/
theorem normalAt_ofZ (W : NormalMeasure (Iio c)) (δ : Ordinal.{u}) : NormalAt (ofZ W) (place c) δ where
  sub _ h := h.1
  empty h := by
    have := h.2
    simp only [ZFSet.notMem_empty, setOf_false] at this
    exact W.U.empty_notMem this
  inter x _ y _ h k := by
    rw [← of_sub h.1, ← of_sub k.1, ← oim_inter]
    exact (mem_ofZ W _).mpr (Filter.inter_mem h.2 k.2)
  ultra x _ s := by
    rw [← of_sub s, ← oim_compl, mem_ofZ, mem_ofZ]
    exact W.U.mem_or_compl_mem _
  tail a ha := by
    obtain ⟨a, rfl⟩ := below ha
    rw [← oim_tail]; exact (mem_ofZ W _).mpr (W.tail a)
  normal F _ hf k := by
    obtain ⟨f, g⟩ := exists_gr hf
    rw [g.regr, mem_ofZ] at k
    obtain ⟨h, -, p⟩ := (allSets W).press (n := 0) (f := f) trivial
    have p := p Fin.elim0
    simp only [sn_one] at p
    exact ⟨_, place_lt.mpr (h Fin.elim0).2, by rw [g.fiber, mem_ofZ]; exact p k⟩

/-! ### 2. Families that do not satisfy it -/

/-- **A principal family never does.** -/
theorem not_principal {κ δ a : Ordinal.{u}} (ha : a < κ) : ¬ NormalAt {y | y ⊆ κ.toZFSet ∧ a.toZFSet ∈ y} κ δ := fun h =>
  ZFSet.mem_irrefl _ (ZFSet.mem_sep.mp (h.tail a ha).2).2

/-- **No family on κ ≤ ω does**, for an ample δ above κ: so no ultrafilter on ω. -/
theorem not_omega {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (hc : place c ≤ ω) : ¬ NormalAt V (place c) (typeLT A) := fun h =>
  absurd (Page.omega_lt (hE.limC (pos_type c)) ((normalAt_iff hE).mp h).2) (not_lt.mpr hc)

/-! ### 3. κ < δ is needed for the words -/

/-- The sets that contain a final segment of κ. -/
def tails (κ : Ordinal.{u}) : Set ZFSet.{u} := {y | y ⊆ κ.toZFSet ∧ ∃ a < κ, ∀ b < κ, a < b → b.toZFSet ∈ y}

/-- **For δ ≤ κ the condition is weak**: it holds for the final segments of any limit κ, for example of ω. -/
theorem normalAt_tails {κ δ : Ordinal.{u}} (l : Order.IsSuccLimit κ) (h : δ ≤ κ) : NormalAt (tails κ) κ δ where
  sub _ h := h.1
  empty := fun ⟨_, a, ha, k⟩ => ZFSet.notMem_empty _ (k _ (l.succ_lt ha) (Order.lt_succ a))
  inter := fun x _ y _ ⟨h1, a, ha, k⟩ ⟨_, a', ha', k'⟩ =>
    ⟨fun z hz => h1 (ZFSet.mem_inter.mp hz).1, max a a', max_lt ha ha', fun b hb m =>
      ZFSet.mem_inter.mpr ⟨k b hb ((le_max_left _ _).trans_lt m), k' b hb ((le_max_right _ _).trans_lt m)⟩⟩
  ultra x hx s := by
    obtain ⟨b, hb, m⟩ := mem_lev.mp hx
    refine .inr ⟨fun z hz => (ZFSet.mem_sdiff.mp hz).1, b, hb.trans_le h, fun d hd bd => ZFSet.mem_sdiff.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hd, fun k => ?_⟩⟩
    exact absurd ((ord_mem b d).mp (def_sub m k)) (not_lt.mpr bd.le)
  tail a ha := ⟨fun z hz => (ZFSet.mem_sep.mp hz).1, a, ha, fun b hb m => ZFSet.mem_sep.mpr
    ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr m⟩⟩
  normal F hF hf _ := by
    obtain ⟨b, hb, m⟩ := mem_lev.mp hF
    obtain ⟨w, hw, -⟩ := hf.2 b.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hb.trans_le h))
    have t := lev_transitive (V := tails κ) b
    have h1 : ({b.toZFSet} : ZFSet.{u}) ∈ Lev (tails κ) b := t _ (def_sub m hw) _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
    exact absurd ((ord_mem b b).mp (t _ h1 _ (ZFSet.mem_singleton.mpr rfl))) (lt_irrefl _)

/-! ### 4. Completeness -/

/-- **κ-completeness for sequences in L_δ[V].** S is a set in L_δ[V], β < κ, and the sections of S below β are in V. -/
theorem NormalAt.complete {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (h : NormalAt V (place c) (typeLT A)) {S : ZFSet.{u}}
    (hS : S ∈ Lev V (typeLT A)) {β : Ordinal.{u}} (hβ : β < place c)
    (all : ∀ i < β, ZFSet.sep (fun x => ZFSet.pair i.toZFSet x ∈ S) (place c).toZFSet ∈ V) :
    ZFSet.sep (fun x => ∀ i < β, ZFSet.pair i.toZFSet x ∈ S) (place c).toZFSet ∈ V := by
  obtain ⟨hV, m⟩ := (normalAt_iff hE).mp h
  have hδ := hE.limC (pos_type c)
  obtain ⟨β, rfl⟩ := below hβ
  let R : Set (Fin 2 → Iio c) := {s | ZFSet.pair (place (s 0).1).toZFSet (place (s 1).1).toZFSet ∈ S}
  have hR : NumR c (low (place c) V) R := by
    refine (numR_lev hV hE R).mpr ?_
    have LE := (hE.closed (pos_type c)).limit
    have hS' := hS
    rw [Rel.lev_limit LE] at hS'
    simp only [mem_iUnion, mem_Iio, exists_prop] at hS'
    obtain ⟨b, hb, hS'⟩ := hS'
    let a := max b (Order.succ (place c))
    have ha : a < typeLT A := max_lt hb (LE.succ_lt (typein_lt_type _ c))
    have K : (place c).toZFSet ∈ Lev V a := (ord_mem _ _).mpr ((Order.lt_succ _).trans_le (le_max_right _ _))
    have S1 : S ∈ Lev V a := lev_mono (le_max_left _ _) hS'
    have t := lev_transitive (V := V) a
    obtain ⟨y, hy, k⟩ := Dl.cut (V := V) (a := a) (Q := fun z => z ∈ S ∧ ∃ p : Lev V a, ∃ q : Lev V a,
        (z = ZFSet.pair p.1 q.1 ∧ p.1 ∈ (place c).toZFSet ∧ q.1 ∈ (place c).toZFSet))
      ((Dl.memc S1 0).and (Df.ex (Q := fun (v : Fin 1 → Lev V a) (p : Lev V a) => ∃ q : Lev V a,
        ((v 0).1 = ZFSet.pair p.1 q.1 ∧ p.1 ∈ (place c).toZFSet ∧ q.1 ∈ (place c).toZFSet))
        (Df.ex (Q := fun (v : Fin 2 → Lev V a) (q : Lev V a) =>
          ((v 0).1 = ZFSet.pair (v 1).1 q.1 ∧ (v 1).1 ∈ (place c).toZFSet ∧ q.1 ∈ (place c).toZFSet))
          ((Dl.pair t 0 1 2).and ((Dl.memc K 1).and (Dl.memc K 2))))))
    refine ⟨y, lev_mono (LE.succ_lt ha).le hy, fun z => (k z).trans ?_⟩
    constructor
    · rintro ⟨-, hz, p, q, rfl, hp, hq⟩
      obtain ⟨p', e⟩ := mem_kap.mp hp
      obtain ⟨q', e'⟩ := mem_kap.mp hq
      rw [e, e'] at hz ⊢
      exact ⟨![p', q'], hz, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨t _ S1 _ hs, hs, ⟨_, t _ K _ (mem_kap.mpr ⟨s 0, rfl⟩)⟩, ⟨_, t _ K _ (mem_kap.mpr ⟨s 1, rfl⟩)⟩, rfl,
        mem_kap.mpr ⟨_, rfl⟩, mem_kap.mpr ⟨_, rfl⟩⟩
  have sec (i : Iio c) : os (place c) (im c {x | ![i, x] ∈ R}) =
      ZFSet.sep (fun x => ZFSet.pair (place i.1).toZFSet x ∈ S) (place c).toZFSet := by
    ext z; rw [mem_oim, ZFSet.mem_sep, mem_kap]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩
  obtain ⟨b, hb, e⟩ := hR
  obtain ⟨d, d', hd, hd', hc, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (Fin.forall_fin_one.mpr hb)
  have hbd : b < d := hbd 0
  have h0 := hd.zero
  have hn (i : Iio c) : Numb c (low (place c) V) {x | ![i, x] ∈ R} := by
    have hi' : place i.1 < d := (place_lt.mpr i.2).trans hc
    obtain ⟨b', h1, h2⟩ := set_num (U := low (place c) V) (X := {x | ![i, x] ∈ R}) hd hc hd' hdd
      (Q := fun o => pr (pr 0 (place i.1)) o ∈ T (lift c (low (place c) V)) b) (by dfn hd) fun x => (rel_def hd hbd e).2 _
    exact ⟨b', h1.trans l, h2⟩
  have hY : Numb c (low (place c) V) {x | ∀ i < β, ![i, x] ∈ R} := by
    have ha : place β.1 < d := (place_lt.mpr β.2).trans hc
    obtain ⟨b', h1, h2⟩ := set_num (U := low (place c) V) (X := {x | ∀ i < β, ![i, x] ∈ R}) hd hc hd' hdd
      (Q := fun o => ∀ i, i < place β.1 → pr (pr 0 i) o ∈ T (lift c (low (place c) V)) b) (by dfn hd) fun x => by
        constructor
        · intro k i hi
          obtain ⟨i, rfl⟩ := below (hi.trans (place_lt.mpr β.2))
          have hi' : i.1 < β.1 := place_lt.mp hi
          exact ((rel_def hd hbd e).2 ![i, x]).mp (k i hi')
        · intro k i hi
          exact ((rel_def hd hbd e).2 ![i, x]).mpr (k _ (place_lt.mpr hi))
    exact ⟨b', h1.trans l, h2⟩
  have key := (m.mem_D hδ hY).mp (m.complete hδ ⟨b, hb, e⟩ β fun i hi =>
    (m.mem_D hδ (hn i)).mpr (show os _ _ ∈ V by rw [sec]; exact all _ (place_lt.mpr hi)))
  have key : os _ _ ∈ V := key
  convert key using 1
  ext z; rw [mem_oim, ZFSet.mem_sep, mem_kap]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, fun i hi => hx _ (place_lt.mpr hi), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ := below (hi.trans hβ)
    exact hx i (show i.1 < β.1 from place_lt.mp hi)
end

/-! ### 5. The club filter

Not a counterexample in general: over an iterate the club filter on θ is a normal measure for the sets of the iterate. -/

section Club
open RnKunenCoiterationFodor (Pt IsStationary fodor_pressing_down)
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {θ : Cardinal.{u}}

theorem lift_clubs (hc : place c = θ.ord) : lift c (clubs θ) = clubs θ := by
  ext Y
  refine ⟨fun ⟨C, hC, s⟩ => ⟨C, hC, s.trans inter_subset_left⟩, fun ⟨C, hC, s⟩ => ⟨C, hC, subset_inter s ?_⟩⟩
  rw [hc]; exact hC.1

theorem im_club (r : θ.IsRegular) (h : ℵ₀ < θ) (X : Set (Iio c)) :
    im c X ∈ clubs θ ↔ {x : Pt θ | (x : Ordinal.{u}) ∈ im c X} ∈ club r h := (club_iff r h _).symm

/-- **The club filter on θ is a normal measure for the sets with a number below δ**, if δ is at most the length of an iterate along θ
of a structure that obeys the rule. -/
theorem club_measure {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {B : Type u} [LinearOrder B] (L : Short M B)
    [WellFoundedLT (L.Iter (Stage θ))] (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) (o : Obeys L.C L.P pairRule)
    (hδ : LimC (typeLT A)) (len : typeLT A ≤ typeLT (L.Iter (Stage θ))) (hc : place c = θ.ord) : IsMeasure c (clubs θ) := by
  have := club_neBot r h
  have dec (X : Set (Iio c)) (hX : Numb c (clubs θ) X) : im c X ∈ clubs θ ∨ im c Xᶜ ∈ clubs θ := by
    obtain ⟨b, hb, e⟩ := hX
    rw [lift_clubs hc] at e
    obtain ⟨q, rfl⟩ := place_onto (A := L.Iter (Stage θ)) (hb.trans_le len)
    have e : place '' {p | L.C' p q} = im c X := (L.iter_level r h f o q).trans e
    by_cases P : L.P' q
    · exact .inl (e ▸ (L.large_iff r h f q).mp P)
    · have := L.base_wellFounded (I := Stage θ)
      obtain ⟨n, R, a, hR, tr, la⟩ := L.trace q
      have l := (M.large_compl hR a).mpr fun k => P (la.mp k)
      obtain ⟨C, hC, sub⟩ := (M.large_iff_club a (M.compl hR) r h f).mp l
      refine .inr ⟨C, hC, fun o ho => ?_⟩
      obtain ⟨x, rfl⟩ := below (c := c) (o := o) (hc ▸ hC.1 ho)
      refine ⟨x, fun hx => ?_, rfl⟩
      obtain ⟨z, hz, ez⟩ := sub ho
      have : place x.1 ∈ place '' {p | L.C' p q} := e ▸ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, ep⟩ := this
      have : p = L.inc' z := place_inj (ep.trans (ez.symm.trans (L.place_inc z).symm))
      rw [M.sect_compl hR] at hz
      exact hz ((tr z).mpr (this ▸ hp))
  refine ⟨fun k => ?_, fun X Y _ _ k k' => ?_, dec, fun a => ?_, fun f hf k => ?_⟩
  · rw [← club_iff r h] at k
    exact absurd k (by simp)
  · rw [im_club r h] at *
    filter_upwards [k, k'] with x ⟨y, hy, e⟩ ⟨y', hy', e'⟩
    have : y = y' := Subtype.ext (place_inj (e.trans e'.symm))
    exact ⟨y, ⟨hy, this ▸ hy'⟩, e⟩
  · rw [im_club r h]
    have t := (mem_club (r := r) (h := h)).mpr ⟨_, SubtleOmega.isClub_tail h (⟨place a.1, (place_lt.mpr a.2).trans_eq hc⟩ : Pt θ), subset_rfl⟩
    refine Filter.mem_of_superset (x := Ioi _) t fun x hx => ?_
    obtain ⟨y, e⟩ := below (c := c) (o := x.1) (hc ▸ x.2)
    have hx : place a.1 < x.1 := hx
    exact ⟨y, place_lt.mp (e ▸ hx), e⟩
  · rw [im_club r h] at k
    choose g hg using fun x : Pt θ => below (c := c) (o := x.1) (hc ▸ x.2)
    let F : Pt θ → Pt θ := fun x => ⟨place (f fun _ => g x).1, (place_lt.mpr (f _).2).trans_eq hc⟩
    have g_eq {x : Pt θ} {y : Iio c} (e : place y.1 = x.1) : g x = y := Subtype.ext (place_inj ((hg x).trans e.symm))
    obtain ⟨C, hC, sub⟩ := mem_club.mp k
    have st : IsStationary C := fun D hD => Filter.nonempty_of_mem (f := club r h)
      (Filter.inter_mem (mem_club.mpr ⟨C, hC, subset_rfl⟩) (mem_club.mpr ⟨D, hD, subset_rfl⟩))
    obtain ⟨b, hb⟩ := fodor_pressing_down r h st F fun x hx => by
      obtain ⟨y, hy, e⟩ := sub hx
      change place (f fun _ => g x).1 < x.1
      rw [g_eq e, ← e]; exact place_lt.mpr hy
    obtain ⟨y, ey⟩ := below (c := c) (o := b.1) (hc ▸ b.2)
    refine ⟨y, (dec _ (numb_fiber hδ hf y)).resolve_right fun no => ?_⟩
    rw [im_club r h] at no
    obtain ⟨D, hD, sD⟩ := mem_club.mp no
    obtain ⟨x, ⟨-, hx⟩, xD⟩ := hb D hD
    obtain ⟨z, hz, ez⟩ := sD xD
    refine hz (Subtype.ext (place_inj ?_))
    have : place (f fun _ => g x).1 = b.1 := congrArg Subtype.val hx
    rw [g_eq ez] at this
    exact this.trans ey.symm

/-- The sets that contain a club of θ, as sets. -/
def clubZ (θ : Cardinal.{u}) : Set ZFSet.{u} := {y | y ⊆ θ.ord.toZFSet ∧ {a : Ordinal.{u} | a.toZFSet ∈ y} ∈ clubs θ}

theorem low_clubZ (hc : place c = θ.ord) : low (place c) (clubZ θ) = clubs θ := by
  ext Y
  have : {a : Ordinal.{u} | a.toZFSet ∈ os (place c) Y} = Y ∩ Iio θ.ord := by
    ext a; rw [mem_setOf_eq, Rel.mem_os, hc]
    exact ⟨fun ⟨b, h1, h2, h3⟩ => Ordinal.toZFSet_injective h3 ▸ ⟨h2, h1⟩, fun k => ⟨a, k.2, k.1, rfl⟩⟩
  change os _ Y ∈ clubZ θ ↔ _
  rw [clubZ, mem_setOf_eq, this]
  constructor
  · rintro ⟨-, C, hC, s⟩; exact ⟨C, hC, s.trans inter_subset_left⟩
  · rintro ⟨C, hC, s⟩
    refine ⟨fun z hz => ?_, C, hC, subset_inter s hC.1⟩
    obtain ⟨a, ha, -, rfl⟩ := Rel.mem_os.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc ▸ ha)

/-- **The club filter as an example**, if there is a normal measure on all subsets of some Ω: for a regular uncountable θ and an ample E above θ. -/
theorem club_normal {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) : ∃ (θ : Cardinal.{u}) (E : Ordinal.{u}),
    θ.IsRegular ∧ ℵ₀ < θ ∧ Ample E ∧ θ.ord < E ∧ NormalAt (clubZ θ) θ.ord E := by
  obtain ⟨θ, E, J, _, _, r, h, f, hE, l, len⟩ := Page.long U
  have tE : typeLT E.ToType = E := Ordinal.type_toType E
  obtain ⟨c, hc⟩ := place_onto (A := E.ToType) (o := θ.ord) (by rw [tE]; exact l)
  refine ⟨θ, E, r, h, hE, l, ?_⟩
  have hE' : Ample (typeLT E.ToType) := by rw [tE]; exact hE
  have m := club_measure (c := c) (ofRule J U pairRule) r h f (ofRule_obeys J U pairRule) (hE'.limC (pos_type c)) (by rw [tE]; exact len) hc
  have e := low_clubZ hc
  have := (normalAt_iff (V := clubZ θ) hE').mpr ⟨by rw [hc]; exact fun _ h => h.1, e ▸ m⟩
  rwa [hc, tE] at this

/-- **The iterates of L_δ[U]**: for an ample δ the club filter on θ is a normal measure for the level at the length
of the iterate, if this length is above θ. -/
theorem club_iterate {U : Set (Set Ordinal.{u})} (hA : Ample (typeLT A)) (m : IsMeasure c U) (r : θ.IsRegular) (h : ℵ₀ < θ)
    (small : (inner (hA.limC (pos_type c)) m).size < θ) [WellFoundedLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))]
    (l : θ.ord < typeLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))) :
    NormalAt (clubZ θ) θ.ord (typeLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))) := by
  have am := iter_ample hA m r h small
  obtain ⟨d, hd⟩ := place_onto (A := (innerShort (hA.limC (pos_type c)) m).Iter (Stage θ)) l
  have k := club_measure (c := d) (innerShort (hA.limC (pos_type c)) m) r h small (innerShort_obeys (hA.limC (pos_type c)) m)
    (am.limC (pos_type d)) le_rfl hd
  have := (normalAt_iff (V := clubZ θ) am).mpr ⟨by rw [hd]; exact fun _ h => h.1, (low_clubZ hd).symm ▸ k⟩
  rwa [hd] at this

/-- The hypotheses of `iter_ample` and `iter_sets` can be met, with δ above θ, from one normal measure on all subsets. -/
theorem hypotheses_met {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (W : NormalMeasure Ω) : ∃ (θ : Cardinal.{u}) (A : Type u) (_ : LinearOrder A)
    (_ : WellFoundedLT A) (c : A) (U : Set (Set Ordinal.{u})) (hA : Ample (typeLT A)) (m : IsMeasure c U), θ.IsRegular ∧ ℵ₀ < θ ∧
      θ.ord < typeLT A ∧ (inner (hA.limC (pos_type c)) m).size < θ ∧ WellFoundedLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ)) := by
  obtain ⟨θ, A, _, _, c, W', hA, -, r, h, l, am, s⟩ := normal_long W
  exact ⟨θ, A, _, _, c, _, am, ofNormal W', r, h, l, s, ofNormal_wellFounded W' hA⟩
end Club

end LogicUnity.CrossRepo.MainCoitPart

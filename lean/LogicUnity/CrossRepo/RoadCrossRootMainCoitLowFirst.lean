import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowDom
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowTwo
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdLater

/-!
# The first image of κ depends on the length

V is normal on κ, κ is a regular cardinal, δ' < κ⁺ of L[V] ≤ δ, ω·δ' = δ', ω·δ = δ. κ₁(δ) is the image of κ in the ultrapower of L_δ[V] by V (functions in L_δ[V]).

`first_lt`: **κ₁(δ') < κ₁(δ).** So the first stage of the short level L_δ'[V] is a level with a normal measure V₁ on κ' = κ₁(δ'), κ < κ' < κ₁(δ), and κ' is not the image of κ in any stage of L_δ[V] (`no_stage`).
This is the example that "V' is a stage of V" fails for κ < κ' if the second length is small.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Low
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Cld Str Cert
open MainCoit (Stage)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Fn
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

theorem fnO {f : Lev V (typeLT A)} : (levS A V).Fn f (Cld.kp V c) ↔ (∀ x ∈ (place c).toZFSet, ∃! y, ZFSet.pair x y ∈ f.1) ∧ ∀ p ∈ f.1, ∃ x ∈ (place c).toZFSet, ∃ y, p = ZFSet.pair x y := by
  obtain ⟨φ, e⟩ := bd_fn.{u+1}
  exact ((e (levS A V) ![f, Cld.kp V c]).trans ((MainCoitPart.lev_sat V (typeLT A) φ _).trans (e (ZV V) _).symm)).trans fnZ

/-- **The ultrapower along one point**, for ω·δ = δ. -/
theorem one_ult (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [Unique I] : ∃ ev : {f : (levS A V).M // (levS A V).Fn f (Cld.kp V c)} → DIter hE.lims H I,
    (levS A V).IsUlt (Cld.kp V c) (dS hE.lims H I) (cst hE H I) (pt hE H default) ev := by
  let i : Iso (levS A V) (dS hE.lims H PEmpty.{u+1}) := ⟨Equiv.ofBijective _ (Cld.cst_bijective hE H PEmpty.{u+1}), fun x y => (Cld.cst_sat hE H (.mem 0 1 : Fm 2) ![x, y]).symm,
    fun x => (Cld.cst_sat hE H (.big 0 : Fm 1) ![x]).symm⟩
  obtain ⟨ev, k, -⟩ := iter_succ hE H (I := PEmpty.{u+1}) (J := I) (σ := fun x => x.elim) (fun x => x.elim) (l := default) (fun x => x.elim) fun j => .inl (Subsingleton.elim _ _)
  exact ⟨_, Str.IsUlt.back i k⟩

/-- Largeness, with sets. -/
theorem largeO {R : Lev V (typeLT A) → Prop} : (levS A V).Large (Cld.kp V c) R ↔ ∃ u ∈ Lev V (typeLT A), (∀ x, x ∈ u ↔ x ∈ (place c).toZFSet ∧ ∃ h : x ∈ Lev V (typeLT A), R ⟨x, h⟩) ∧ u ∈ V := by
  have t := lev_transitive (V := V) (typeLT A)
  constructor
  · rintro ⟨u, h, k⟩
    refine ⟨u.1, u.2, fun x => ⟨fun hx => ?_, fun ⟨h1, h2, h3⟩ => (h ⟨x, h2⟩).mpr ⟨h1, h3⟩⟩, k⟩
    have m := t _ u.2 _ hx
    have := (h ⟨x, m⟩).mp hx
    exact ⟨this.1, m, this.2⟩
  · rintro ⟨u, hu, h, k⟩
    exact ⟨⟨u, hu⟩, fun x => (h x.1).trans ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, x.2, h3⟩⟩, k⟩
end Fn

section First
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} (hE' : Omc (typeLT B)) (H' : NormalAt V (place c') (typeLT B))
variable (r : (place c).card.IsRegular) (ek : (place c).card.ord = place c) (hc : Closed (place c)) (ec : place c' = place c)
include r ek hc ec

/-- **κ₁(δ') < κ₁(δ)** for δ' < κ⁺ of L[V] ≤ δ. -/
theorem first_lt (short : typeLT B < Bnd.plus V (place c)) (long : Bnd.plus V (place c) ≤ typeLT A) {I I' : Type u} [LinearOrder I] [Unique I] [LinearOrder I'] [Unique I']
    (S : Cld.Stg hE H I) (S' : Cld.Stg hE' H' I') : place S'.b < place S.b := by
  classical
  have T := Bnd.topd_of H hE.1
  obtain ⟨g, hg, G, G1, G2, G3⟩ := exists_dom T r ek hc short
  have hg := lev_mono long hg
  obtain ⟨ev, U⟩ := one_ult hE H I
  obtain ⟨ev', U'⟩ := one_ult hE' H' I'
  have lt := short.le.trans long
  have up {x : ZFSet.{u}} (h : x ∈ Lev V (typeLT B)) : x ∈ Lev V (typeLT A) := lev_mono lt h
  have tA := lev_transitive (V := V) (typeLT A)
  have tB := lev_transitive (V := V) (typeLT B)
  have κA := typein_lt_type (α := A) (· < ·) c
  have mA {o : Ordinal.{u}} (h : o < place c) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (h.trans κA)
  have kk : (Cld.kp V c').1 = (Cld.kp V c).1 := congrArg Ordinal.toZFSet ec
  -- functions of the short level are functions of the long one
  let J (f : {f : (levS B V).M // (levS B V).Fn f (Cld.kp V c')}) : {f : (levS A V).M // (levS A V).Fn f (Cld.kp V c)} := ⟨⟨f.1.1, up f.1.2⟩, fnO.mpr (by have := fnO.mp f.2; rw [ec] at this; exact this)⟩
  -- the elements of κ₁
  have kmem (f : {f : (levS A V).M // (levS A V).Fn f (Cld.kp V c)}) : mem hE.lims H I (ev f) (kap hE H I) ↔ (levS A V).Large (Cld.kp V c) fun x => ∃ y, (levS A V).Vl f.1 x y ∧ y.1 ∈ (place c).toZFSet := by
    obtain ⟨k, k1, k2⟩ := U.const (Cld.kp V c)
    have k2 : ev k = kap hE H I := k2
    rw [← k2]
    refine (U.mem f k).trans ?_
    have key (x : Lev V (typeLT A)) (hx : x.1 ∈ (place c).toZFSet) : (∃ y, (levS A V).Vl f.1 x y ∧ ∃ z, (levS A V).Vl k.1 x z ∧ (levS A V).E y z) ↔ ∃ y, (levS A V).Vl f.1 x y ∧ y.1 ∈ (place c).toZFSet := by
      refine exists_congr fun y => and_congr_right fun _ => ⟨?_, fun h => ⟨_, k1 x hx, h⟩⟩
      rintro ⟨z, h1, h2⟩
      obtain ⟨w, -, hw⟩ := k.2.1 x hx
      have : z = Cld.kp V c := (hw z h1).trans (hw _ (k1 x hx)).symm
      rw [this] at h2; exact h2
    exact exists_congr fun u => and_congr_left fun _ => forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx => key x hx)
  have kmem' (f : {f : (levS B V).M // (levS B V).Fn f (Cld.kp V c')}) : mem hE'.lims H' I' (ev' f) (kap hE' H' I') ↔ (levS B V).Large (Cld.kp V c') fun x => ∃ y, (levS B V).Vl f.1 x y ∧ y.1 ∈ (place c').toZFSet := by
    obtain ⟨k, k1, k2⟩ := U'.const (Cld.kp V c')
    have k2 : ev' k = kap hE' H' I' := k2
    rw [← k2]
    refine (U'.mem f k).trans ?_
    have key (x : Lev V (typeLT B)) (hx : x.1 ∈ (place c').toZFSet) : (∃ y, (levS B V).Vl f.1 x y ∧ ∃ z, (levS B V).Vl k.1 x z ∧ (levS B V).E y z) ↔ ∃ y, (levS B V).Vl f.1 x y ∧ y.1 ∈ (place c').toZFSet := by
      refine exists_congr fun y => and_congr_right fun _ => ⟨?_, fun h => ⟨_, k1 x hx, h⟩⟩
      rintro ⟨z, h1, h2⟩
      obtain ⟨w, -, hw⟩ := k.2.1 x hx
      have : z = Cld.kp V c' := (hw z h1).trans (hw _ (k1 x hx)).symm
      rw [this] at h2; exact h2
    exact exists_congr fun u => and_congr_left fun _ => forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx => key x hx)
  -- the order is kept
  have ord (f f') : mem hE'.lims H' I' (ev' f) (ev' f') → mem hE.lims H I (ev (J f)) (ev (J f')) := by
    intro h
    obtain ⟨u, hu, k1, k2⟩ := largeO.mp ((U'.mem f f').mp h)
    refine (U.mem _ _).mpr (largeO.mpr ⟨u, up hu, fun x => (k1 x).trans ?_, k2⟩)
    rw [ec]
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · rintro ⟨m, y, h1, z, h2, h3⟩
      have h1 : ZFSet.pair x y.1 ∈ f.1.1 := vlL.mp h1
      have h2 : ZFSet.pair x z.1 ∈ f'.1.1 := vlL.mp h2
      exact ⟨up m, ⟨y.1, up y.2⟩, vlL.mpr h1, ⟨z.1, up z.2⟩, vlL.mpr h2, h3⟩
    · rintro ⟨m, y, h1, z, h2, h3⟩
      have h1 := vlL.mp h1
      have h2 := vlL.mp h2
      have in' {w p : ZFSet.{u}} (q : ZFSet.pair x w ∈ p) (hp : p ∈ Lev V (typeLT B)) : x ∈ Lev V (typeLT B) ∧ w ∈ Lev V (typeLT B) :=
        ((PlainMeas.Jh.hi_L V).nice hE'.limit).parts (tB _ hp _ q)
      exact ⟨(in' h1 f.1.2).1, ⟨y.1, (in' h1 f.1.2).2⟩, vlL.mpr h1, ⟨z.1, (in' h2 f'.1.2).2⟩, vlL.mpr h2, h3⟩
  -- the bound g
  have fg : (levS A V).Fn (⟨g, hg⟩ : Lev V (typeLT A)) (Cld.kp V c) := by
    refine fnO.mpr ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      refine ⟨_, (G2 _).mpr ⟨ξ, hξ, rfl⟩, fun y hy => ?_⟩
      obtain ⟨ξ', -, e⟩ := (G2 _).mp hy
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      obtain rfl := Ordinal.toZFSet_injective e1
      exact e2
    · obtain ⟨ξ, hξ, rfl⟩ := (G2 _).mp hp
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ, _, rfl⟩
  have gk : mem hE.lims H I (ev ⟨_, fg⟩) (kap hE H I) := by
    refine (kmem _).mpr (largeO.mpr ⟨_, (Cld.kp V c).2, fun x => ⟨fun hx => ⟨hx, tA _ (Cld.kp V c).2 _ hx, ?_⟩, fun h => h.1⟩, T.top⟩)
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨⟨_, mA (G1 ξ hξ)⟩, vlL.mpr ((G2 _).mpr ⟨ξ, hξ, rfl⟩), Ordinal.toZFSet_mem_toZFSet_iff.mpr (G1 ξ hξ)⟩
  have bound (f) (h : mem hE'.lims H' I' (ev' f) (kap hE' H' I')) : mem hE.lims H I (ev (J f)) (ev ⟨_, fg⟩) := by
    obtain ⟨u, hu, k1, k2⟩ := largeO.mp ((kmem' f).mp h)
    have ff := fnO.mp f.2
    obtain ⟨i, hi, k⟩ := G3 f.1.1 f.1.2 fun a y y' h1 h2 => by
      obtain ⟨x, hx, w, e⟩ := ff.2 _ h1
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.mp e
      exact (ff.1 a hx).unique h1 h2
    refine (U.mem _ _).mpr ?_
    -- the set where f is below g
    let R (x : Lev V (typeLT A)) : Prop := ∃ y, (levS A V).Vl (J f).1 x y ∧ ∃ z, (levS A V).Vl (⟨g, hg⟩ : Lev V (typeLT A)) x z ∧ (levS A V).E y z
    obtain ⟨D, hD, m⟩ : ∃ D < typeLT A, f.1.1 ∈ Lev V D ∧ g ∈ Lev V D ∧ place c < D := by
      obtain ⟨a, h1, h2⟩ := lev_lt hE.limit (up f.1.2)
      obtain ⟨b, h3, h4⟩ := lev_lt hE.limit hg
      exact ⟨max (max a b) (Order.succ (place c)), max_lt (max_lt h1 h3) (hE.limit.succ_lt κA), lev_mono ((le_max_left _ _).trans (le_max_left _ _)) h2,
        lev_mono ((le_max_right _ _).trans (le_max_left _ _)) h4, (Order.lt_succ _).trans_le (le_max_right _ _)⟩
    obtain ⟨Dl', hDl, lD, nD⟩ : ∃ D' < typeLT A, D ≤ D' ∧ PlainMeas.Jh.Nice V (Lev V D') := ⟨D + ω, by simpa using hE.add hD 1, le_self_add, (PlainMeas.Jh.hi_L V).nice (isSuccLimit_add _ isSuccLimit_omega0)⟩
    have mf : f.1.1 ∈ Lev V Dl' := lev_mono lD m.1
    have mg : g ∈ Lev V Dl' := lev_mono lD m.2.1
    have mk : (place c).toZFSet ∈ Lev V Dl' := (ord_mem _ _).mpr (m.2.2.trans_le lD)
    obtain ⟨w, hw, kw⟩ := Dl.cut (V := V) (a := Dl') (Q := fun x => x ∈ (place c).toZFSet ∧ ∃ y z : Lev V Dl', ZFSet.pair x y.1 ∈ f.1.1 ∧ ZFSet.pair x z.1 ∈ g ∧ y.1 ∈ z.1) (by
      have N := nD
      dl N)
    have kw' (x : ZFSet.{u}) : x ∈ w ↔ x ∈ (place c).toZFSet ∧ ∃ y z, ZFSet.pair x y ∈ f.1.1 ∧ ZFSet.pair x z ∈ g ∧ y ∈ z := by
      rw [kw]
      constructor
      · rintro ⟨-, h1, y, z, h2⟩; exact ⟨h1, _, _, h2⟩
      · rintro ⟨h1, y, z, h2, h3, h4⟩
        exact ⟨nD.tr _ mk _ h1, h1, ⟨y, (nD.parts (nD.tr _ mf _ h2)).2⟩, ⟨z, (nD.parts (nD.tr _ mg _ h3)).2⟩, h2, h3, h4⟩
    have hw := lev_mono (V := V) (hE.limit.succ_lt hDl).le hw
    refine largeO.mpr ⟨w, hw, fun x => ?_, ?_⟩
    · rw [kw' x]
      refine and_congr_right fun hx => ⟨?_, ?_⟩
      · rintro ⟨y, z, h1, h2, h3⟩
        have p1 := ((PlainMeas.Jh.hi_L V).nice hE.limit).parts (tA _ (up f.1.2) _ h1)
        have p2 := ((PlainMeas.Jh.hi_L V).nice hE.limit).parts (tA _ hg _ h2)
        exact ⟨p1.1, ⟨y, p1.2⟩, vlL.mpr h1, ⟨z, p2.2⟩, vlL.mpr h2, h3⟩
      · rintro ⟨m, y, h1, z, h2, h3⟩; exact ⟨y.1, z.1, vlL.mp h1, vlL.mp h2, h3⟩
    · -- it is large
      by_contra no
      have hc' := (H.ultra w hw fun x hx => ((kw' x).mp hx).1).resolve_left no
      have mc : (place c).toZFSet \ w ∈ Lev V (typeLT A) := ((PlainMeas.Jh.hi_L V).nice hE.limit).dif (Cld.kp V c).2 hw
      have h3 := H.inter u (up hu) _ mc k2 hc'
      obtain ⟨b, h1, h2⟩ := unbdd hE κA H (Stages.lev_inter hE.limit (up hu) mc) h3 hi
      rw [ZFSet.mem_inter, ZFSet.mem_sdiff] at h1
      obtain ⟨bu, bk, bw⟩ := h1
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp bk
      obtain ⟨_, _, y, h4, h5⟩ := (k1 _).mp bu
      have h5 : y.1 ∈ (place c').toZFSet := h5
      rw [ec] at h5
      obtain ⟨ζ, hζ, ey⟩ := Ordinal.mem_toZFSet_iff.mp h5
      have h4 := vlL.mp h4
      rw [← ey] at h4
      exact bw ((kw' _).mpr ⟨bk, _, _, h4, (G2 _).mpr ⟨ξ, hξ, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (k ξ hξ (Ordinal.toZFSet_mem_toZFSet_iff.mp h2) ζ hζ h4)⟩)
  -- the elements of κ₁ as ordinals
  have num (q : DIter hE.lims H I) (h : mem hE.lims H I q (kap hE H I)) : ∃ o < place S.b, (S.i.e q).1 = o.toZFSet := by
    have h := (S.i.mem _ _).mp h
    rw [S.kap] at h
    obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact ⟨o, ho, e.symm⟩
  obtain ⟨β, hβ, eβ⟩ := num _ gk
  have get (o : Ordinal.{u}) (ho : o < place S'.b) : ∃ f, (S'.i.e (ev' f)).1 = o.toZFSet ∧ mem hE'.lims H' I' (ev' f) (kap hE' H' I') := by
    obtain ⟨q, hq⟩ := S'.i.e.surjective (⟨o.toZFSet, (ord_mem _ _).mpr (ho.trans (typein_lt_type _ S'.b))⟩ : Lev S'.V (typeLT S'.B))
    obtain ⟨f, rfl⟩ := U'.onto q
    have e : (S'.i.e (ev' f)).1 = o.toZFSet := congrArg Subtype.val hq
    refine ⟨f, e, (S'.i.mem _ _).mpr ?_⟩
    rw [S'.kap]
    change (S'.i.e (ev' f)).1 ∈ (place S'.b).toZFSet
    rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ho
  obtain ⟨f0, -⟩ : ∃ f, ev' f = kap hE' H' I' := U'.onto _
  have : Nonempty {f : (levS B V).M // (levS B V).Fn f (Cld.kp V c')} := ⟨f0⟩
  choose! F F1 F2 using get
  have up' (o : Ordinal.{u}) (ho : o < place S'.b) : ∃ x < β, (S.i.e (ev (J (F o)))).1 = x.toZFSet := by
    have h := (S.i.mem _ _).mp (bound _ (F2 o ho))
    have h : (S.i.e (ev (J (F o)))).1 ∈ (S.i.e (ev ⟨_, fg⟩)).1 := h
    rw [eβ] at h
    obtain ⟨x, hx, e⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact ⟨x, hx, e.symm⟩
  choose! φ φ1 φ2 using up'
  have mono (o o' : Ordinal.{u}) (ho : o < place S'.b) (ho' : o' < place S'.b) (l : o < o') : φ o < φ o' := by
    have h : mem hE'.lims H' I' (ev' (F o)) (ev' (F o')) := (S'.i.mem _ _).mpr (by
      change (S'.i.e (ev' (F o))).1 ∈ (S'.i.e (ev' (F o'))).1
      rw [F1 o ho, F1 o' ho']; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    have h := (S.i.mem _ _).mp (ord _ _ h)
    have h : (S.i.e (ev (J (F o)))).1 ∈ (S.i.e (ev (J (F o')))).1 := h
    rw [φ2 o ho, φ2 o' ho'] at h
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp h
  have ge (o : Ordinal.{u}) : o < place S'.b → o ≤ φ o := by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro ho
      by_contra l
      have l := not_le.mp l
      exact absurd (mono _ _ (l.trans ho) ho l) (not_lt.mpr (ih _ l (l.trans ho)))
  exact (le_of_forall_lt fun o ho => (ge o ho).trans_lt (φ1 o ho)).trans_lt hβ

variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, Stages.WfI hE H (Iio a)]
variable {W' : Type u} [LinearOrder W'] [WellFoundedLT W'] [wf' : ∀ a : W', Stages.WfI hE' H' (Iio a)]

omit r ek hc ec wf wf' in
theorem uniq_next {W : Type u} [LinearOrder W] [WellFoundedLT W] {a s : W} (m : IsMin a) (h : a ⋖ s) : Nonempty (Unique (Iio s)) :=
  ⟨⟨⟨⟨a, h.lt⟩⟩, fun j => (Stages.next_cov h j).elim id fun ⟨i, _⟩ => (m.not_lt i.2).elim⟩⟩

/-- **The image of κ in the first stage of the short level is not the image of κ in a stage of the long one.** -/
theorem no_stage (short : typeLT B < Bnd.plus V (place c)) (long : Bnd.plus V (place c) ≤ typeLT A) {a' s' : W'} (m' : IsMin a') (h' : a' ⋖ s') :
    place c < Stages.kp hE' H' s' ∧ ∀ b : W, Stages.kp hE H b ≠ Stages.kp hE' H' s' := by
  have l1 : place c < Stages.kp hE' H' s' := by
    have := Stages.kap_lt hE' H' h'.lt
    rwa [kp_min hE' H' m', ec] at this
  refine ⟨l1, fun b e => ?_⟩
  by_cases mb : IsMin b
  · rw [kp_min hE H mb] at e; exact absurd e l1.ne
  obtain ⟨a, -, mn⟩ := (wellFounded_lt (α := W)).has_min univ ⟨b, trivial⟩
  have m : IsMin a := fun x _ => not_lt.mp (mn x trivial)
  have ab : a < b := lt_of_le_of_ne (not_lt.mp (mn b trivial)) fun e => mb (e ▸ m)
  obtain ⟨s, as, sb⟩ := Stages.exists_next ab
  obtain ⟨u1⟩ := uniq_next m as
  obtain ⟨u2⟩ := uniq_next m' h'
  have l2 : Stages.kp hE' H' s' < Stages.kp hE H s := first_lt hE H hE' H' r ek hc ec short long (Stages.stg hE H (Iio s)) (Stages.stg hE' H' (Iio s'))
  have l3 : Stages.kp hE H s ≤ Stages.kp hE H b := by
    rcases sb.eq_or_lt with rfl | l
    · exact le_rfl
    · exact (Stages.kap_lt hE H l).le
  exact absurd e (l2.trans_le l3).ne'
end First

/-! ### Short lengths -/

/-- **Below κ⁺ of L[V] the lengths d with ω·d = d are cofinal.** -/
theorem exists_short {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (T : Bnd.Topd V κ) (hc : Closed κ) {e : Ordinal.{u}} (he : e < Bnd.plus V κ) : ∃ d, e < d ∧ κ < d ∧ d < Bnd.plus V κ ∧ Omc d := by
  have he := (Bnd.plus_limit T hc).succ_lt he
  obtain ⟨E, F, hF, F1, F2⟩ := Bnd.onto_iff.mpr he
  obtain ⟨δ, hδ, l1, l2⟩ := Bnd.ample_above E (max (Order.succ e) κ)
  have κδ : κ < δ := (le_max_right _ _).trans_lt l2
  have hE : Omc δ := omc_of_closed (hδ.closed (pos_of_gt κδ))
  have Lκ : Order.IsSuccLimit κ := hc.limit
  let x : Lev V δ := ⟨F, lev_mono l1.le hF⟩
  have El := Bnd.nx_elm hδ κδ T Lκ x
  let X := Bnd.Nx κ x
  have w : Stg.Sub1 V (Lev V δ) X := El.sub1 (lev_transitive (V := V) δ)
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V κ := by simpa using (ord_mem (V := V) κ 0).mpr Lκ.bot_lt
  have low : Lev V κ ⊆ X := fun y hy => ⟨⟨y, lev_mono κδ.le hy⟩, hy, dfS_self _ 1⟩
  have xX : F ∈ X := ⟨⟨∅, lev_mono κδ.le m0⟩, m0, dfS_self _ 0⟩
  have kX : κ.toZFSet ∈ X := ⟨⟨∅, lev_mono κδ.le m0⟩, m0, Bnd.dfK_kap hδ κδ T _⟩
  obtain ⟨L, hL⟩ := condensation_low.{u}
  obtain ⟨d, h⟩ := hL V X δ hE w.1 (wit_sub1 w L)
  have om := cond_omc hE w h
  have lowo : ∀ a < κ, a.toZFSet ∈ X := fun a ha => low ((ord_mem _ _).mpr ha)
  have same := (same_measure h w.1 T.sub lowo (wit_sub1 w _) kX)
  have eL : Lev (Stg.imgV V X) d = Lev V d := same.2 d le_rfl
  -- the ordinals below e + 1 do not move
  have fix {Y : Set ZFSet.{u}} (t : Trans' Y) (s : Y ⊆ X) : Y ⊆ Lev V d := fun y hy => by
    rw [← eL, h.lev]; exact ⟨y, s hy, Stg.mos_fix t s y hy⟩
  have tO (e : Ordinal.{u}) : Trans' (Bnd.Od e) := by
    rintro _ ⟨a, ha, rfl⟩ z hz
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact ⟨b, hb.trans ha, rfl⟩
  have ed : e < d := by
    refine (ord_mem _ _).mp (fix (tO (Order.succ e)) ?_ ⟨e, Order.lt_succ e, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, k⟩ := F2 _ ⟨a, ha, rfl⟩
    obtain ⟨y, hy, k'⟩ := w.wit (Q := fun S x => S.Vl (x 0) (x 1) (x 2)) (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![F, b.toZFSet]
      (Fin.forall_fin_two.mpr ⟨xX, lowo b hb⟩) ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans ((le_max_left _ _).trans_lt l2)), vlZ.mpr k⟩
    have k' : ZFSet.pair b.toZFSet y ∈ F := vlZ.mp k'
    rw [F1 _ _ _ k k']; exact hy
  have κd : κ < d := by
    refine (ord_mem _ _).mp (fix (tO (Order.succ κ)) ?_ ⟨κ, Order.lt_succ κ, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    rcases (Order.lt_succ_iff.mp ha).eq_or_lt with rfl | l
    · exact kX
    · exact lowo a l
  refine ⟨d, ed, κd, ?_, om⟩
  -- κ is mapped onto L_d[V] in L[V]
  let i : X ≃ Lev V d := Equiv.ofBijective (fun x => ⟨Stg.mos X x.1, by rw [← eL, h.lev]; exact ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun x y k => Subtype.ext (h.inj _ x.2 _ y.2 (congrArg Subtype.val k)), fun z => by
      obtain ⟨x, hx, k⟩ := (h.lev z.1).mp (by rw [eL]; exact z.2); exact ⟨⟨x, hx⟩, Subtype.ext k⟩⟩
  have imem (x y : X) : x.1 ∈ y.1 ↔ (i x).1 ∈ (i y).1 := (h.mem _ x.2 _ y.2).symm
  have ibig (x : X) : x.1 ∈ V ↔ (i x).1 ∈ V := (h.big _ x.2).symm.trans (same.1 _ (by rw [eL]; exact (i x).2))
  refine Bnd.onto_iff.mp ((Bnd.onto_col T.sub hc om.limit κd (i ⟨F, xX⟩) fun y hy => ?_).mono (Bnd.od_lev V d))
  obtain ⟨sX, E⟩ := El
  let y0 := i.symm ⟨y, hy⟩
  have ey : i y0 = ⟨y, hy⟩ := i.apply_symm_apply _
  obtain ⟨q, hq, hy0, φ, k⟩ := y0.2
  have eq : (i ⟨q.1, low hq⟩).1 = q.1 := Stg.mos_fix (lev_transitive κ) low _ hq
  refine ⟨i ⟨q.1, low hq⟩, by rw [eq]; exact hq, hy, φ, fun z => ?_⟩
  have tr := tr_equiv (E := fun a b : X => a.1 ∈ b.1) (P := fun a : X => a.1 ∈ V) (E' := fun a b : Lev V d => a.1 ∈ b.1) (P' := fun a : Lev V d => a.1 ∈ V) i imem ibig
  have h1 := (tr _ φ (Fin.snoc ![⟨F, xX⟩, ⟨q.1, low hq⟩] (i.symm z))).symm
  have e1 : i ∘ (Fin.snoc ![⟨F, xX⟩, ⟨q.1, low hq⟩] (i.symm z) : Fin 3 → X) = Fin.snoc ![i ⟨F, xX⟩, i ⟨q.1, low hq⟩] z := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · fin_cases j <;> rfl
  refine (iff_of_eq (congrArg (In' V (Lev V d) φ) e1.symm)).trans (h1.trans ((E _ φ _).trans ?_))
  have e2 : (fun j => (⟨((Fin.snoc ![⟨F, xX⟩, ⟨q.1, low hq⟩] (i.symm z) : Fin 3 → X) j).1, sX ((Fin.snoc ![⟨F, xX⟩, ⟨q.1, low hq⟩] (i.symm z) : Fin 3 → X) j).2⟩ : Lev V δ)) =
      (Fin.snoc ![x, q] ⟨(i.symm z).1, sX (i.symm z).2⟩ : Fin 3 → Lev V δ) := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · fin_cases j <;> rfl
  rw [e2, k]
  constructor
  · intro e
    have : i.symm z = y0 := Subtype.ext (congrArg (fun t : Lev V δ => t.1) e)
    rw [← ey, ← this, Equiv.apply_symm_apply]
  · rintro rfl; rfl

end LogicUnity.CrossRepo.MainCoitPart.Low

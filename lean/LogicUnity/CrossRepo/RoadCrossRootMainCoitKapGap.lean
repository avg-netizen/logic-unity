import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapMark

/-!
# No measure between two critical points

Two structures (L_δ[V], ∈, V), (L_δ'[V'], ∈, V') with one normal measure on κ and γ, κ < γ.

`no_gap`: θ is regular, uncountable and above 2^γ, the iterates along θ are well-founded, and the two maps of the ordinals into them have more than κ common images. **Then γ is not
below κ₁, the image of κ in the first ultrapower of (L_δ[V], ∈, V).** (The version for levels of Jech, Set Theory, Lemma 19.19.)

Proof: let γ < κ₁. By `mark` there is a subset y of κ in L_δ[V] such that γ is the least element above κ of the image ŷ of y in the θ-th iterate. Since there are many common images, ŷ is also the
image of a set y' of the second structure (`common_num`, `cst_low`). In the θ-th iterate of the second structure γ is the point of index 0. A shift of the indices moves the point of index 0 to a
later one, and moves neither κ nor ŷ. So there are two least elements of ŷ above κ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section One
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- Isomorphic index orders give the same elements of the levels. -/
theorem col_iso {I J : Type u} [LinearOrder I] [LinearOrder J] (r : I ≃o J) [WellFoundedLT (OI hE H I)] [WellFoundedLT (OI hE H J)] (x : SIter hE H I) :
    ((col hE H J).e (SIter.map hE H r.strictMono x)).1 = ((col hE H I).e x).1 := by
  obtain ⟨i, hi⟩ := iso_of_surj hE H r.strictMono r.surjective
  have e3 := iso_id (((col hE H I).symm.trans i).trans (col hE H J)) ((col hE H I).e x)
  have e4 : (((col hE H I).symm.trans i).trans (col hE H J)).e ((col hE H I).e x) = (col hE H J).e (SIter.map hE H r.strictMono x) := by
    change (col hE H _).e (i.e ((col hE H I).e.symm ((col hE H I).e _))) = _
    rw [Equiv.symm_apply_apply, hi]
  exact (congrArg Subtype.val e4).symm.trans e3

/-- Bounded statements on constants. -/
theorem cst_bd {I : Type u} [LinearOrder I] {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → Lev V (typeLT A)) :
    Q (siterS hE H I) (fun i => SIter.cst hE H I (x i)) ↔ Q (ZV V) fun i => (x i).1 := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, e]; exact cst_sat hE H φ x

/-- Along the empty order each element is a constant. -/
theorem cst_onto (I : Type u) [LinearOrder I] [IsEmpty I] (q : SIter hE H I) : ∃ x, SIter.cst hE H I x = q := by
  obtain ⟨F, rfl⟩ := exists_cl hE H q
  have hx : F.1 isEmptyElim ∈ Lev V (typeLT A) := by obtain ⟨n, f, a, hf, e⟩ := F.2; rw [e]; exact hf.into _
  exact ⟨⟨_, hx⟩, (cl_eq hE H).mpr (ae_of_forall _ fun s => congrArg F.1 (Subsingleton.elim _ s))⟩

section Min
variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

theorem min_empty {a : W} (h : IsMin a) : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩

/-- The first critical point is κ. -/
theorem kp_min {a : W} (h : IsMin a) : kp hE H a = place c := by
  have := min_empty h
  have e := col_empty hE H (Iio a) (kapL c V hE)
  rw [show SIter.cst hE H (Iio a) (kapL c V hE) = SIter.kap hE H _ from rfl, col_k] at e
  exact Ordinal.toZFSet_injective e

/-- The elements of the first stage are the elements of L_δ[V]. -/
theorem pi_min {a b : W} (h : IsMin a) (ab : a ≤ b) (y : Lev (vv hE H a) (dl hE H a)) :
    ∃ x : Lev V (typeLT A), x.1 = y.1 ∧ (pi hE H ab y).1 = ((col hE H (Iio b)).e (SIter.cst hE H _ x)).1 := by
  have := min_empty h
  obtain ⟨q, rfl⟩ := exists_col hE H y
  obtain ⟨x, rfl⟩ := cst_onto hE H (Iio a) q
  exact ⟨x, (col_empty hE H _ x).symm, by rw [pi_col]; rfl⟩
end Min

variable {θ : Cardinal.{u}} [WellFoundedLT (OI hE H (Stage θ))] (r : θ.IsRegular) (h : ℵ₀ < θ) (pw : 2 ^ #(Iio c) < θ)

/-- All initial parts of θ ∪ {⊤} give well-founded iterates. -/
theorem wf_w (b : WithTop (Stage θ)) : WellFoundedLT (OI hE H (Iio b)) := wf_emb hE H ((tpI (Stage θ)).symm.strictMono.comp (incl_mono (le_top : b ≤ ⊤)))

include r h pw in
/-- **The image of a part of κ**, given by the hierarchy. -/
theorem cst_low (a : A) (y : Lev V (typeLT A)) (hy : ∀ z, z ∈ y.1 ↔ ∃ o < place c, o ∈ T (low (place c) V) (place a) ∧ o.toZFSet = z) (o : Ordinal.{u}) :
    o.toZFSet ∈ ((col hE H (Stage θ)).e (SIter.cst hE H (Stage θ) y)).1 ↔ o < θ.ord ∧ o ∈ T (clubs θ) (jo hE H θ a) := by
  let hδ := hE.limC (pos_type c)
  let m := ((normalAt_iff hE).mp H).2
  let L := innerShort hδ m
  have small := (small_two hE H).trans_lt pw
  -- for ordinals of the iterate
  have key (q : OI hE H (Stage θ)) : (place q).toZFSet ∈ ((col hE H (Stage θ)).e (SIter.cst hE H (Stage θ) y)).1 ↔ place q < θ.ord ∧ place q ∈ T (clubs θ) (jo hE H θ a) := by
    rw [← col_ord hE H (Stage θ) q]
    refine ((col hE H (Stage θ)).mem _ _).symm.trans ?_
    have e1 : place q < θ.ord ↔ (inner hδ m).ae {s : Stage θ → Iio c | L.nm q s < c} := by
      refine (iff_of_eq (congrArg (place q < ·) (jo_kappa hE H r h pw).symm)).trans ?_
      refine (place_lt.trans (L.lt_iff q (jc hδ m _ c))).trans ⟨fun k => ?_, fun k => ?_⟩
      · exact AE.mono (AE.inter k (jc_nm hδ m _ c)) fun s hs => (show L.nm q s < _ from hs.1).trans_eq hs.2
      · exact AE.mono (AE.inter k (jc_nm hδ m _ c)) fun s hs => (show L.nm q s < _ from hs.1).trans_eq (show c = _ from hs.2.symm)
    have e2 : place q ∈ T (clubs θ) (jo hE H θ a) ↔ (inner hδ m).ae {s : Stage θ → Iio c | place (L.nm q s) ∈ T (low (place c) V) (place a)} := by
      refine (MainCoitPart.iter_mem hδ m r h small q (jc hδ m _ a)).symm.trans ?_
      have k (s : Stage θ → Iio c) (hs : L.nm (jc hδ m _ a) s = a) : L.C (L.nm q s) (L.nm (jc hδ m _ a) s) ↔ place (L.nm q s) ∈ T (low (place c) V) (place a) := by
        rw [hs]; change _ ∈ T (lift c (low (place c) V)) _ ↔ _; rw [lift_low]
      exact ⟨fun u => AE.mono (AE.inter u (jc_nm hδ m _ a)) fun s hs => (k s hs.2).mp hs.1, fun u => AE.mono (AE.inter u (jc_nm hδ m _ a)) fun s hs => (k s hs.2).mpr hs.1⟩
    rw [e1, e2]
    change (inner hδ m).ae {s : Stage θ → Iio c | (place (L.nm q s)).toZFSet ∈ y.1} ↔ _
    constructor
    · intro u
      have k (s : Stage θ → Iio c) (hs : (place (L.nm q s)).toZFSet ∈ y.1) : L.nm q s < c ∧ place (L.nm q s) ∈ T (low (place c) V) (place a) := by
        obtain ⟨o, h1, h2, e⟩ := (hy _).mp hs
        obtain rfl := Ordinal.toZFSet_injective e
        exact ⟨place_lt.mp h1, h2⟩
      exact ⟨AE.mono u fun s hs => (k s hs).1, AE.mono u fun s hs => (k s hs).2⟩
    · rintro ⟨u, u'⟩
      exact AE.mono (AE.inter u u') fun s hs => (hy _).mpr ⟨_, place_lt.mpr hs.1, hs.2, rfl⟩
  constructor
  · intro ho
    obtain ⟨q, rfl⟩ := place_onto (A := OI hE H (Stage θ)) ((ord_mem _ _).mp (lev_transitive _ _ ((col hE H (Stage θ)).e _).2 _ ho))
    exact (key q).mp ho
  · rintro ⟨h1, h2⟩
    have : θ.ord < typeLT (OI hE H (Stage θ)) := (jo_kappa hE H r h pw).symm.trans_lt (typein_lt_type _ _)
    obtain ⟨q, rfl⟩ := place_onto (A := OI hE H (Stage θ)) (h1.trans this)
    exact (key q).mpr ⟨h1, h2⟩

include hE H in
/-- Each part of κ in L_δ[V] comes from the hierarchy. -/
theorem sub_num {y : ZFSet.{u}} (sub : y ⊆ (place c).toZFSet) (hy : y ∈ Lev V (typeLT A)) : ∃ a : A, ∀ o < place c, o ∈ T (low (place c) V) (place a) ↔ o.toZFSet ∈ y := by
  let X : Set Ordinal.{u} := {o | o.toZFSet ∈ y}
  have eX : os (place c) X = y := os_self sub fun o _ => Iff.rfl
  have Xs : X ⊆ Iio (place c) := fun o ho => Ordinal.toZFSet_mem_toZFSet_iff.mp (sub ho)
  obtain ⟨b, hb, eb⟩ := (same_sets (N := low (place c) V) hE X).mpr ⟨place c, typein_lt_type _ c, Xs, by rw [eX, lev_low H.sub]; exact hy⟩
  obtain ⟨a, rfl⟩ := place_onto (A := A) hb
  exact ⟨a, fun o _ => by rw [eb]; exact Iff.rfl⟩

include hE H in
/-- Each part of κ from the hierarchy is in L_δ[V]. -/
theorem num_sub (a : A) : os (place c) (T (low (place c) V) (place a)) ∈ Lev V (typeLT A) := by
  obtain ⟨b, hb, s, k⟩ := (same_sets (N := low (place c) V) hE (T (low (place c) V) (place a))).mp ⟨place a, typein_lt_type _ a, rfl⟩
  rw [lev_low H.sub] at k
  have k2 := lev_inter (V := V) hE c k (lev_kap (c := c) (V := V) hE)
  have : os b (T (low (place c) V) (place a)) ∩ (place c).toZFSet = os (place c) (T (low (place c) V) (place a)) := by
    ext z
    rw [ZFSet.mem_inter, Rel.mem_os, Rel.mem_os]
    constructor
    · rintro ⟨⟨a, -, h2, rfl⟩, h3⟩; exact ⟨a, Ordinal.toZFSet_mem_toZFSet_iff.mp h3, h2, rfl⟩
    · rintro ⟨a, h1, h2, rfl⟩; exact ⟨⟨a, s h2, h2, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1⟩
  rwa [this] at k2
end One

/-- **Common images give all subsets of κ.** -/
theorem common_num {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {N : Set (Set Ordinal.{u})} {B : Type u} [LinearOrder B] [WellFoundedLT B] {N' M : Set (Set Ordinal.{u})}
    {j : A → Ordinal.{u}} {j' : B → Ordinal.{u}} (hj : Into N M j) (hj' : Into N' M j') (l : Loc (place c) N) (inf : ℵ₀ ≤ #(Iio c)) (κB : place c ≤ typeLT B)
    (low : ∀ a, place a < place c → j a = place a) (low' : ∀ b, place b < place c → j' b = place b) (hc : #(Iio c) < #(cmn j j')) (a : A) :
    ∃ z ∈ cmn j j', ∀ o < place c, o ∈ T N (place z) ↔ o ∈ T N (place a) := by
  have κA : place c ≤ typeLT A := (typein_lt_type _ c).le
  have hκ (a : A) (h : place a < place c) : a ∈ cmn j j' := by
    obtain ⟨b, hb⟩ := place_onto (A := B) (h.trans_le κB)
    exact ⟨b, by rw [low a h, low' b (hb.trans_lt h), hb]⟩
  obtain ⟨o, ho, ko⟩ := small_number c inf l a
  have big : (Order.succ #(Iio c)).ord ≤ typeLT (cmn j j') := by rw [ord_le, card_type]; exact Order.succ_le_of_lt hc
  obtain ⟨z, rfl⟩ := place_onto (ho.trans_le big)
  refine ⟨z.1, z.2, fun o ho => ?_⟩
  rw [← ko o ho, ← collapse_self (cmn_sk hj hj') hκ κA l z, cs_low hκ κA z o ho]

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (pw : 2 ^ #(Iio c) < θ) (pw' : 2 ^ #(Iio c') < θ)

theorem exists_shift (h : ℵ₀ < θ) : ∃ (i₀ : Stage θ) (σ : Stage θ → Stage θ), IsMin i₀ ∧ StrictMono σ ∧ i₀ < σ i₀ := by
  have ls := isSuccLimit_ord h.le
  have up (i : Stage θ) : ∃ i' : Stage θ, place i' = Order.succ (place i) := pl_onto (ls.succ_lt (pl_lt i))
  choose σ hσ using up
  obtain ⟨i₀, h0⟩ := pl_onto (θ := θ) (o := 0) ls.bot_lt
  refine ⟨i₀, σ, fun i _ => not_lt.mp fun k => ?_, fun i i' k => place_lt.mp ?_, place_lt.mp ?_⟩
  · have := place_lt.mpr k; rw [h0] at this; exact absurd this not_lt_zero
  · rw [hσ, hσ]; exact Order.succ_lt_succ (place_lt.mpr k)
  · rw [hσ]; exact Order.lt_succ _

include r h pw pw' in
/-- **No measure between κ and κ₁.** -/
theorem no_gap [WellFoundedLT (OI hE H (Stage θ))] [WellFoundedLT (OI hE' H' (Stage θ))] (lt : place c < place c') (hc : #(Iio c) < #(cmn (jo hE H θ) (jo hE' H' θ)))
    [∀ a : WithTop (Stage θ), WellFoundedLT (OI hE H (Iio a))] {a s : WithTop (Stage θ)} (mn : IsMin a) (as : a ⋖ s) : ¬ place c' < kp hE H s := by
  intro gap
  have wf' := wf_w hE' H' (θ := θ)
  obtain ⟨y, sub, h1, h2⟩ := mark hE H as (le_top : s ≤ ⊤) (by rw [kp_min hE H mn]; exact lt) gap
  obtain ⟨x, ex, hx⟩ := pi_min hE H mn (as.le.trans le_top) y
  rw [kp_min hE H mn] at sub h2
  rw [← ex] at sub
  have e0 := col_iso hE H (tpI (Stage θ)) (SIter.cst hE H (Stage θ) x)
  rw [map_cst] at e0
  rw [hx, e0] at h1 h2
  -- a number for x that is a common image
  obtain ⟨a₀, h3⟩ := sub_num hE H sub x.2
  obtain ⟨z, ⟨b, hb⟩, h4⟩ := common_num (jo_into hE H r h pw) (jo_into hE' H' r h pw') (low_loc (place c) V) (kap_inf hE H) (lt.le.trans (typein_lt_type _ c').le)
    (jo_low hE H) (fun b hb => jo_low hE' H' b (hb.trans lt)) hc a₀
  have im1 (o : Ordinal.{u}) := cst_low hE H r h pw z x (fun z' => by
    constructor
    · intro hz
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (sub hz)
      exact ⟨o, ho, (h4 o ho).mpr ((h3 o ho).mpr hz), rfl⟩
    · rintro ⟨o, ho, k, rfl⟩; exact (h3 o ho).mp ((h4 o ho).mp k)) o
  let x' : Lev V' (typeLT B) := ⟨_, num_sub hE' H' b⟩
  have im2 (o : Ordinal.{u}) := cst_low hE' H' r h pw' b x' (fun z' => Rel.mem_os) o
  rw [hb] at im2
  have im (o : Ordinal.{u}) := (im2 o).trans (im1 o).symm
  -- the shift of the indices in the second iterate
  obtain ⟨i₀, σ, m0, hσ, up⟩ := exists_shift h
  have m1 : IsMin (i₀ : WithTop (Stage θ)) := fun i hi => by
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp (hi.trans_lt (WithTop.coe_lt_top i₀)).ne
    exact WithTop.coe_le_coe.mpr (m0 (WithTop.coe_le_coe.mp hi))
  have p0 : ((col hE' H' (Stage θ)).e (SIter.pt hE' H' i₀)).1 = (place c').toZFSet := by
    exact ((col_iso hE' H' (tpI (Stage θ)) (SIter.pt hE' H' i₀)).symm.trans (pt_col hE' H' (WithTop.coe_lt_top i₀))).trans (congrArg _ (kp_min hE' H' m1))
  let k : Lev V' (typeLT B) := ⟨(place c).toZFSet, (ord_mem _ _).mpr (lt.trans (typein_lt_type _ c'))⟩
  obtain ⟨b₀, hb₀⟩ := place_onto (A := B) (lt.trans (typein_lt_type _ c'))
  have pk : ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ k)).1 = (place c).toZFSet := by
    have e : k = ⟨(place b₀).toZFSet, (ord_mem _ _).mpr (typein_lt_type _ b₀)⟩ := Subtype.ext (congrArg Ordinal.toZFSet hb₀.symm)
    rw [e, col_cst hE' H' (Stage θ) b₀]
    exact congrArg _ ((jo_low hE' H' b₀ (hb₀.trans_lt lt)).trans hb₀)
  have bn : Bd.{u+1} 3 fun S x => Nx S (x 0) (x 1) (x 2) := bd_nx ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
  have nx : Nx (siterS hE' H' (Stage θ)) (SIter.cst hE' H' _ x') (SIter.cst hE' H' _ k) (SIter.pt hE' H' i₀) := by
    refine (iso_bd (col hE' H' (Stage θ)) bn ![SIter.cst hE' H' _ x', SIter.cst hE' H' _ k, SIter.pt hE' H' i₀]).mpr ?_
    change Nx _ ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ x')) ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ k)) ((col hE' H' (Stage θ)).e (SIter.pt hE' H' i₀))
    refine ⟨?_, fun v hv kv => ?_⟩
    · change ((col hE' H' (Stage θ)).e (SIter.pt hE' H' i₀)).1 ∈ ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ x')).1
      rw [p0]; exact (im _).mpr h1
    · have hv : v.1 ∈ ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ x')).1 := hv
      have kv : ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ k)).1 ∈ v.1 := kv
      -- v is an ordinal
      have vk : v.1 ∈ ((col hE' H' (Stage θ)).e (SIter.kap hE' H' _)).1 := by
        obtain ⟨p, rfl⟩ := (col hE' H' (Stage θ)).e.surjective v
        refine ((col hE' H' (Stage θ)).mem _ _).mp ?_
        have hv := ((col hE' H' (Stage θ)).mem p _).mpr hv
        exact (cst_bd hE' H' (n := 2) (Q := fun S x => ∀ t, S.E t (x 0) → S.E t (x 1)) (Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩))
          ![x', kapL c' V' hE']).mpr (fun t ht => by obtain ⟨o, h1, -, e⟩ := Rel.mem_os.mp ht; exact Ordinal.mem_toZFSet_iff.mpr ⟨o, h1, e⟩) p hv
      rw [col_kap] at vk
      obtain ⟨o, -, eo⟩ := Ordinal.mem_toZFSet_iff.mp vk
      rw [← eo] at hv kv
      rw [pk] at kv
      rcases (h2 o ((im o).mp hv) (Ordinal.toZFSet_mem_toZFSet_iff.mp kv)).eq_or_lt with e | l
      · exact .inl (Subtype.ext (by rw [p0, ← eo, e]))
      · exact .inr (by change ((col hE' H' (Stage θ)).e (SIter.pt hE' H' i₀)).1 ∈ v.1; rw [p0, ← eo]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have nx' := (map_bd hE' H' hσ bn ![SIter.cst hE' H' _ x', SIter.cst hE' H' _ k, SIter.pt hE' H' i₀]).mpr nx
  change Nx (siterS hE' H' (Stage θ)) (SIter.cst hE' H' _ x') (SIter.cst hE' H' _ k) (SIter.pt hE' H' (σ i₀)) at nx'
  have lp := pt_lt hE' H' up
  have w := wf_set hE' H' (I := Stage θ)
  have kp0 : (siterS hE' H' (Stage θ)).E (SIter.cst hE' H' _ k) (SIter.pt hE' H' i₀) := by
    refine ((col hE' H' (Stage θ)).mem _ _).mpr ?_
    change ((col hE' H' (Stage θ)).e (SIter.cst hE' H' _ k)).1 ∈ ((col hE' H' (Stage θ)).e (SIter.pt hE' H' i₀)).1
    rw [pk, p0]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
  rcases nx'.2 _ nx.1 kp0 with e | e
  · rw [e] at lp; exact w.asymmetric _ _ lp lp
  · exact w.asymmetric _ _ lp e

end Two
end Stg
end LogicUnity.CrossRepo.MainCoitPart

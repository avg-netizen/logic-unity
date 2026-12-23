import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeFix
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeDiag

/-!
# One measure for one κ

Two structures (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V') with ample δ, δ' and one normal measure each, on the same κ.

`unique_of_common`: θ is regular, uncountable and above 2^κ, the iterates along θ are well-founded, and more than κ ordinals below δ have an image in the first iterate that is also the
image of an ordinal in the second iterate. **Then both structures have the same subsets of κ, V and V' agree on them, and L_d[V] = L_d[V'] for d ≤ δ, δ'.**

`measure_unique`: the hypothesis on the common images holds if there is a regular cardinal δ₀ with θ < δ₀ ≤ δ, δ' and μ^κ < δ₀ for all μ < δ₀.
`measure_unique_explicit`: this is so if δ and δ' are at least (2^θ)⁺ with θ = (2^κ)⁺.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

theorem low_loc (κ : Ordinal.{u}) (V : Set ZFSet.{u}) : Loc κ (low κ V) := fun X Y h => by
  have : os κ X = os κ Y := by
    ext z; rw [Rel.mem_os, Rel.mem_os]
    exact exists_congr fun a => and_congr_right fun ha => and_congr_left fun _ => h a ha
  change _ ∈ V ↔ _ ∈ V; rw [this]

/-- The set of the ordinals of a part of κ. -/
theorem os_self {κ : Ordinal.{u}} {y : ZFSet.{u}} (h : y ⊆ κ.toZFSet) {X : Set Ordinal.{u}} (hX : ∀ o < κ, o ∈ X ↔ o.toZFSet ∈ y) : os κ X = y := by
  ext z; rw [Rel.mem_os]
  constructor
  · rintro ⟨a, h1, h2, rfl⟩; exact (hX a h1).mp h2
  · intro hz
    obtain ⟨a, h1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h hz)
    exact ⟨a, h1, (hX a h1).mpr hz, rfl⟩

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

include hE H in
theorem kap_inf : ℵ₀ ≤ #(Iio c) := by
  have pos : ∃ a : A, a < c := by
    by_contra no
    push Not at no
    have e : (place c).toZFSet = ∅ := (ZFSet.eq_empty _).mpr fun z hz => by
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨a, rfl⟩ := place_onto (A := A) (ho.trans (typein_lt_type _ c))
      exact absurd (place_lt.mp ho) (not_lt.mpr (no a))
    rcases H.ultra _ (lev_kap (c := c) (V := V) hE) (fun _ h => h) with h | h
    · exact H.empty (e ▸ h)
    · refine H.empty ((congrArg (· ∈ V) ((ZFSet.eq_empty _).mpr fun z hz => ?_)).mp h)
      exact (ZFSet.mem_sdiff.mp hz).2 (ZFSet.mem_sdiff.mp hz).1
  have up (a : Iio c) : ∃ b, a < b := by
    by_contra no
    push Not at no
    refine H.empty ((congrArg (· ∈ V) ((ZFSet.eq_empty _).mpr fun z hz => ?_)).mp (H.tail (place a.1) (place_lt.mpr a.2)))
    obtain ⟨h1, h2⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
    obtain ⟨b, rfl⟩ := place_onto (A := A) (ho.trans (typein_lt_type _ c))
    exact absurd (place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h2)) (not_lt.mpr (no ⟨b, place_lt.mp ho⟩))
  have : Nonempty (Iio c) := ⟨⟨_, pos.choose_spec⟩⟩
  have : NoMaxOrder (Iio c) := ⟨up⟩
  exact Cardinal.infinite_iff.mp inferInstance

include hE H hE' H' in
/-- From the agreement of the hierarchies below κ⁺ to the subsets of κ. -/
theorem sets_of_number (ec : place c = place c') (hB : (Order.succ #(Iio c)).ord ≤ typeLT B)
    (ag : ∀ o < (Order.succ #(Iio c)).ord, T (low (place c) V) o = T (low (place c') V') o ∧ (T (low (place c) V) o ∈ low (place c) V ↔ T (low (place c') V') o ∈ low (place c') V'))
    (y : ZFSet.{u}) (sub : y ⊆ (place c).toZFSet) (hy : y ∈ Lev V (typeLT A)) : y ∈ Lev V' (typeLT B) ∧ (y ∈ V ↔ y ∈ V') := by
  let X : Set Ordinal.{u} := {o | o.toZFSet ∈ y}
  have eX : os (place c) X = y := os_self sub fun o _ => Iff.rfl
  have Xs : X ⊆ Iio (place c) := fun o ho => Ordinal.toZFSet_mem_toZFSet_iff.mp (sub ho)
  obtain ⟨b, hb, eb⟩ := (same_sets (N := low (place c) V) hE X).mpr ⟨place c, typein_lt_type _ c, Xs, by rw [eX, lev_low H.sub]; exact hy⟩
  obtain ⟨a, rfl⟩ := place_onto (A := A) hb
  obtain ⟨o, ho, ko⟩ := small_number c (kap_inf hE H) (low_loc (place c) V) a
  obtain ⟨e1, e2⟩ := ag o ho
  have low1 (x) (hx : x < place c) : x ∈ T (low (place c) V) o ↔ x.toZFSet ∈ y := by rw [ko x hx, eb]; exact Iff.rfl
  have low2 (x) (hx : x < place c') : x ∈ T (low (place c') V') o ↔ x.toZFSet ∈ y := by rw [← e1]; exact low1 x (by rwa [ec])
  have m1 : os (place c) (T (low (place c) V) o) = y := os_self sub low1
  have m2 : os (place c') (T (low (place c') V') o) = y := os_self (ec ▸ sub) low2
  constructor
  · obtain ⟨b, hb, s, k⟩ := (same_sets (N := low (place c') V') hE' _).mp ⟨o, ho.trans_le hB, rfl⟩
    rw [lev_low H'.sub] at k
    have k2 := lev_inter (V := V') hE' c' k (lev_kap (c := c') (V := V') hE')
    have : os b (T (low (place c') V') o) ∩ (place c').toZFSet = y := by
      rw [← m2]; ext z
      rw [ZFSet.mem_inter, Rel.mem_os, Rel.mem_os]
      constructor
      · rintro ⟨⟨a, -, h2, rfl⟩, h3⟩; exact ⟨a, Ordinal.toZFSet_mem_toZFSet_iff.mp h3, h2, rfl⟩
      · rintro ⟨a, h1, h2, rfl⟩; exact ⟨⟨a, s h2, h2, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1⟩
    rwa [this] at k2
  · change os _ _ ∈ V ↔ os _ _ ∈ V' at e2
    rwa [m1, m2] at e2

/-- The conclusion: the same subsets of κ, the same large sets, and the same levels. -/
def Same (κ : Ordinal.{u}) (V V' : Set ZFSet.{u}) (δ δ' : Ordinal.{u}) : Prop :=
  (∀ y, y ⊆ κ.toZFSet → (y ∈ Lev V δ ↔ y ∈ Lev V' δ')) ∧ (∀ y ∈ Lev V δ, y ∈ V ↔ y ∈ V') ∧ ∀ d ≤ δ, d ≤ δ' → Lev V d = Lev V' d

theorem type_cmn {j : A → Ordinal.{u}} {j' : B → Ordinal.{u}} (hj : StrictMono j) (hj' : StrictMono j') : typeLT (cmn j j') ≤ typeLT B := by
  choose f hf using fun z : cmn j j' => z.2
  have : StrictMono f := fun a b h => hj'.lt_iff_lt.mp (by rw [hf, hf]; exact hj h)
  exact type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono f this).ltEmbedding⟩

include hE H hE' H' in
/-- **The general form.** -/
theorem same_of_into (ec : place c = place c') {M : Set (Set Ordinal.{u})} {j : A → Ordinal.{u}} {j' : B → Ordinal.{u}}
    (hj : Into (low (place c) V) M j) (hj' : Into (low (place c') V') M j')
    (fx : ∀ a, place a < place c → j a = place a) (fx' : ∀ b, place b < place c' → j' b = place b) (hc : #(Iio c) < #(cmn j j')) : Same (place c) V V' (typeLT A) (typeLT B) := by
  have κA : place c ≤ typeLT A := (typein_lt_type _ c).le
  have κB : place c' ≤ typeLT B := (typein_lt_type _ c').le
  have big : (Order.succ #(Iio c)).ord ≤ typeLT (cmn j j') := by rw [ord_le, card_type]; exact Order.succ_le_of_lt hc
  have sB := big.trans (type_cmn hj.mono hj'.mono)
  have sA : (Order.succ #(Iio c)).ord ≤ typeLT A := big.trans (type_le_iff'.mpr ⟨(Subrel.relEmbedding (· < ·) (cmn j j'))⟩)
  have ag (o) (ho : o < (Order.succ #(Iio c)).ord) := two_maps hj hj' (low_loc (place c) V) (ec ▸ low_loc (place c') V') κA (ec ▸ κB) fx (ec ▸ fx') (ho.trans_le big)
  have cc : #(Iio c) = #(Iio c') := by
    have e1 : #(Iio c) = (place c).card := by rw [place, card_typein]; rfl
    have e2 : #(Iio c') = (place c').card := by rw [place, card_typein]; rfl
    rw [e1, e2, ec]
  have s1 := sets_of_number hE H hE' H' ec sB ag
  have s2 := sets_of_number hE' H' hE H ec.symm (cc ▸ sA) (cc ▸ fun o ho => ⟨(ag o ho).1.symm, (ag o ho).2.symm⟩)
  have pr (y) (hy : y ∈ Lev V (typeLT A)) : y ∈ V ↔ y ∈ V' := by
    by_cases sub : y ⊆ (place c).toZFSet
    · exact (s1 y sub hy).2
    · exact ⟨fun h => absurd (H.sub y h) sub, fun h => absurd (ec ▸ H'.sub y h) sub⟩
  exact ⟨fun y sub => ⟨fun h => (s1 y sub h).1, fun h => (s2 y (ec ▸ sub) h).1⟩, pr, fun d h1 h2 => lev_common (fun y h _ => pr y h) d h1 h2⟩

end Two

/-! ### The two iterates -/

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- The map of the ordinals below δ into the iterate along θ. -/
noncomputable def jo (θ : Cardinal.{u}) [WellFoundedLT (OI hE H (Stage θ))] (a : A) : Ordinal.{u} :=
  jp (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 θ a

theorem small_two : (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).size ≤ 2 ^ #(Iio c) := by
  have inf := kap_inf hE H
  refine (inner_size_le _ _).trans ?_
  have cell (n : ℕ) : #((Fin n → Iio c) → Iio c) ≤ 2 ^ #(Iio c) := by
    rw [← power_def, ← power_self_eq inf]
    exact power_le_power_left (aleph0_pos.trans_le inf).ne' ((Measured.tuples_small _ n).trans (max_le inf le_rfl))
  rw [mk_sigma]
  refine (sum_le_sum _ _ cell).trans ?_
  rw [sum_const]
  simp only [mk_nat, lift_aleph0, Cardinal.lift_uzero]
  exact (mul_le_max _ _).trans (max_le (max_le (inf.trans (cantor _).le) le_rfl) (inf.trans (cantor _).le))

variable {θ : Cardinal.{u}} [WellFoundedLT (OI hE H (Stage θ))] (r : θ.IsRegular) (h : ℵ₀ < θ) (pw : 2 ^ #(Iio c) < θ)

include r h pw in
theorem jo_into : Into (low (place c) V) (clubs θ) (jo hE H θ) := by
  have := jp_into (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 r h ((small_two hE H).trans_lt pw)
  rw [lift_low] at this; exact this

omit [WellFoundedLT (OI hE H (Stage θ))] in
/-- An iterate along a part of J is a part of the iterate along J. -/
theorem wf_emb {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) [WellFoundedLT (OI hE H J)] : WellFoundedLT (OI hE H I) := by
  refine wf_ord hE H I (Subrelation.wf (fun {x y} k => ?_) (InvImage.wf (SIter.map hE H hσ) (wf_set hE H (I := J))))
  exact (map_mem hE H hσ x y).mpr k

omit [WellFoundedLT (OI hE H (Stage θ))] in
/-- Along the empty order nothing happens. -/
theorem col_empty (I : Type u) [LinearOrder I] [IsEmpty I] [WellFoundedLT (OI hE H I)] (x : Lev V (typeLT A)) : ((col hE H I).e (SIter.cst hE H I x)).1 = x.1 := by
  have bij : Function.Bijective (SIter.cst hE H I) := by
    constructor
    · intro x y e
      obtain ⟨s, hs⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne ((cl_eq hE H).mp e)
      exact Subtype.ext hs
    · intro q
      obtain ⟨F, rfl⟩ := exists_cl hE H q
      have hx : F.1 isEmptyElim ∈ Lev V (typeLT A) := by obtain ⟨n, f, a, hf, e⟩ := F.2; rw [e]; exact hf.into _
      exact ⟨⟨_, hx⟩, (cl_eq hE H).mpr (ae_of_forall _ fun s => congrArg F.1 (Subsingleton.elim _ s))⟩
  let i : Iso (levZ V (typeLT A)) (siterS hE H I) := ⟨Equiv.ofBijective _ bij, fun x y => (cst_mem hE H x y).symm, fun x => (cst_big hE H x).symm⟩
  exact iso_id (i.trans (col hE H I)) x

/-- Ordinals below κ are not moved. -/
theorem jo_low (a : A) (ha : place a < place c) : jo hE H θ a = place a := by
  let W := WithTop (Stage θ)
  have wf (b : W) : WellFoundedLT (OI hE H (Iio b)) := wf_emb hE H ((tpI (Stage θ)).symm.strictMono.comp (incl_mono (le_top : b ≤ ⊤)))
  obtain ⟨b, -, hb⟩ := (wellFounded_lt (α := W)).has_min univ ⟨⊤, trivial⟩
  have : IsEmpty (Iio b) := ⟨fun i => hb i.1 trivial i.2⟩
  let x : Lev V (typeLT A) := ⟨(place a).toZFSet, (ord_mem _ _).mpr (typein_lt_type _ a)⟩
  have e1 : ((col hE H (Iio b)).e (SIter.cst hE H (Iio b) x)).1 = (place a).toZFSet := col_empty hE H _ x
  have e2 := col_fix hE H (le_top : b ≤ ⊤) _ _ e1 ((cst_mem hE H x (kapL c V hE)).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha))
  -- from the index ⊤ to θ
  obtain ⟨i, hi⟩ := iso_of_surj hE H (tpI (Stage θ)).strictMono (tpI (Stage θ)).surjective
  have e3 := iso_id (((col hE H (Stage θ)).symm.trans i).trans (col hE H (Iio (⊤ : W)))) ((col hE H (Stage θ)).e (SIter.cst hE H (Stage θ) x))
  have e4 : (((col hE H (Stage θ)).symm.trans i).trans (col hE H (Iio (⊤ : W)))).e ((col hE H (Stage θ)).e (SIter.cst hE H (Stage θ) x)) =
      (col hE H (Iio (⊤ : W))).e (SIter.cst hE H _ x) := by
    change (col hE H _).e (i.e ((col hE H (Stage θ)).e.symm ((col hE H (Stage θ)).e _))) = _
    rw [Equiv.symm_apply_apply, hi]; rfl
  have e3 := (congrArg Subtype.val e4).symm.trans e3
  exact Ordinal.toZFSet_injective ((col_cst hE H (Stage θ) a).symm.trans (e3.symm.trans e2))

include r h pw in
theorem jo_kappa : jo hE H θ c = θ.ord := jp_kappa _ _ h ((small_two hE H).trans_lt pw)

end Iterates

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable (ec : place c = place c') {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (pw : 2 ^ #(Iio c) < θ)

theorem card_eq (ec : place c = place c') : #(Iio c) = #(Iio c') := by
  have e1 : #(Iio c) = (place c).card := by rw [place, card_typein]; rfl
  have e2 : #(Iio c') = (place c').card := by rw [place, card_typein]; rfl
  rw [e1, e2, ec]

include ec r h pw in
/-- **Uniqueness from common images.** κ is the same in both structures, θ is regular, uncountable and above 2^κ, and the iterates along θ are well-founded. Let j and j' be the maps of the
ordinals below δ and δ' into the ordinals of these iterates. If j(a) ∈ ran j' for more than κ many a < δ then both structures have the same subsets of κ, V and V' agree
on them, and L_d[V] = L_d[V'] for all d ≤ δ, δ'. -/
theorem unique_of_common [WellFoundedLT (OI hE H (Stage θ))] [WellFoundedLT (OI hE' H' (Stage θ))] (hc : #(Iio c) < #(cmn (jo hE H θ) (jo hE' H' θ))) :
    Same (place c) V V' (typeLT A) (typeLT B) :=
  same_of_into hE H hE' H' ec (jo_into hE H r h pw) (jo_into hE' H' r h (card_eq ec ▸ pw)) (jo_low hE H) (jo_low hE' H') hc

include ec r h pw in
/-- **Theorem (one measure for one κ).** δ₀ is a regular cardinal with θ < δ₀ ≤ δ, δ' and μ^κ < δ₀ for all cardinals μ < δ₀, and the iterates of length < θ are well-founded. -/
theorem measure_unique [∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))] [∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))] {δ₀ : Cardinal.{u}} (r₀ : δ₀.IsRegular) (hθ : θ < δ₀)
    (pw₀ : ∀ μ < δ₀, μ ^ #(Iio c) < δ₀) (hA : δ₀.ord ≤ typeLT A) (hB : δ₀.ord ≤ typeLT B) : Same (place c) V V' (typeLT A) (typeLT B) := by
  have w := wf_theta hE H r h
  have w' := wf_theta hE' H' r h
  have ecc := card_eq ec
  have inf := kap_inf hE H
  have inf' := kap_inf hE' H'
  refine unique_of_common hE H hE' H' ec r h pw ?_
  have k : Order.succ #(Iio c) < δ₀ := (Order.succ_le_of_lt (cantor _)).trans_lt (pw.trans hθ)
  refine ((Order.lt_succ _).trans k).trans_le (common_fixed inf r₀ k hA hB (jp_mono _ _) (jp_mono _ _) (fun a ha => jp_small _ _ inf h.le hθ pw₀ a ha)
    (fun a ha => jp_small _ _ inf' h.le hθ (ecc ▸ pw₀) a ha) (fun l h1 h2 => jp_fix _ _ inf l h1 h2) (fun l h1 h2 => jp_fix _ _ inf' l h1 (ecc ▸ h2)))

include ec in
/-- **Explicit bound.** θ = (2^κ)⁺, and δ, δ' are at least (2^θ)⁺. -/
theorem measure_unique_explicit (eθ : θ = Order.succ (2 ^ #(Iio c))) [∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))] [∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))]
    (hA : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT A) (hB : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT B) : Same (place c) V V' (typeLT A) (typeLT B) := by
  have inf := kap_inf hE H
  have i2 : ℵ₀ ≤ 2 ^ #(Iio c) := inf.trans (cantor _).le
  have pw : 2 ^ #(Iio c) < θ := eθ ▸ Order.lt_succ _
  have h : ℵ₀ < θ := i2.trans_lt pw
  refine measure_unique hE H hE' H' ec (eθ ▸ isRegular_succ i2) h pw (isRegular_succ (h.le.trans (cantor _).le)) ((cantor _).trans (Order.lt_succ _)) (fun μ hμ => ?_) hA hB
  refine Order.lt_succ_of_le ((power_le_power_right (Order.lt_succ_iff.mp hμ)).trans ?_)
  rw [← power_mul]
  exact power_le_power_left two_ne_zero ((mul_le_max _ _).trans (max_le (max_le le_rfl ((cantor _).trans pw).le) h.le))

include ec in
/-- If δ = δ' too, the two structures are the same. -/
theorem same_eq (ed : typeLT A = typeLT B) (s : Same (place c) V V' (typeLT A) (typeLT B)) : Lev V (typeLT A) = Lev V' (typeLT B) ∧ V ∩ Lev V (typeLT A) = V' ∩ Lev V' (typeLT B) := by
  have e : Lev V (typeLT A) = Lev V' (typeLT B) := by rw [s.2.2 _ le_rfl ed.le, ed]
  refine ⟨e, ?_⟩
  ext y; exact ⟨fun h => ⟨(s.2.1 y h.2).mp h.1, e ▸ h.2⟩, fun h => ⟨(s.2.1 y (e ▸ h.2)).mpr h.1, e ▸ h.2⟩⟩
end Main

end Stg
end LogicUnity.CrossRepo.MainCoitPart

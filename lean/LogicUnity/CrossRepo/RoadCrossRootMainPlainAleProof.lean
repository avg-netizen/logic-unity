import LogicUnity.CrossRepo.RoadCrossRootMainPlainAle
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldMain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleDiag

/-!
# The statements of `RoadCrossRootMainPlainAle` are theorems

`limit_iterates_exist`, `limit_iterates_wf`, `limit_ultrapower_level`, `closed_ultrapower_level`, `limit_ultrapower_theta`, `limit_compare_theta`, `limit_agree_club`, `succ_no_ultrapower`.

The library theorems are in `CoitAleStep` and `CoitAleTail`, for closed δ in `CoitCldMain`. `lsit`: the iterate of the library, in the plain language.
`compareTheta_of_limit`, `iterates_exist_of_limit`, `iterates_wf_of_limit`: the statements for all limits contain the earlier ones for δ = ω^(ω^a), a a limit.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto NormalAt clubZ ofZ IterOf IterData IsIter iter_unique)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Str (Iso)
open MainCoitPart.Dir.Ale.Stages (WfI)

set_option autoImplicit false

universe u v w

/-! ### The iterate of the library -/

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W]

/-- The iterate of the library along W, for a limit. -/
def lsit : Str.{u+1} := ⟨MainCoitPart.Dir.Ale.DIter hE H W, MainCoitPart.Dir.Ale.mem hE H W, MainCoitPart.Dir.Ale.big hE H W⟩

theorem lsit_iterate : IsIterate (S₀ := on (Lev V (typeLT A)) V) (MainCoitPart.Dir.Ale.kp V c) W (lsit hE H W) (MainCoitPart.Dir.Ale.cst hE H W) := by
  obtain ⟨i, hi⟩ := MainCoitPart.Dir.Ale.iso_of_surj hE H (I := W) (J := Iio (⊤ : WithTop W)) (σ := fun i => ⟨(i : WithTop W), WithTop.coe_lt_top i⟩)
    (fun _ _ k => WithTop.coe_lt_coe.mpr k) fun j => by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
      exact ⟨i, Subtype.ext hi⟩
  let D : System (on (Lev V (typeLT A)) V) (WithTop W) := ofD (MainCoitPart.Dir.Ale.iterD hE H (WithTop W))
  refine ⟨D, iter_of (MainCoitPart.Dir.Ale.iter_isIter hE H (WithTop W)), i.symm.e, iso_of (S := D.S ⊤) (T := lsit hE H W) i.symm, fun x => ?_⟩
  change i.e.symm _ = _
  rw [Equiv.symm_apply_eq, hi]
  rfl

theorem iterate_lsit [WellFoundedLT W] {N : Str.{u+1}} {j : Lev V (typeLT A) → N.M}
    (h : IsIterate (S₀ := on (Lev V (typeLT A)) V) (MainCoitPart.Dir.Ale.kp V c) W N j) :
    ∃ i : Iso (lib (lsit hE H W)) (lib N), ∀ x, i.e (MainCoitPart.Dir.Ale.cst hE H W x) = j x := by
  obtain ⟨i, hi, e⟩ := iterates_unique _ _ W _ _ _ _ (lsit_iterate hE H W) h
  obtain ⟨r, hr⟩ := iso_to hi
  exact ⟨r, fun x => (hr _).trans (e x)⟩

/-- The structures of an iteration. -/
theorem system_lsit [WellFoundedLT W] {D : System (on (Lev V (typeLT A)) V) W} (h : IsIteration (S₀ := on (Lev V (typeLT A)) V) (MainCoitPart.Dir.Ale.kp V c) D) (a : W) :
    ∃ i : Iso (lib (lsit hE H (Iio a))) (lib (D.S a)), i.e (MainCoitPart.Dir.Ale.cst hE H (Iio a) (MainCoitPart.Dir.Ale.kp V c)) = D.start a (MainCoitPart.Dir.Ale.kp V c) := by
  obtain ⟨k, u⟩ := iter_to h
  obtain ⟨e, -, e2, -⟩ := iter_unique (MainCoitPart.Dir.Ale.iter_isIter hE H W) u
  exact ⟨e a, e2 a _⟩
end Level

/-! ### The data for a limit δ -/

theorem dataL {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (hδ : Order.IsSuccLimit δ) (hκ : κ < δ) (h : NormalFor V κ δ) :
    ∃ c : δ.ToType, place c = κ ∧ typeLT δ.ToType = δ ∧ Order.IsSuccLimit (typeLT δ.ToType) ∧ NormalAt V (place c) (typeLT δ.ToType) := by
  have t : typeLT δ.ToType = δ := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := δ.ToType) (hκ.trans_eq t.symm)
  exact ⟨c, hc, t, by rw [t]; exact hδ, by rw [hc, t]; exact (normal_iff V κ _).mp h⟩

theorem kp_eqL {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hc : place c = κ)
    (K : Lev V (typeLT A)) (hK : K.1 = κ.toZFSet) : K = MainCoitPart.Dir.Ale.kp V c := Subtype.ext (hK.trans (by rw [← hc]; rfl))

theorem limit_iterates_exist : LimitIteratesExist.{u} := by
  intro κ δ V hδ hκ h
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ hκ h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∃ K : (on X V).M, K.1 = κ.toZFSet ∧
      ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate (S₀ := on X V) K W N j := by
    rintro _ rfl
    exact ⟨MainCoitPart.Dir.Ale.kp V c, by rw [← hc]; rfl, fun W _ => ⟨_, _, lsit_iterate hE H W⟩⟩
  exact key (L V δ) (by rw [L_eq, t])

/-- An iterate as an iterate of the library, with the image of κ. -/
theorem toLim {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} {c : δ.ToType} (hc : place c = κ) (t : typeLT δ.ToType = δ) (hE : Order.IsSuccLimit (typeLT δ.ToType))
    (H : NormalAt V (place c) (typeLT δ.ToType)) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) {W : Type u} [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}} {j : (lev V δ).M → N.M}
    (hN : IsIterate K W N j) : IterOf (S₀ := MainCoitPart.levS δ.ToType V) (MainCoitPart.Dir.Ale.kp V c) W (lib N) ∧
      ∃ i : Iso (lib (lsit hE H W)) (lib N), i.e (MainCoitPart.Dir.Ale.cst hE H W (MainCoitPart.Dir.Ale.kp V c)) = j K := by
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ j : (on X V).M → N.M, IsIterate (S₀ := on X V) K W N j →
      IterOf (S₀ := MainCoitPart.levS δ.ToType V) (MainCoitPart.Dir.Ale.kp V c) W (lib N) ∧
      ∃ i : Iso (lib (lsit hE H W)) (lib N), i.e (MainCoitPart.Dir.Ale.cst hE H W (MainCoitPart.Dir.Ale.kp V c)) = j K := by
    rintro _ rfl K hK j hN
    obtain rfl := kp_eqL hc K hK
    obtain ⟨i, hi⟩ := iterate_lsit hE H W hN
    exact ⟨iterOf_of hN, i, hi _⟩
  exact key (L V δ) (by rw [L_eq, t]) K hK j hN

theorem limit_iterates_wf : LimitIteratesWellFounded.{u} := by
  intro κ δ V hδ h K hK W _ _ N j hN
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) (all_levels κ V h δ)
  subst hc
  have := (toLim rfl t hE H K hK hN).1
  have q := MainCoitPart.Dir.Ale.wf_measure hE h.measure W (N := lib N)
  rw [ofZ_measure h] at q
  exact q this

theorem limit_ultrapower_level : LimitUltrapowerLevel.{u} := by
  intro κ δ V hδ h K hK W _ _ N j hN wf
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  obtain ⟨-, i, hi⟩ := toLim hc t hE H K hK hN
  obtain ⟨δ', κ', V', r, h1, h2, h3, -, h4, h5, h6, h7, f, f1, f2, f3⟩ := MainCoitPart.Dir.Ale.iterate_map hE H W (i.wf wf)
  have key : ∀ Y, Y = Lev V' δ' → ∃ i : N.M → (on Y V').M, IsIso i ∧ (i (j K)).1 = κ'.toZFSet := by
    rintro _ rfl
    let r' : Iso (lib (lsit hE H W)) (lib (on (Lev V' δ') V')) := ⟨r, h5, h6⟩
    refine ⟨(i.symm.trans r').e, iso_of (S := N) (T := on (Lev V' δ') V') _, ?_⟩
    change (r (i.e.symm (j K))).1 = _
    rw [← hi, Equiv.symm_apply_apply]
    exact h7
  refine ⟨κ', δ', V', h1, t ▸ h2, h3, (normal_iff _ _ _).mpr h4, fun q => ?_, key _ (L_eq V' δ')⟩
  refine MainCoitPart.Dir.Ale.length_add (t.trans (q.trans (by rw [hc]))) f1 (fun x hx => ⟨(f2 x hx).1, (f2 x hx).2.2⟩) f3 fun x y l hy => ?_
  have := (h5 _ _).mp (show MainCoitPart.Dir.Ale.mem hE H W (MainCoitPart.Dir.Ale.cst hE H W (MainCoitPart.Dir.od V (l.trans hy))) (MainCoitPart.Dir.Ale.cst hE H W (MainCoitPart.Dir.od V hy)) from
    MainCoitPart.ae_of_forall _ fun _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  rw [(f2 x (l.trans hy)).2.1, (f2 y hy).2.1] at this
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp this

theorem closed_ultrapower_level : ClosedUltrapowerLevel.{u} := by
  intro κ a δ V ha e h K hK W _ _ N j hN wf
  have cl : MainCoitPart.Closed δ := MainCoitPart.closed_opow.mpr ⟨a, ha, e⟩
  obtain ⟨c, hc, t, hE, H⟩ := dataL cl.isLimit (kap_of K hK) h
  obtain ⟨δ', κ', V', h1, h2, h3, h4, ⟨i⟩⟩ := MainCoitPart.Dir.Cld.level_closed (by rw [t]; exact cl) H W (toLim hc t hE H K hK hN).1 wf
  obtain ⟨a', ha', e'⟩ := MainCoitPart.closed_opow.mp h1
  have key : ∀ Y, Y = Lev V' δ' → ∃ i : N.M → (on Y V').M, IsIso i := by
    rintro _ rfl
    exact ⟨i.e, iso_of (S := N) (T := on (Lev V' δ') V') i⟩
  exact ⟨κ', a', δ', V', ha', e', t ▸ h2, h3, (normal_iff _ _ _).mpr h4, key _ (L_eq V' δ')⟩

theorem limit_ultrapower_theta : LimitUltrapowerTheta.{u} := by
  intro κ δ V θ hδ h r hθ l K hK N j hN wf
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  obtain ⟨δ', h1, h2, h3, h4, ⟨i⟩, h5⟩ := MainCoitPart.Dir.Ale.ultrapower_theta hE H r hθ (by rw [mk_toType]; exact lt_ord.mp l) (toLim hc t hE H K hK hN).1 wf
  rw [← clubSets_eq θ hθ.le] at h4 i
  have key : ∀ Y, Y = Lev (clubSets θ) δ' → ∃ i : N.M → (on Y (clubSets θ)).M, IsIso i := by
    rintro _ rfl
    exact ⟨i.e, iso_of (S := N) (T := on (Lev (clubSets θ) δ') (clubSets θ)) i⟩
  have h4 := (normal_iff _ _ _).mpr h4
  obtain ⟨κ₁, δ₁, V₁, -, -, -, n₁, -, i₁, hi₁, e₁⟩ := limit_ultrapower_level κ δ V hδ h K hK _ N j hN wf
  obtain ⟨i, hi⟩ := key _ (L_eq (clubSets θ) δ')
  refine ⟨δ', h1, t ▸ h2, h3, h4, fun q => h5 (t.trans (q.trans (by rw [hc]))), i, hi, ?_⟩
  -- the two isomorphisms are the same map
  obtain ⟨s, hs⟩ := iso_to hi₁
  have m := (iso_of (S := lev V₁ δ₁) (T := N) s.symm).trans hi
  have id := iso_id (L_trans V₁ δ₁) (L_trans (clubSets θ) δ') m
  have back (x : (lev V₁ δ₁).M) : i₁ (s.symm.e x) = x := (hs _).symm.trans (s.e.apply_symm_apply x)
  have back' (y : N.M) : s.symm.e (i₁ y) = y := by rw [← hs]; exact s.e.symm_apply_apply y
  have same (y : N.M) : (i y).1 = (i₁ y).1 := by have := id (i₁ y); rwa [back'] at this
  rw [same, e₁]
  -- κ₁ is the largest element of the measure on both sides
  have κδ : κ₁ < δ₁ := (kap_mem V₁ κ₁ δ₁).mp (e₁ ▸ (i₁ (j K)).2)
  have big (y : N.M) : (i₁ y).1 ∈ V₁ ↔ (i y).1 ∈ clubSets θ := (hi₁.pred y).symm.trans (hi.pred y)
  have p1 : κ₁.toZFSet ⊆ θ.ord.toZFSet := by
    have := (big (j K)).mp (by rw [e₁]; exact kap_top κδ n₁)
    rw [same, e₁] at this
    exact this.1
  obtain ⟨y, hy⟩ := hi.bij.2 ⟨θ.ord.toZFSet, (kap_mem _ _ _).mpr h3⟩
  have p2 : θ.ord.toZFSet ⊆ κ₁.toZFSet := by
    have := (big y).mpr (by rw [hy]; exact kap_top h3 h4)
    rw [← same, hy] at this
    exact n₁.sub _ this
  exact ZFSet.ext fun z => ⟨fun q => p1 q, fun q => p2 q⟩

theorem limit_compare_theta : LimitCompareTheta.{u} := by
  intro κ κ' δ δ' V V' θ hδ hδ' r hθ l l' h h' K K' hK hK' N N' j j' hN hN' wf wf'
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  obtain ⟨c', hc', t', hE', H'⟩ := dataL hδ' (kap_of K' hK') h'
  have := MainCoitPart.Dir.Ale.compare_theta hE H r hθ hE' H' (by rw [mk_toType]; exact lt_ord.mp l) (by rw [mk_toType]; exact lt_ord.mp l')
    (toLim hc t hE H K hK hN).1 (toLim hc' t' hE' H' K' hK' hN').1 wf wf'
  exact this.imp (fun ⟨i, k⟩ => ⟨i, fun x y e => k.inj e, k.mem, k.big, k.initial⟩) fun ⟨i, k⟩ => ⟨i, fun x y e => k.inj e, k.mem, k.big, k.initial⟩

/-! ### Agreement at the stages in a club -/

theorem isClub_of {θ : Cardinal.{u}} (h : ℵ₀ ≤ θ) {C : Set Ordinal.{u}} (hC : MainCoit.ClubIn θ C) : IsClub θ C := by
  have lim := isSuccLimit_ord h
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨fun ξ k => h1 k, fun α l => ?_, fun ζ l ne k => ?_⟩
  · obtain ⟨x, hx, l'⟩ := h3 ⟨Order.succ α, lim.succ_lt l⟩
    exact ⟨x.1, hx, Order.succ_le_iff.mp l'⟩
  · refine h2 (d := {x | x.1 ∈ C ∧ x.1 < ζ}) (fun x hx => hx.1) ?_ (.of_linearOrder _) (a := ⟨ζ, l⟩) ⟨fun x hx => hx.2.le, fun b hb => ?_⟩
    · obtain ⟨ξ, hξ, -, l'⟩ := k 0 (pos_iff_ne_zero.mpr ne)
      exact ⟨⟨ξ, h1 hξ⟩, hξ, l'⟩
    · refine not_lt.mp fun l' => ?_
      obtain ⟨ξ, hξ, k1, k2⟩ := k b.1 l'
      exact absurd (hb (show (⟨ξ, h1 hξ⟩ : Iio θ.ord) ∈ {x : Iio θ.ord | x.1 ∈ C ∧ x.1 < ζ} from ⟨hξ, k2⟩)) (not_le.mpr k1)

/-- The structures of an iteration of a level, with κ. -/
theorem toStage {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} {c : δ.ToType} (hc : place c = κ) (t : typeLT δ.ToType = δ) (hE : Order.IsSuccLimit (typeLT δ.ToType))
    (H : NormalAt V (place c) (typeLT δ.ToType)) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) {W : Type u} [LinearOrder W] [WellFoundedLT W] {D : System (lev V δ) W}
    (hD : IsIteration K D) (a : W) : ∃ i : Iso (lib (lsit hE H (Iio a))) (lib (D.S a)), i.e (MainCoitPart.Dir.Ale.cst hE H (Iio a) (MainCoitPart.Dir.Ale.kp V c)) = D.start a K := by
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ D : System (on X V) W, IsIteration (S₀ := on X V) K D →
      ∃ i : Iso (lib (lsit hE H (Iio a))) (lib (D.S a)), i.e (MainCoitPart.Dir.Ale.cst hE H (Iio a) (MainCoitPart.Dir.Ale.kp V c)) = D.start a K := by
    rintro _ rfl K hK D hD
    obtain rfl := kp_eqL hc K hK
    exact system_lsit hE H W hD a
  exact key (L V δ) (by rw [L_eq, t]) K hK D hD

/-- A stage as a level, in the plain language. -/
theorem stage_level {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {W : Type u} [LinearOrder W] [WellFoundedLT W] (a : W) [WfI hE H (Iio a)] {S : Str.{u+1}} {k : S.M} (i : Iso (lib (lsit hE H (Iio a))) (lib S))
    (hi : i.e (MainCoitPart.Dir.Ale.cst hE H (Iio a) (MainCoitPart.Dir.Ale.kp V c)) = k) : ∃ r : S.M → (lev (MainCoitPart.Dir.Ale.Stages.VI hE H (Iio a)) (typeLT (MainCoitPart.Dir.Ale.Stages.OI hE H (Iio a)))).M,
      IsIso r ∧ (r k).1 = (place (MainCoitPart.Dir.Ale.Stages.cI hE H (Iio a))).toZFSet := by
  let r := MainCoitPart.Dir.Ale.Stages.col hE H (Iio a)
  have key : ∀ Y, Y = Lev (MainCoitPart.Dir.Ale.Stages.VI hE H (Iio a)) (typeLT (MainCoitPart.Dir.Ale.Stages.OI hE H (Iio a))) →
      ∃ i : S.M → (on Y (MainCoitPart.Dir.Ale.Stages.VI hE H (Iio a))).M, IsIso i ∧ (i k).1 = (place (MainCoitPart.Dir.Ale.Stages.cI hE H (Iio a))).toZFSet := by
    rintro _ rfl
    let r' : Iso (lib (lsit hE H (Iio a))) (lib (on (Lev (MainCoitPart.Dir.Ale.Stages.VI hE H (Iio a)) (typeLT (MainCoitPart.Dir.Ale.Stages.OI hE H (Iio a)))) (MainCoitPart.Dir.Ale.Stages.VI hE H (Iio a)))) :=
      ⟨r.e, r.mem, r.big⟩
    refine ⟨(i.symm.trans r').e, iso_of (S := S) (T := on _ _) _, ?_⟩
    change (r.e (i.e.symm k)).1 = _
    rw [← hi, Equiv.symm_apply_apply]
    exact congrArg Subtype.val (MainCoitPart.Dir.Ale.Stages.col_kap hE H (Iio a))
  exact key _ (L_eq _ _)

theorem limit_agree_club : LimitAgreeClub.{u} := by
  intro κ κ' δ δ' V V' θ hδ hδ' r hθ l l' h h' K K' hK hK' D D' hD hD' wf wf'
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  obtain ⟨c', hc', t', hE', H'⟩ := dataL hδ' (kap_of K' hK') h'
  choose i hi using toStage hc t hE H K hK hD
  choose i' hi' using toStage hc' t' hE' H' K' hK' hD'
  haveI w1 : ∀ a : MainCoit.Stage θ, WfI hE H (Iio a) := fun a => ⟨(i a).wf (wf a)⟩
  haveI w2 : ∀ a : MainCoit.Stage θ, WfI hE' H' (Iio a) := fun a => ⟨(i' a).wf (wf' a)⟩
  obtain ⟨C, hC, k⟩ := MainCoitPart.Dir.Ale.Stages.agree_club hE H hE' H' r hθ (by rw [mk_toType]; exact lt_ord.mp l) (by rw [mk_toType]; exact lt_ord.mp l')
  refine ⟨C, isClub_of hθ.le hC, ?_⟩
  rintro _ m a rfl
  obtain ⟨k1, k2, k3, k4⟩ := k a m
  obtain ⟨q, q1, q2⟩ := stage_level hE H a (i a) (hi a)
  obtain ⟨q', q1', q2'⟩ := stage_level hE' H' a (i' a) (hi' a)
  have n1 := (normal_iff _ _ _).mpr (MainCoitPart.Dir.Ale.Stages.norI hE H (Iio a))
  have n2 := (normal_iff _ _ _).mpr (MainCoitPart.Dir.Ale.Stages.norI hE' H' (Iio a))
  refine ⟨_, _, _, _, ⟨q, q1, q2.trans (congrArg Ordinal.toZFSet k1)⟩, ⟨q', q1', q2'.trans (congrArg Ordinal.toZFSet k2)⟩, cast (congrArg (fun x => NormalFor _ x _) k1) n1, cast (congrArg (fun x => NormalFor _ x _) k2) n2, ?_, ?_⟩
  · intro y hy hy'
    rw [L_eq] at hy hy'
    exact k3 y hy hy'
  · intro e h1 h2
    rw [L_eq, L_eq]; exact k4 e h1 h2

/-! ### Successors -/

theorem succ_no_ultrapower : SuccNoUltrapower.{u} := by
  intro κ d V pos K hK T j ev k u
  have md : d.toZFSet ∈ L V (Order.succ d) := (kap_mem V d _).mpr (Order.lt_succ d)
  obtain ⟨f, -, hf, -⟩ := u.const ⟨_, md⟩
  have tr := L_trans V (Order.succ d)
  have z0 : (0 : Ordinal.{u}).toZFSet ∈ K.1 := by rw [hK]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr pos
  obtain ⟨p, hp, x, y, h1, h2, h3⟩ := hf ⟨_, tr _ K.2 _ z0⟩ z0
  have m1 : d.toZFSet ∈ y.1 := (h3 ⟨_, md⟩).mpr (.inr rfl)
  have m2 : y.1 ∈ p.1 := (h1 y).mpr (.inr rfl)
  have m3 : p.1 ∈ f.1 := hp
  have r1 := ((ZFSet.rank_lt_of_mem m1).trans (ZFSet.rank_lt_of_mem m2)).trans (ZFSet.rank_lt_of_mem m3)
  have r2 : f.1.rank < Order.succ d := MainCoitPart.Rel.rank_lt (V := V) (by rw [← L_eq]; exact f.2)
  rw [Ordinal.rank_toZFSet] at r1
  exact absurd (r1.trans_le (Order.lt_succ_iff.mp r2)) (lt_irrefl _)

/-! ### Existence, well-foundedness and comparison: the earlier statements are special cases

This does not hold for `UltrapowerLevel` and `UltrapowerTheta`: they also give δ' = ω^(ω^a') with a limit a'. -/

theorem opow_limit {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) : Order.IsSuccLimit (ω ^ (ω ^ a) : Ordinal.{u}) := (MainCoitPart.closed_opow.mpr ⟨a, ha.bot_lt, rfl⟩).isLimit

theorem compareTheta_of_limit (P : LimitCompareTheta.{u}) : CompareTheta.{u} := fun κ κ' _ _ δ δ' V V' θ ha ha' e e' =>
  P κ κ' δ δ' V V' θ (e ▸ opow_limit ha) (e' ▸ opow_limit ha')
theorem iterates_exist_of_limit (P : LimitIteratesExist.{u}) : LevelIteratesExist.{u} := fun κ _ δ V ha e => P κ δ V (e ▸ opow_limit ha)
theorem iterates_wf_of_limit (P : LimitIteratesWellFounded.{u}) : LevelIteratesWellFounded.{u} := fun κ _ δ V ha e => P κ δ V (e ▸ opow_limit ha)

end LogicUnity.CrossRepo.PlainMeas

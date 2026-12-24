import LogicUnity.CrossRepo.RoadCrossRootMainPlainAleProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapPlain
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpMap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpAct
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpProg
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpIter
open LogicUnity.CrossRepo.PlainMeas Ordinal Cardinal
universe u v
set_option autoImplicit false

/-- Along the empty order each structure is an iterate of itself, also L_{d+1}[V]. So `SuccNoUltrapower` is about one step, not about `IsIterate`. -/
theorem self_iterate (S : Str.{v}) (K : S.M) : IsIterate K PEmpty.{u+1} S id := by
  have sub : ∀ a b : WithTop PEmpty.{u+1}, a = b := fun a b => by
    induction a with
    | coe a => exact a.elim
    | top => induction b with
      | coe b => exact b.elim
      | top => rfl
  have nl : ∀ b : WithTop PEmpty.{u+1}, ¬ IsLim b := fun b h => h.1 fun c _ => (sub b c).le
  refine ⟨⟨fun _ => S, fun _ => id, fun _ => id⟩, ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun a _ => ⟨Function.bijective_id, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun {a b} h => absurd h.lt (sub a b).not_lt, fun b h => absurd h (nl b), fun b h => absurd h (nl b), fun b h => absurd h (nl b), fun b h => absurd h (nl b)⟩,
    id, ⟨Function.bijective_id, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩, fun _ => rfl⟩

/-- In `LimitAgreeClub` there is an element a for each α < θ. -/
example (θ : Cardinal.{u}) (α : Ordinal.{u}) (h : α < θ.ord) : ∃ a : θ.ord.ToType, typein (α := θ.ord.ToType) (· < ·) a = α := by
  have := typein_surj (α := θ.ord.ToType) (· < ·) (o := α) (by rwa [type_toType])
  exact this

/-- `LimitUltrapowerLevel` and `ClosedUltrapowerLevel` together: the form ω^(ω^a) and κ ↦ κ' for one level. -/
theorem closed_kap (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}) (ha : 0 < a) (e : δ = ω ^ (ω ^ a)) (lm : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet)
    (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M) (hN : IsIterate K W N j) (wf : WellFounded N.E) :
    ∃ (κ' a' δ' : Ordinal.{u}) (V' : Set ZFSet.{u}), 0 < a' ∧ δ' = ω ^ (ω ^ a') ∧ δ ≤ δ' ∧ κ' < δ' ∧ NormalFor V' κ' δ' ∧ ∃ i : N.M → (lev V' δ').M, IsIso i ∧ (i (j K)).1 = κ'.toZFSet := by
  obtain ⟨κ1, δ1, V1, -, l1, k1, n1, -, i1, h1, e1⟩ := limit_ultrapower_level κ δ V lm h K hK W N j hN wf
  obtain ⟨κ2, a2, δ2, V2, p2, e2, -, -, -, i2, h2⟩ := closed_ultrapower_level κ a δ V ha e h K hK W N j hN wf
  let f : (lev V1 δ1).M → (lev V2 δ2).M := i2 ∘ (Equiv.ofBijective i1 h1.bij).symm
  have s (x) : i1 ((Equiv.ofBijective i1 h1.bij).symm x) = x := (Equiv.ofBijective i1 h1.bij).apply_symm_apply x
  have hf : IsIso f := ⟨h2.bij.comp (Equiv.bijective _), fun x y => by
    change _ ↔ (lev V2 δ2).E (i2 _) (i2 _)
    rw [← h2.mem, h1.mem, s, s], fun x => by
    change _ ↔ (lev V2 δ2).P (i2 _)
    rw [← h2.pred, h1.pred, s]⟩
  have id1 := iso_id (L_trans V1 δ1) (L_trans V2 δ2) hf
  have ee : δ1 = δ2 := by
    refine le_antisymm (le_of_forall_lt fun b hb => ?_) (le_of_forall_lt fun b hb => ?_)
    · have := (f ⟨b.toZFSet, (kap_mem V1 b δ1).mpr hb⟩).2
      rw [id1] at this; exact (kap_mem V2 b δ2).mp this
    · obtain ⟨x, hx⟩ := hf.bij.2 ⟨b.toZFSet, (kap_mem V2 b δ2).mpr hb⟩
      have : x.1 = b.toZFSet := by rw [← id1 x, hx]
      exact (kap_mem V1 b δ1).mp (this ▸ x.2)
  exact ⟨κ1, a2, δ1, V1, p2, ee.trans e2, l1, k1, n1, i1, h1, e1⟩

#print axioms self_iterate
#print axioms closed_kap
#print UltrapowerLevel
#print UltrapowerTheta
#check @LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.ultrapower_level
#check @LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.ultrapower_level
#print axioms limit_agree_club
#print axioms limit_ultrapower_theta
#print axioms limit_compare_theta
#print axioms succ_no_ultrapower
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.cert_unif
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.exists_Y
open LogicUnity.CrossRepo.MainBenchMrp in
#check @nam_not_agree
open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms mmp_rep
open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms mmp_expand
open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms words_order
open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms nam_not_agree
open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms stage_points
open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms min_program
#check @disagree_at_plus
#check @LogicUnity.CrossRepo.MainCoitPart.Gap.cut_exact
#print axioms disagree_at_plus
#print axioms LogicUnity.CrossRepo.MainCoitPart.Gap.cut_exact
#print axioms LogicUnity.CrossRepo.MainCoitPart.Gap.good_ae
#print axioms LogicUnity.CrossRepo.MainCoitPart.Gap.split_ae
#print axioms LogicUnity.CrossRepo.MainCoitPart.Gap.small_of

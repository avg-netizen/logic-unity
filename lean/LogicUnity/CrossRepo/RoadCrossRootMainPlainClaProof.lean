import LogicUnity.CrossRepo.RoadCrossRootMainPlainCla
import LogicUnity.CrossRepo.RoadCrossRootMainCoitClaOne
import LogicUnity.CrossRepo.RoadCrossRootMainPlainLalProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMixProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbFull

/-!
# The statements of `RoadCrossRootMainPlainCla` are theorems

`kappa_form`, `kappa_form_plus`, `two_kappas`, `short_same_kappa`, `short_to_measure`, `large_part`. The closure of κ under multiplication is in `CoitClaMul` and `CoitClaOne`; the rest follows from earlier theorems.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto NormalAt Closed closed_opow)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Dir.Ale.Stages (WfI)

set_option autoImplicit false

universe u

theorem kappa_form : KappaForm.{u} := fun _ _ _ hδ l h => closed_opow.mp (MainCoitPart.Dir.Ale.closed_lim hδ l ((normal_iff _ _ _).mp h))

theorem kappa_form_plus : KappaFormPlus.{u} := fun κ _ V hκ l h =>
  closed_opow.mp (MainCoitPart.Dir.Ale.closed_plus hκ (by rw [← succL_eq V κ]; exact l) ((normal_iff _ _ _).mp h))

theorem two_kappas : TwoKappas.{u} := by
  intro κ κ' δ δ' V V' θ κκ hδ h h' l l' eθ K hK
  obtain ⟨a, ha, e⟩ := kappa_form κ δ V hδ (kap_of K hK) h
  have hω : ω ≤ κ' := (closed_opow.mpr ⟨a, ha, e⟩).omega_lt.le.trans κκ
  obtain ⟨a', ha', e'⟩ := kappa_form_plus κ' δ' V' hω l' h'
  have κδ' : κ' < δ' := ((lt_add_of_pos_right κ' omega0_pos).trans_le (MainCoitPart.Dir.Ale.plus_om hω)).trans_le (by rw [← succL_eq V' κ']; exact l')
  exact limit_two_kappas κ κ' a a' δ δ' V V' θ ha e ha' e' κκ hδ κδ' h h' l l' eθ K hK

/-- Two isomorphisms from one structure to levels are the same map. -/
theorem level_same {S : Str.{u+1}} {V V' : Set ZFSet.{u}} {d d' : Ordinal.{u}} {i : S.M → (lev V d).M} {i' : S.M → (lev V' d').M} (h : IsIso i) (h' : IsIso i') (x : S.M) : (i x).1 = (i' x).1 := by
  obtain ⟨s, hs⟩ := iso_to h
  have m := (iso_of (S := lev V d) (T := S) s.symm).trans h'
  have := iso_id (L_trans V d) (L_trans V' d') m (i x)
  rw [← this]
  exact congrArg (fun y => (i' y).1) ((congrArg s.e.symm (hs x)).symm.trans (s.e.symm_apply_apply x))

theorem short_same_kappa : ShortSameKappa.{u} := by
  intro κ V hV
  obtain ⟨V', d, y, k⟩ := disagree_with_measure κ V hV
  refine ⟨V', d, k.small, fun K hK W _ _ D hD b e U i hi hiK => ?_⟩
  have hd : Order.IsSuccLimit d := ((MainCoitPart.ample_iff (pos_of_gt k.small.lt)).mpr k.small.eps).closed (pos_of_gt k.small.lt) |>.limit
  by_cases mb : IsMin b
  · -- the first structure
    have hj := hD.zero b mb
    have id := iso_id (L_trans V' d) (L_trans U e) (IsIso.trans (S := lev V' d) (T := D.S b) hj hi)
    let Y : (lev V' d).M := ⟨y, k.mem⟩
    have ey : (i (D.start b Y)).1 = y := id Y
    refine ⟨y, by rw [← ey]; exact (i (D.start b Y)).2, k.mem', ?_, k.not⟩
    have : (lev U e).P (i (D.start b Y)) := (hi.pred _).mp ((hj.pred Y).mp k.large)
    have this : (i (D.start b Y)).1 ∈ U := this
    rwa [ey] at this
  · -- later κ moves
    exfalso
    obtain ⟨c, hc, t, hE, H⟩ := dataL hd k.small.lt k.small.normal
    haveI w : ∀ a : W, WfI hE H (Iio a) := fun a => by
      obtain ⟨K', hK', ex⟩ := limit_iterates_exist κ d V' hd k.small.lt k.small.normal
      obtain rfl : K' = K := Subtype.ext (hK'.trans hK.symm)
      obtain ⟨N, j, hN⟩ := ex (Iio a)
      obtain ⟨-, r, -⟩ := toLim hc t hE H K' hK' hN
      exact ⟨r.wf (k.small.wf K' hK' (Iio a) N j hN)⟩
    obtain ⟨a, -, mn⟩ := (wellFounded_lt (α := W)).has_min univ ⟨b, trivial⟩
    have ma : IsMin a := fun x _ => not_lt.mp (mn x trivial)
    have ab : a < b := lt_of_le_of_ne (not_lt.mp (mn b trivial)) fun e => mb (e ▸ ma)
    have lt := MainCoitPart.Dir.Ale.Stages.kap_lt hE H ab
    rw [MainCoitPart.Dir.Ale.Low.kp_min hE H ma, hc] at lt
    obtain ⟨s, hs⟩ := toStage hc t hE H K hK hD b
    obtain ⟨q, q1, q2⟩ := stage_level hE H b s hs
    have := (level_same hi q1 (D.start b K)).symm.trans hiK
    rw [q2] at this
    exact lt.ne' (Ordinal.toZFSet_injective this)

theorem clubs_large {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {V : Set ZFSet.{u}} (h : NormalAll V θ.ord) : clubSets θ ⊆ V := by
  obtain ⟨A, _, _, c, hc⟩ := exists_place θ.ord
  rw [← hc] at h
  rw [clubSets_eq θ hθ, ← ofZ_measure h]
  exact MainCoitPart.clubZ_sub h.measure hc.symm

theorem short_to_measure : ShortToMeasure.{u} := by
  rintro κ δ δ' V V' θ ⟨V₀, h₀⟩ h' l' r hθ hδ h l K hK N j hN wf
  obtain ⟨e, e1, e2, e3, n, -, i, hi, hiK⟩ := limit_ultrapower_theta κ δ V θ hδ h r hθ l K hK N j hN wf
  -- V₀ and V' have the same levels
  have cl := closed_of h₀
  have hω : ω ≤ θ.ord := cl.omega_lt.le
  have p {X : Set ZFSet.{u}} : 0 < MainCoitPart.Bnd.plus X θ.ord := (add_pos_of_pos_of_nonneg (omega0_pos.trans_le hω) zero_le).trans_le (MainCoitPart.Dir.Ale.plus_om hω)
  have l1 : MainCoitPart.Bnd.plus V' θ.ord ≤ δ' := by rw [← succL_eq V' θ.ord]; exact l'
  obtain ⟨s, -⟩ := MainCoitPart.Bnd.same_plus cl ((normal_iff _ _ _).mp (all_levels _ V₀ h₀ (MainCoitPart.Bnd.plus V₀ θ.ord))) ((normal_iff _ _ _).mp h') le_rfl l1 p (p.trans_le l1)
  -- the club filter agrees with V₀
  have sub := clubs_large hθ.le h₀
  have H₀ : NormalAt V₀ θ.ord e := (normal_iff _ _ _).mp (all_levels _ V₀ h₀ e)
  have C := (normal_iff _ _ _).mp n
  have ag (x : ZFSet.{u}) (hx : x ∈ Lev (clubSets θ) e) : x ∈ clubSets θ ↔ x ∈ V₀ := by
    refine ⟨fun k => sub k, fun k => ?_⟩
    rcases C.ultra x hx (H₀.sub x k) with q | q
    · exact q
    · exact absurd (h₀.inter _ k _ (sub q)) (by
        rw [show x ∩ (θ.ord.toZFSet \ x) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => (ZFSet.mem_sdiff.mp (ZFSet.mem_inter.mp hz).2).2 (ZFSet.mem_inter.mp hz).1]
        exact h₀.empty)
  have le : Lev (clubSets θ) e = Lev V₀ e := MainCoitPart.Stg.lev_common (fun x hx _ => ag x hx) e le_rfl le_rfl
  have n' : NormalFor V' θ.ord e := (normal_iff _ _ _).mpr (MainCoitPart.Bnd.normal_plus cl ((normal_iff _ _ _).mp h') l1 (p.trans_le l1) e)
  refine ⟨e, e1, e2, e3, n', ?_⟩
  have key : ∀ X, X = L V' e → ∀ f : N.M → (on X (clubSets θ)).M, IsIso f → (∀ x ∈ X, x ∈ clubSets θ ↔ x ∈ V') → ∃ i : N.M → (on X V').M, IsIso i ∧ ∀ x, (i x).1 = (f x).1 :=
    fun X _ f hf g => ⟨f, ⟨hf.bij, hf.mem, fun x => (hf.pred x).trans (g _ (f x).2)⟩, fun _ => rfl⟩
  have eL : L (clubSets θ) e = L V' e := by rw [L_eq, L_eq, le, (s e).1]
  obtain ⟨f, hf, q⟩ := key _ eL i hi fun x hx => by
    rw [L_eq] at hx
    exact (ag x hx).trans ((s e).2 x (by rw [← le]; exact hx))
  have fin : ∀ X, X = L V' e → (∃ f : N.M → (on X V').M, IsIso f ∧ (f (j K)).1 = θ.ord.toZFSet) → ∃ f : N.M → (lev V' e).M, IsIso f ∧ (f (j K)).1 = θ.ord.toZFSet := by
    rintro _ rfl h; exact h
  exact fin _ eL ⟨f, hf, (q _).trans hiK⟩

theorem diff_lim {V : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d) {x y : ZFSet.{u}} (hx : x ∈ Lev V d) (hy : y ∈ Lev V d) : x \ y ∈ Lev V d := by
  haveI : Fact (Order.IsSuccLimit d) := ⟨hd⟩
  have := MainCoitPart.Dir.Ale.set_mem (V := V) (δ := d) (P := fun z => ¬ z ∈ y) ((MainCoitPart.Dir.Ale.bq_mem (MainCoitPart.Dir.Ale.BF.vr' ⟨0, fun _ => rfl⟩) (.cst hy)).not) hx
  convert this using 1
  ext z; rw [ZFSet.mem_sdiff, ZFSet.mem_sep]

theorem large_part : LargePart.{u} := by
  intro κ δ V X hV hδ κδ sX W big
  obtain ⟨hκ, κ', d, V', le, κd, dδ, hd, n, -, ⟨i, hi, hiK⟩, -⟩ := limit_condensation_normal κ δ V X hδ κδ (all_levels κ V hV δ) sX W
  have tr : ∀ x ∈ L V' d, ∀ y ∈ x, y ∈ L V' d := L_trans V' d
  -- the image of an ordinal of X below κ
  have im (ξ : Ordinal.{u}) (l : ξ < κ) (h : ξ.toZFSet ∈ X) : ∃ α < κ', (i ⟨_, h⟩).1 = α.toZFSet := by
    have : (i ⟨_, h⟩).1 ∈ (i ⟨_, hκ⟩).1 := (hi.mem ⟨_, h⟩ ⟨_, hκ⟩).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    rw [hiK] at this
    obtain ⟨α, l, e⟩ := Ordinal.mem_toZFSet_iff.mp this
    exact ⟨α, l, e.symm⟩
  classical
  let f (ξ : Ordinal.{u}) : Ordinal.{u} := if h : ξ < κ ∧ ξ.toZFSet ∈ X then (im ξ h.1 h.2).choose else ξ
  have fv {ξ : Ordinal.{u}} (l : ξ < κ) (h : ξ.toZFSet ∈ X) : f ξ < κ' ∧ (i ⟨_, h⟩).1 = (f ξ).toZFSet := by
    have : f ξ = (im ξ l h).choose := dif_pos ⟨l, h⟩
    rw [this]; exact (im ξ l h).choose_spec
  have fle (ξ : Ordinal.{u}) : ξ < κ → ξ.toZFSet ∈ X → f ξ ≤ ξ := by
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro l h
      refine le_of_forall_lt fun α hα => ?_
      have m : α.toZFSet ∈ (i ⟨_, h⟩).1 := by rw [(fv l h).2]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
      obtain ⟨z, hz⟩ := hi.bij.2 ⟨α.toZFSet, tr _ (i ⟨_, h⟩).2 _ m⟩
      have mz : z.1 ∈ ξ.toZFSet := (hi.mem z ⟨_, h⟩).mpr (by rw [hz]; exact m)
      obtain ⟨η, hη, e⟩ := Ordinal.mem_toZFSet_iff.mp mz
      have hX : η.toZFSet ∈ X := e ▸ z.2
      have k := ih η hη (hη.trans l) hX
      have : (f η).toZFSet = α.toZFSet := by
        rw [← (fv (hη.trans l) hX).2, show (⟨η.toZFSet, hX⟩ : (on X V).M) = z from Subtype.ext e, hz]
      rw [← Ordinal.toZFSet_injective this]; exact k.trans_lt hη
  have finj {ξ η : Ordinal.{u}} (l : ξ < κ) (h : ξ.toZFSet ∈ X) (l' : η < κ) (h' : η.toZFSet ∈ X) (e : f ξ = f η) : ξ = η := by
    have := hi.bij.1 (Subtype.ext ((fv l h).2.trans ((congrArg _ e).trans (fv l' h').2.symm)) : i ⟨_, h⟩ = i ⟨_, h'⟩)
    exact Ordinal.toZFSet_injective (congrArg Subtype.val this)
  -- large sets
  have mono {R T : Ordinal.{u} → Prop} (h : cut κ R ∈ V) (s : ∀ ξ < κ, R ξ → T ξ) : cut κ T ∈ V := by
    rcases hV.ultra T with q | q
    · exact q
    · refine absurd (hV.inter _ h _ q) ?_
      rw [← cut_and, show cut κ (fun ξ => R ξ ∧ ¬ T ξ) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
        obtain ⟨ξ, l, -, k⟩ := mem_cut.mp hz
        exact k.2 (s ξ l k.1)]
      exact hV.empty
  have fix : cut κ (fun ξ => ξ.toZFSet ∈ X ∧ f ξ = ξ) ∈ V := by
    rcases hV.ultra (fun ξ => f ξ < ξ) with q | q
    · exfalso
      obtain ⟨α, -, k⟩ := hV.normal f q
      have k := hV.inter _ big _ k
      rw [← cut_and] at k
      obtain ⟨ξ, l, h, e⟩ : ∃ ξ < κ, ξ.toZFSet ∈ X ∧ f ξ = α := by
        by_contra no
        exact hV.empty (by
          rwa [show cut κ (fun ξ => ξ.toZFSet ∈ X ∧ f ξ = α) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
            obtain ⟨ξ, l, -, k⟩ := mem_cut.mp hz
            exact no ⟨ξ, l, k⟩] at k)
      have k := hV.inter _ k _ (hV.tail ξ l)
      rw [← cut_and] at k
      refine hV.empty ?_
      rwa [show cut κ (fun η => (η.toZFSet ∈ X ∧ f η = α) ∧ ξ < η) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
        obtain ⟨η, l', -, ⟨h', e'⟩, lt⟩ := mem_cut.mp hz
        exact lt.ne (finj l h l' h' (e.trans e'.symm))] at k
    · have := hV.inter _ big _ q
      rw [← cut_and] at this
      exact mono this fun ξ l k => ⟨k.1, (fle ξ l k.1).antisymm (not_lt.mp k.2)⟩
  -- κ' = κ
  obtain rfl : κ' = κ := by
    refine le.antisymm (not_lt.mp fun lt => ?_)
    have k := hV.inter _ fix _ (hV.tail κ' lt)
    rw [← cut_and] at k
    refine hV.empty ?_
    rwa [show cut κ (fun η => (η.toZFSet ∈ X ∧ f η = η) ∧ κ' < η) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
      obtain ⟨η, l', -, ⟨h', e'⟩, l⟩ := mem_cut.mp hz
      exact absurd ((fv l' h').1) (not_lt.mpr (by rw [e']; exact l.le))] at k
  -- V' and V agree
  have half (y : ZFSet.{u}) (hy : y ∈ L V' d) (h : y ∈ V') : y ∈ V := by
    obtain ⟨x, hx⟩ := hi.bij.2 ⟨y, hy⟩
    have xV : x.1 ∈ V := (hi.pred x).mpr (show (i x).1 ∈ V' by rw [hx]; exact h)
    have k := hV.inter _ (by rw [sub_cut (hV.sub _ xV)]; exact xV : cut κ' (fun ξ => ξ.toZFSet ∈ x.1) ∈ V) _ fix
    rw [← cut_and] at k
    have := mono (T := fun ξ => ξ.toZFSet ∈ y) k fun ξ l ⟨k1, k2, k3⟩ => by
      have := (hi.mem ⟨_, k2⟩ x).mp k1
      have this : (i ⟨_, k2⟩).1 ∈ (i x).1 := this
      rwa [(fv l k2).2, k3, hx] at this
    rwa [sub_cut (n.sub _ h)] at this
  have N := (normal_iff _ _ _).mp n
  have ag (y : ZFSet.{u}) (hy : y ∈ L V' d) : y ∈ V' ↔ y ∈ V := by
    refine ⟨half y hy, fun h => ?_⟩
    rcases N.ultra y (by rw [← L_eq]; exact hy) (hV.sub _ h) with q | q
    · exact q
    · have m : κ'.toZFSet \ y ∈ L V' d := by
        obtain ⟨x, hx⟩ := hi.bij.2 ⟨y, hy⟩
        rw [L_eq] at hy ⊢
        exact diff_lim hd ((MainCoitPart.Rel.ord_mem _ _).mpr κd) hy
      refine absurd (hV.inter _ h _ (half _ m q)) ?_
      rw [show y ∩ (κ'.toZFSet \ y) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => (ZFSet.mem_sdiff.mp (ZFSet.mem_inter.mp hz).2).2 (ZFSet.mem_inter.mp hz).1]
      exact hV.empty
  have eL : L V' d = L V d := by
    rw [L_eq, L_eq]
    exact MainCoitPart.Stg.lev_common (fun x hx _ => ag x (by rw [L_eq]; exact hx)) d le_rfl le_rfl
  refine ⟨hκ, d, κd, dδ, hd, ?_⟩
  have fin : ∀ Y, Y = L V d → (∀ y ∈ Y, y ∈ V' ↔ y ∈ V) → (∃ i : (on X V).M → (on Y V').M, IsIso i ∧ (i ⟨_, hκ⟩).1 = κ'.toZFSet) → ∃ i : (on X V).M → (lev V d).M, IsIso i ∧ (i ⟨_, hκ⟩).1 = κ'.toZFSet := by
    rintro _ rfl g ⟨i, h, k⟩
    exact ⟨i, ⟨h.bij, h.mem, fun x => (h.pred x).trans (g _ (i x).2)⟩, k⟩
  exact fin _ eL ag ⟨i, hi, hiK⟩

end LogicUnity.CrossRepo.PlainMeas

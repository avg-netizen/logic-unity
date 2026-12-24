import LogicUnity.CrossRepo.RoadOneMeasureShort

/-!
# One measure: a short first level on κ < κ', if a club of critical points is in L[V']

Setting of `RoadOneMeasureShort`: θ = κ' is an uncountable regular cardinal, L_e[C] the iterate of length θ of a short level, C = `clubSets θ`, and V' a normal measure on θ at a length from θ⁺ of L[V'] on.
`Guides θ e E`: E is a closed unbounded subset of θ, and every set of C in L_e[C] contains all elements of E from some point on. The set of the critical points of the iteration is meant; that it guides is `crit_tail` in `RoadOneMeasureInside`, later.

* **`club_large`**: a closed unbounded subset of θ in L_d[V'] is in V', if V' is normal at the limit d > θ.
* **`level_of_guide`**: if some E in a level L_d[V'] guides, then L_e[C] = L_e[V'], and C and V' agree there. **`short_of_guide`**: so the iterate of the short level is L_e[V'], with κ ↦ θ, and the second level is not moved.

Not proved here: that such an E is in L[V']. Later: `crit_set` in `RoadOneMeasureInside`, if the short level is in L[V'], and `short_normal` in `RoadOneMeasureNormalShort`, if V is normal at a length from κ⁺ of L[V] on.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal
open MainCoitPart (NormalAt)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Dir.Ale

set_option autoImplicit false

universe u

variable {θ : Cardinal.{u}} {V' : Set ZFSet.{u}} {d e : Ordinal.{u}} {E : ZFSet.{u}}

/-- The supremum of the elements of E below ξ, as a set. -/
noncomputable def supB (E x : ZFSet.{u}) : ZFSet.{u} := (ZFSet.sep (fun z => z ∈ E) x).sUnion

theorem mem_supB {x z : ZFSet.{u}} : z ∈ supB E x ↔ ∃ y ∈ x, y ∈ E ∧ z ∈ y := by
  rw [supB,ZFSet.mem_sUnion]
  exact ⟨fun ⟨y,h,k⟩ => ⟨y,(ZFSet.mem_sep.mp h).1,(ZFSet.mem_sep.mp h).2,k⟩,fun ⟨y,h,h',k⟩ => ⟨y,ZFSet.mem_sep.mpr ⟨h,h'⟩,k⟩⟩

/-- The same as an ordinal. -/
noncomputable def bel (E : ZFSet.{u}) (ξ : Ordinal.{u}) : Ordinal.{u} := sInf {β | ∀ η < ξ, η.toZFSet ∈ E → η ≤ β}

theorem bel_le (ξ : Ordinal.{u}) : bel E ξ ≤ ξ := csInf_le' fun _ h _ => h.le
theorem le_bel {ξ η : Ordinal.{u}} (h : η < ξ) (k : η.toZFSet ∈ E) : η ≤ bel E ξ :=
  (csInf_mem (s := {β | ∀ η < ξ, η.toZFSet ∈ E → η ≤ β}) ⟨ξ,fun _ h _ => h.le⟩) η h k
theorem lt_bel {ξ α : Ordinal.{u}} : α < bel E ξ ↔ ∃ η < ξ, η.toZFSet ∈ E ∧ α < η := by
  constructor
  · intro h
    by_contra n
    push Not at n
    exact not_lt.mpr (csInf_le' (show α ∈ {β | ∀ η < ξ, η.toZFSet ∈ E → η ≤ β} from n)) h
  · rintro ⟨η,h,k,l⟩
    exact l.trans_le (le_bel h k)

theorem supB_eq (ξ : Ordinal.{u}) : supB E ξ.toZFSet = (bel E ξ).toZFSet := by
  ext z
  rw [mem_supB,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨y,h,k,l⟩
    obtain ⟨η,hη,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
    exact ⟨α,lt_bel.mpr ⟨η,hη,k,hα⟩,rfl⟩
  · rintro ⟨α,h,rfl⟩
    obtain ⟨η,hη,k,l⟩ := lt_bel.mp h
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hη,k,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩

/-- **A closed unbounded subset of θ in L_d[V'] is in V'.** -/
theorem club_large (hd : Order.IsSuccLimit d) (θd : θ.ord < d) (n : NormalFor V' θ.ord d) (hE : E ∈ L V' d) (sE : E ⊆ θ.ord.toZFSet) (c : IsClub θ {ξ | ξ.toZFSet ∈ E}) : E ∈ V' := by
  haveI : Fact (Order.IsSuccLimit d) := ⟨hd⟩
  have mθ : θ.ord.toZFSet ∈ Lev V' d := (MainCoitPart.Rel.ord_mem _ _).mpr θd
  have mE : E ∈ Lev V' d := by rwa [← L_eq]
  have fB : BF V' d 1 fun v => supB E (v 0) :=
    ((BF.vr' ⟨0,fun _ => rfl⟩).sep (Q := fun _ z => z ∈ E) (bq_mem (BF.vr' ⟨1,fun _ => rfl⟩) (.cst mE))).sU
  -- sets given by f
  have cutm {P : ZFSet.{u} → Prop} (R : Ordinal.{u} → Prop) (e : ∀ ξ, R ξ ↔ P ξ.toZFSet) (h : Bq V' d 1 fun v => P (v 0)) : cut θ.ord R ∈ L V' d := by
    rw [L_eq]
    convert set_mem h mθ using 1
    ext z
    rw [mem_cut,ZFSet.mem_sep,Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨ξ,l,rfl,r⟩; exact ⟨⟨ξ,l,rfl⟩,(e ξ).mp r⟩
    · rintro ⟨⟨ξ,l,rfl⟩,p⟩; exact ⟨ξ,l,rfl,(e ξ).mpr p⟩
  have m0 : cut θ.ord (fun ξ => ξ.toZFSet ∈ E) ∈ L V' d := by rw [sub_cut sE]; exact hE
  have m1 : cut θ.ord (fun ξ => ¬ ξ.toZFSet ∈ E) ∈ L V' d :=
    cutm (P := fun z => ¬ z ∈ E) _ (fun _ => Iff.rfl) (Bq.not (bq_mem (BF.vr' ⟨0,fun _ => rfl⟩) (.cst mE)))
  have m2 : cut θ.ord (fun ξ => bel E ξ < ξ) ∈ L V' d :=
    cutm (P := fun z => supB E z ∈ z) _ (fun ξ => by rw [supB_eq,Ordinal.toZFSet_mem_toZFSet_iff]) (bq_mem fB (BF.vr' ⟨0,fun _ => rfl⟩))
  have m2' : cut θ.ord (fun ξ => ¬ bel E ξ < ξ) ∈ L V' d :=
    cutm (P := fun z => ¬ supB E z ∈ z) _ (fun ξ => by rw [supB_eq,Ordinal.toZFSet_mem_toZFSet_iff]) (Bq.not (bq_mem fB (BF.vr' ⟨0,fun _ => rfl⟩)))
  have mt (α : Ordinal.{u}) (l : α < θ.ord) : cut θ.ord (fun ξ => α < ξ) ∈ L V' d :=
    cutm (P := fun z => α.toZFSet ∈ z) _ (fun ξ => Ordinal.toZFSet_mem_toZFSet_iff.symm) (bq_mem (.cst ((MainCoitPart.Rel.ord_mem _ _).mpr (l.trans θd))) (BF.vr' ⟨0,fun _ => rfl⟩))
  have mf (α : Ordinal.{u}) (l : α < θ.ord) : cut θ.ord (fun ξ => bel E ξ = α) ∈ L V' d :=
    cutm (P := fun z => supB E z = α.toZFSet) _ (fun ξ => by rw [supB_eq]; exact Ordinal.toZFSet_injective.eq_iff.symm) (bq_eq fB (.cst ((MainCoitPart.Rel.ord_mem _ _).mpr (l.trans θd))))
  have none {R : Ordinal.{u} → Prop} (h : cut θ.ord R ∈ V') (k : ∀ ξ < θ.ord, ¬ R ξ) : False := by
    refine n.empty ?_
    rwa [show cut θ.ord R = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by obtain ⟨ξ,l,-,r⟩ := mem_cut.mp hz; exact k ξ l r] at h
  have pos : 0 < θ.ord := by
    by_contra q
    exact n.empty (by
      have := (n.ultra (fun _ => True) (by
        rw [show cut θ.ord (fun _ => True) = θ.ord.toZFSet from ZFSet.ext fun z => by rw [mem_cut,Ordinal.mem_toZFSet_iff]; exact ⟨fun ⟨ξ,l,h,_⟩ => ⟨ξ,l,h.symm⟩,fun ⟨ξ,l,h⟩ => ⟨ξ,l,h.symm,trivial⟩⟩, L_eq]
        exact mθ))
      rcases this with h | h
      · rwa [show cut θ.ord (fun _ => True) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by obtain ⟨ξ,l,_⟩ := mem_cut.mp hz; exact q (pos_of_gt l)] at h
      · rwa [show cut θ.ord (fun _ => ¬ True) = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by obtain ⟨ξ,l,-,r⟩ := mem_cut.mp hz; exact r trivial] at h)
  rcases n.ultra _ m0 with h | h
  · rwa [sub_cut sE] at h
  exfalso
  -- off E the function is regressive
  have reg : cut θ.ord (fun ξ => bel E ξ < ξ) ∈ V' := by
    refine (n.ultra _ m2).resolve_right fun q => ?_
    have a := n.inter _ _ m1 m2' h q
    have m3 : cut θ.ord (fun ξ => ¬ ξ.toZFSet ∈ E ∧ ¬ bel E ξ < ξ) ∈ L V' d := by
      refine cutm (P := fun z => ¬ z ∈ E ∧ ¬ supB E z ∈ z) _ (fun ξ => by rw [supB_eq,Ordinal.toZFSet_mem_toZFSet_iff]) ?_
      exact (Bq.not (bq_mem (BF.vr' ⟨0,fun _ => rfl⟩) (.cst mE))).and (Bq.not (bq_mem fB (BF.vr' ⟨0,fun _ => rfl⟩)))
    refine none (n.inter _ _ m3 (mt 0 pos) a (n.tail 0 pos)) fun ξ l ⟨⟨k1,k2⟩,k3⟩ => k1 ?_
    refine c.2.2 ξ l k3.ne' fun α hα => ?_
    obtain ⟨η,h1,h2,h3⟩ := lt_bel.mp (hα.trans_le (not_lt.mp k2))
    exact ⟨η,h2,h3,h1⟩
  obtain ⟨α,hα,k⟩ := n.normal (bel E) (fun ξ l => (bel_le ξ).trans_lt l) ⟨im (fun z => ZFSet.pair z (supB E z)) θ.ord.toZFSet,by
      rw [L_eq]
      exact (BF.im (k := 0) (h := fun _ z => ZFSet.pair z (supB E z)) (.cst mθ) ((BF.vr' ⟨0,fun _ => rfl⟩).pair fB)).into (v := Fin.elim0) fun i => i.elim0,fun z => by
      rw [mem_im]
      constructor
      · rintro ⟨y,h,rfl⟩
        obtain ⟨ξ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
        exact ⟨ξ,l,by rw [supB_eq]⟩
      · rintro ⟨ξ,l,rfl⟩
        exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,by rw [supB_eq]⟩⟩ reg
  obtain ⟨η,h1,h2⟩ := c.2.1 α hα
  have l := c.1 η h1
  exact none (n.inter _ _ (mf α hα) (mt η l) k (n.tail η l)) fun ξ _ ⟨k1,k2⟩ => absurd (le_bel k2 h1) (by rw [k1]; exact not_le.mpr h2)

/-- E is a closed unbounded subset of θ, and every set of `clubSets θ` in L_e[clubSets θ] contains all elements of E from some point on. -/
structure Guides (θ : Cardinal.{u}) (e : Ordinal.{u}) (E : ZFSet.{u}) : Prop where
  sub : E ⊆ θ.ord.toZFSet
  club : IsClub θ {ξ | ξ.toZFSet ∈ E}
  tail : ∀ x ∈ L (clubSets θ) e, x ∈ clubSets θ → ∃ α < θ.ord, ∀ ξ < θ.ord, α < ξ → ξ.toZFSet ∈ E → ξ.toZFSet ∈ x

/-- **If a guide is in a level of L[V'], the level L_e of the clubs is the one of V'.** -/
theorem level_of_guide (he : Order.IsSuccLimit e) (θe : θ.ord < e) (n : NormalFor (clubSets θ) θ.ord e) (all : ∀ a, NormalFor V' θ.ord a) (g : Guides θ e E) (hE : E ∈ L V' d) :
    (∀ y ∈ L (clubSets θ) e, y ∈ L V' e → (y ∈ clubSets θ ↔ y ∈ V')) ∧ ∀ a ≤ e, L (clubSets θ) a = L V' a := by
  obtain ⟨a,ea,da,ha⟩ : ∃ a, e ≤ a ∧ d ≤ a ∧ Order.IsSuccLimit a :=
    ⟨max e d + ω,(le_max_left _ _).trans le_self_add,(le_max_right _ _).trans le_self_add,isSuccLimit_add _ isSuccLimit_omega0⟩
  have up {b : Ordinal.{u}} (h : b ≤ a) {y : ZFSet.{u}} (k : y ∈ L V' b) : y ∈ L V' a := by rw [L_eq] at k ⊢; exact MainCoitPart.Rel.lev_mono h k
  have θa := θe.trans_le ea
  have EV := club_large ha θa (all a) (up da hE) g.sub g.club
  have tr (y : ZFSet.{u}) (h : y ∈ L (clubSets θ) e) (h' : y ∈ L V' e) (k : y ∈ clubSets θ) : y ∈ V' := by
    obtain ⟨α,hα,t⟩ := g.tail y h k
    refine (one_of (all a) (up ea h') k.1).resolve_right fun q => ?_
    have N := (normal_iff _ _ _).mp (all a)
    have LE : Fact (Order.IsSuccLimit a) := ⟨ha⟩
    have m1 : E ∈ Lev V' a := by rw [← L_eq]; exact up da hE
    have m2 : θ.ord.toZFSet \ y ∈ Lev V' a := by rw [← L_eq]; exact rest_mem ha θa (up ea h')
    have m3 : E ∩ (θ.ord.toZFSet \ y) ∈ Lev V' a := by
      have := set_mem (P := fun z => z ∈ θ.ord.toZFSet \ y) (bq_mem (BF.vr' ⟨0,fun _ => rfl⟩) (.cst m2)) m1
      convert this using 1
      ext z; rw [ZFSet.mem_inter,ZFSet.mem_sep]
    have p1 := N.inter _ m1 _ m2 EV q
    have m4 : ZFSet.sep (fun x => α.toZFSet ∈ x) θ.ord.toZFSet ∈ Lev V' a :=
      set_mem (P := fun z => α.toZFSet ∈ z) (bq_mem (.cst ((MainCoitPart.Rel.ord_mem _ _).mpr (hα.trans θa))) (BF.vr' ⟨0,fun _ => rfl⟩)) ((MainCoitPart.Rel.ord_mem _ _).mpr θa)
    have p2 := N.inter _ m3 _ m4 p1 (N.tail α hα)
    refine N.empty ?_
    rwa [show E ∩ (θ.ord.toZFSet \ y) ∩ ZFSet.sep (fun x => α.toZFSet ∈ x) θ.ord.toZFSet = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
      obtain ⟨h1,h2⟩ := ZFSet.mem_inter.mp hz
      obtain ⟨h3,h4⟩ := ZFSet.mem_inter.mp h1
      obtain ⟨ξ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (g.sub h3)
      exact (ZFSet.mem_sdiff.mp h4).2 (t ξ l (Ordinal.toZFSet_mem_toZFSet_iff.mp (ZFSet.mem_sep.mp h2).2) h3)] at p2
  have ag : ∀ y ∈ L (clubSets θ) e, y ∈ L V' e → (y ∈ clubSets θ ↔ y ∈ V') := fun y h h' => by
    refine ⟨tr y h h',fun k => (one_of n h ((all e).sub y k)).resolve_right fun q => ?_⟩
    exact not_both (all e) he θe h' k (tr _ (rest_mem he θe h) (rest_mem he θe h') q)
  exact ⟨ag,fun a h => agree_levels ag a h h⟩

/-- **A short first level against a long second one, if a guide is in L[V']**: the iterate N of length θ is L_e[V'], and κ goes to θ. -/
theorem short_of_guide (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (hδ : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (r : θ.IsRegular) (hθ : ℵ₀ < θ) (l : δ < θ.ord)
    (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (N : Str.{u+1}) (j : (lev V δ).M → N.M) (hN : IsIterate K θ.ord.ToType N j) (wf : WellFounded N.E) :
    ∃ e : Ordinal.{u}, Order.IsSuccLimit e ∧ δ ≤ e ∧ θ.ord < e ∧ ∀ (V' : Set ZFSet.{u}) (δ' : Ordinal.{u}), NormalFor V' θ.ord δ' → succL V' θ.ord ≤ δ' →
      (∃ d, ∃ E ∈ L V' d, Guides θ e E) → ∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet := by
  obtain ⟨e,e1,e2,e3,n,-,i,hi,hiK⟩ := limit_ultrapower_theta κ δ V θ hδ h r hθ l K hK N j hN wf
  refine ⟨e,e1,e2,e3,fun V' δ' n' l' ⟨d,E,hE,g⟩ => ?_⟩
  have cl : MainCoitPart.Closed θ.ord := closed_lim e1 e3 ((normal_iff _ _ _).mp n)
  obtain ⟨ag,eL⟩ := level_of_guide e1 e3 n (long_all cl n' l') g hE
  exact move_level (eL e le_rfl) (fun x hx => ag x hx (eL e le_rfl ▸ hx)) i hi hiK

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.club_large
#print axioms LogicUnity.CrossRepo.PlainMeas.level_of_guide
#print axioms LogicUnity.CrossRepo.PlainMeas.short_of_guide

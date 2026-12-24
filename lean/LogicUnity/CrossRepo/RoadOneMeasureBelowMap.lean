import LogicUnity.CrossRepo.RoadOneMeasureNormalShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixUp

/-!
# Below a long measure on θ: the next cardinal of κ in L[V] is below θ

V and V' are normal measures on κ and κ' at lengths from κ⁺ of L[V] and κ'⁺ of L[V'] on.

* `onto_down`: for κ ≤ κ' and e < κ⁺ of L[V] a map of κ onto e is in L[V'].
* `no_maps`: for κ' = θ a cardinal and μ < θ, L[V'] does not have maps of μ onto each e < θ. One ultrapower step would give a map of μ onto θ.
* **`plus_lt`**: so for κ < θ the κ⁺ of L[V] is below θ.
* **`succ_card`**: the count for successor stages: κ_{a+1} has at most as many elements as κ_a⁺ of L[V_a], or is countable.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale
open MainCoitPart.Dir.Ale.Stages (WfI col vv dl kp kl pi)
open MainCoitPart.Stg (mos mem_mos)
open MainCoit (Stage)
open Jh (p1 p2 p1_pair p2_pair)
open Inside

set_option autoImplicit false

universe u

section Image
variable {V U : Set ZFSet.{u}} {δ d : Ordinal.{u}} {j : Lev V δ → Lev U d} (hj : MainCoitPart.Dir.Bdd V U j)
include hj

theorem img_pair (a x f : Lev V δ) : ZFSet.pair a.1 x.1 ∈ f.1 ↔ ZFSet.pair (j a).1 (j x).1 ∈ (j f).1 := Uf.transfer hj (Q := fun _ v => ZFSet.pair (v 0) (v 1) ∈ v 2) (by uf) ![a, x, f]

theorem img_rank (z : ZFSet.{u}) : ∀ x : Lev V δ, x.1 = z → z.rank ≤ (j x).1.rank := by
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    rintro x rfl
    refine ZFSet.rank_le_iff.mpr fun w hw => ?_
    let y : Lev V δ := ⟨w, lev_transitive _ _ x.2 _ hw⟩
    exact (ih w hw y rfl).trans_lt (ZFSet.rank_lt_of_mem ((img_mem hj y x).mp hw))
end Image

section Lib
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- κ as an element of the level goes to the image of κ. -/
theorem cst_kap (I : Type u) [LinearOrder I] (y : Lev V (typeLT A)) (hy : y.1 = (place c).toZFSet) : cst hE H I y = kap hE H I :=
  cl_eq.mpr (AE.mono (ae_of_forall _ fun _ => trivial) fun _ _ => hy)

variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [∀ a : W, WfI hE H (Iio a)]

theorem kp_start {a : W} (ha : ∀ i, ¬ i < a) : kp hE H a = place c := by
  haveI : IsEmpty (Iio a) := ⟨fun i => ha i.1 i.2⟩
  let y : Lev V (typeLT A) := ⟨_, (ord_mem _ _).mpr (typein_lt_type _ c)⟩
  have h := start_id hE H (I := Iio a) _ y rfl
  rw [cst_kap hE H _ y rfl, Stages.col_k] at h
  exact Ordinal.toZFSet_injective h

/-- **The maps between stages keep bounded formulas.** -/
theorem pi_bdd {a b : W} (h : a ≤ b) : MainCoitPart.Dir.Bdd (vv hE H a) (vv hE H b) (pi hE H h) := fun _ φ x =>
  (MainCoitPart.lev_sat _ _ φ x).symm.trans ((Stages.pi_sat hE H h φ x).symm.trans (MainCoitPart.lev_sat _ _ φ _))

/-- **The count for successor stages.** -/
theorem succ_card {a s : W} (h : a ⋖ s) (cl : Closed (kp hE H a)) : (kp hE H s).card ≤ max ℵ₀ (Bnd.plus (vv hE H a) (kp hE H a)).card := by
  have lim := Stages.ampI hE H (Iio a)
  haveI : Fact (Order.IsSuccLimit (dl hE H a)) := ⟨lim⟩
  have T := Bnd.topd_of (Stages.norI hE H (Iio a)) lim.bot_lt
  have cov := Stages.next_cov h
  obtain ⟨ev, k1, k2⟩ := iter_succ hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) (fun i => i.2) cov
  let K := kl hE H a
  have key (ξ : Iio (kp hE H s)) : ∃ g : Lev (vv hE H a) (dl hE H a), g.1 ∈ Lev (vv hE H a) (Bnd.plus (vv hE H a) (kp hE H a)) ∧ ZFSet.pair (kp hE H a).toZFSet ξ.1.toZFSet ∈ (pi hE H h.le g).1 ∧
      ∀ ξ' < kp hE H s, ZFSet.pair (kp hE H a).toZFSet ξ'.toZFSet ∈ (pi hE H h.le g).1 → ξ' = ξ.1 := by
    obtain ⟨p, hp⟩ := Stages.exists_col hE H (a := s) ⟨ξ.1.toZFSet, (ord_mem _ _).mpr (ξ.2.trans (typein_lt_type _ _))⟩
    obtain ⟨f, rfl⟩ := k1.onto p
    let f0 := (col hE H (Iio a)).e f.1
    have v0 : ZFSet.pair (kp hE H a).toZFSet ξ.1.toZFSet ∈ (pi hE H h.le f0).1 := by
      have := (MainCoitPart.lev_vl _ _ _).mp ((col hE H (Iio s)).vl.mp (k2 f))
      rw [Stages.pt_col hE H h.lt, hp] at this
      rw [Stages.pi_col]; exact this
    have fn : ∀ α ∈ K.1, ∀ β ∈ K.1, ∀ β' ∈ K.1, ZFSet.pair α β ∈ f0.1 → ZFSet.pair α β' ∈ f0.1 → β = β' := by
      intro α hα β hβ β' hβ' m m'
      have up {z : ZFSet.{u}} (hz : z ∈ K.1) : ∃ q, ((col hE H (Iio a)).e q).1 = z ∧ mem hE H (Iio a) q (kap hE H (Iio a)) := by
        have hz : z ∈ ((col hE H (Iio a)).e (kap hE H (Iio a))).1 := by rw [Stages.col_k]; exact hz
        exact Stages.el_col hE H hz
      obtain ⟨x, rfl, hx⟩ := up hα
      obtain ⟨y, rfl, -⟩ := up hβ
      obtain ⟨y', rfl, -⟩ := up hβ'
      obtain ⟨w, -, hw⟩ := f.2.1 x hx
      have := (hw y ((col hE H (Iio a)).vl.mpr ((MainCoitPart.lev_vl _ _ _).mpr m))).trans (hw y' ((col hE H (Iio a)).vl.mpr ((MainCoitPart.lev_vl _ _ _).mpr m'))).symm
      rw [this]
    have mK := K.2
    obtain ⟨g, gm⟩ : ∃ g : Lev (vv hE H a) (dl hE H a), ∀ z, z ∈ g.1 ↔ z ∈ f0.1 ∧ ∃ α ∈ K.1, ∃ β ∈ K.1, z = ZFSet.pair α β :=
      ⟨⟨_, set_mem (P := fun z => ∃ α ∈ K.1, ∃ β ∈ K.1, z = ZFSet.pair α β) (by bqp) f0.2⟩, fun z => by dsimp only; rw [ZFSet.mem_sep]⟩
    have t1 := (Uf.transfer (pi_bdd hE H h.le) (Q := fun _ v => ∀ z ∈ v 0, ∀ α ∈ v 1, ∀ β ∈ v 1, z = ZFSet.pair α β → z ∈ v 2) (by uf) ![f0, K, g]).mp
      fun z hz α hα β hβ e => (gm z).mpr ⟨hz, α, hα, β, hβ, e⟩
    have t2 := (Uf.transfer (pi_bdd hE H h.le) (Q := fun _ v => ∀ α ∈ v 0, ∀ β ∈ v 0, ∀ β' ∈ v 0, ZFSet.pair α β ∈ v 1 → ZFSet.pair α β' ∈ v 1 → β = β') (by uf) ![K, g]).mp
      fun α hα β hβ β' hβ' m m' => fn α hα β hβ β' hβ' ((gm _).mp m).1 ((gm _).mp m').1
    have eK : (pi hE H h.le K).1 = (kp hE H s).toZFSet := congrArg Subtype.val (Stages.pi_kap hE H h.le)
    have ma : (kp hE H a).toZFSet ∈ (pi hE H h.le K).1 := by rw [eK]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Stages.kap_lt hE H h.lt)
    have mx {o : Ordinal.{u}} (ho : o < kp hE H s) : o.toZFSet ∈ (pi hE H h.le K).1 := by rw [eK]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ho
    have v1 : ZFSet.pair (kp hE H a).toZFSet ξ.1.toZFSet ∈ (pi hE H h.le g).1 := t1 _ v0 _ ma _ (mx ξ.2) rfl
    refine ⟨g, ?_, v1, fun ξ' hξ m => Ordinal.toZFSet_injective (t2 _ ma _ (mx hξ) _ (mx ξ.2) m v1)⟩
    obtain ⟨d, hd, m⟩ := Bnd.small_plus T cl g.2 fun z hz => by
      obtain ⟨-, α, hα, β, hβ, rfl⟩ := (gm z).mp hz
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
      obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
      exact pair_lim cl.limit ((ord_mem _ _).mpr ho) ((ord_mem _ _).mpr ho')
    exact lev_mono hd.le m
  choose g g1 g2 g3 using key
  have := Cardinal.mk_le_of_injective (f := fun ξ => (⟨(g ξ).1, g1 ξ⟩ : Lev (vv hE H a) (Bnd.plus (vv hE H a) (kp hE H a)))) fun ξ ξ' e => by
    have e1 : (g ξ).1 = (g ξ').1 := congrArg (fun x : Lev (vv hE H a) (Bnd.plus (vv hE H a) (kp hE H a)) => x.1) e
    have e : g ξ = g ξ' := Subtype.ext e1
    exact Subtype.ext (g3 ξ' ξ.1 ξ.2 (e ▸ g2 ξ))
  have := this.trans (MainCoitPart.Mix.lev_card _ _)
  rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u+1, u}, ← Cardinal.lift_max, Cardinal.lift_le] at this
  exact this
end Lib

/-! ### Maps in L[V'] -/

/-- Well-founded iterates, for the library. -/
theorem wf_lib {κ δ₀ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (hδ : Order.IsSuccLimit δ) (κδ : κ < δ) {c : δ.ToType} (hc : place c = κ) (hE : Order.IsSuccLimit (typeLT δ.ToType))
    (H : NormalAt V (place c) (typeLT δ.ToType)) (W : Type u) [LinearOrder W] [WellFoundedLT W] : WfI hE H W := by
  obtain ⟨K, hK, ex⟩ := limit_iterates_exist κ δ V hδ κδ (long_plain h l δ)
  obtain ⟨N, j, hN⟩ := ex W
  obtain ⟨-, i, -⟩ := toLim hc (type_toType _) hE H K hK hN
  exact ⟨i.wf (wf_all h l hδ K hK W N j hN)⟩

/-- **Maps go down**: for κ ≤ κ' a map of κ onto e < κ⁺ of L[V] is in L[V']. -/
theorem onto_down {κ κ' δ₀ δ' e : Ordinal.{u}} {V V' : Set ZFSet.{u}} (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (h' : NormalFor V' κ' δ') (l' : succL V' κ' ≤ δ') (κκ : κ ≤ κ')
    (he : e < Bnd.plus V κ) : Bnd.OntoV V' κ (Bnd.Od e) := by
  have cl := closed_long h l
  have cl' := closed_long h' l'
  obtain ⟨E, f, hf, f1, f2⟩ := Bnd.onto_iff.mpr he
  let δ₁ : Ordinal.{u} := max (max E (Order.succ e)) (max κ (Bnd.plus V κ)) + ω
  have up {x : Ordinal.{u}} (h : x ≤ max (max E (Order.succ e)) (max κ (Bnd.plus V κ))) : x < δ₁ := h.trans_lt (lt_add_of_pos_right _ omega0_pos)
  have κ1 : κ < δ₁ := up ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c, hc, t, hE, H⟩ := dataL (isSuccLimit_add _ isSuccLimit_omega0) κ1 (long_plain h l δ₁)
  obtain ⟨d, U, j, hj, fix, eq, -⟩ := stage_in hE H (by rw [hc]; exact cl) cl' (by rw [hc]; exact κκ) (by rw [hc, t]; exact (up ((le_max_right _ _).trans (le_max_right _ _))).le) (V' := V')
    fun d => (normal_iff _ _ _).mp (long_plain h' l' d)
  have fix (x : Lev V (typeLT δ₁.ToType)) (hx : x.1 ∈ κ.toZFSet) : (j x).1 = x.1 := fix x (by rw [hc]; exact hx)
  let m : Lev V (typeLT δ₁.ToType) := ⟨e.toZFSet, (ord_mem _ _).mpr (by rw [t]; exact (Order.lt_succ e).trans (up ((le_max_right _ _).trans (le_max_left _ _))))⟩
  let f' : Lev V (typeLT δ₁.ToType) := ⟨f, lev_mono (by rw [t]; exact (up ((le_max_left _ _).trans (le_max_left _ _))).le) hf⟩
  have imf := img_set hj (κ := κ) (by rw [t]; exact κ1.le) fix m f' f1 fun y hy => f2 y (by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy; exact ⟨o, ho, rfl⟩)
  let X : ZFSet.{u} := ZFSet.sep (fun z => ∃ α ∈ κ.toZFSet, ZFSet.pair α z ∈ (j f').1) (j m).1
  have hX (z : ZFSet.{u}) : z ∈ X ↔ ∃ x : Lev V (typeLT δ₁.ToType), x.1 ∈ m.1 ∧ z = (j x).1 := ZFSet.mem_sep.trans (imf z)
  let a : Ordinal.{u} := max d (Order.succ κ) + ω
  have mκ : κ.toZFSet ∈ Lev V' a := (ord_mem _ _).mpr ((Order.lt_succ κ).trans_le ((le_max_right _ _).trans le_self_add))
  have mj (x : Lev V (typeLT δ₁.ToType)) : (j x).1 ∈ Lev V' a := lev_mono ((le_max_left _ _).trans le_self_add) (eq ▸ (j x).2)
  have mf := mj f'
  have mX : X ∈ Lev V' a := by
    haveI : Fact (Order.IsSuccLimit a) := ⟨isSuccLimit_add _ isSuccLimit_omega0⟩
    exact set_mem (P := fun z => ∃ α ∈ κ.toZFSet, ZFSet.pair α z ∈ (j f').1) (by bqp) (mj m)
  have tm : ∀ x ∈ m.1, ∀ y ∈ x, y ∈ m.1 := fun x hx y hy => by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho'.trans ho)
  have cc (x : Lev V (typeLT δ₁.ToType)) (hx : x.1 ∈ m.1) : mos (Cs X) (j x).1 = x.1 := img_mos hj tm hX _ x rfl hx
  -- the map followed by the collapse
  obtain ⟨d', G, hG, kG⟩ := collapse_mem mX
  let a' : Ordinal.{u} := max a d' + ω
  haveI : Fact (Order.IsSuccLimit a') := ⟨isSuccLimit_add _ isSuccLimit_omega0⟩
  have aa : a ≤ a' := (le_max_left _ _).trans le_self_add
  have hG := lev_mono ((le_max_right _ _).trans le_self_add : d' ≤ a') hG
  have mκ := lev_mono aa mκ
  have mf := lev_mono aa mf
  let P (z : ZFSet.{u}) : Prop := ∃ α ∈ κ.toZFSet, ∃ q ∈ G, ZFSet.pair α (p1 q) ∈ (j f').1 ∧ z = ZFSet.pair α (p2 q)
  have mP : ZFSet.sep P (ZFSet.prod κ.toZFSet (im p2 G)) ∈ Lev V' a' := set_mem (P := P) (by bqp)
    ((BF.prod (k := 0) (.cst mκ) (BF.im (h := fun _ z => p2 z) (.cst hG) (by bqp))).into (v := Fin.elim0) fun i => i.elim0)
  have od {o : Ordinal.{u}} (h : o < κ) : o.toZFSet ∈ Lev V (typeLT δ₁.ToType) := (ord_mem _ _).mpr (by rw [t]; exact h.trans κ1)
  have val (α w : ZFSet.{u}) : ZFSet.pair α w ∈ ZFSet.sep P (ZFSet.prod κ.toZFSet (im p2 G)) ↔ α ∈ κ.toZFSet ∧ w ∈ e.toZFSet ∧ ZFSet.pair α w ∈ f := by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨-, α', hα, q, hq, k, e'⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e'
      obtain ⟨p, hp, rfl⟩ := (kG q).mp hq
      obtain ⟨x, hx, rfl⟩ := (hX p).mp hp
      rw [p1_pair] at k
      rw [p2_pair, cc x hx]
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
      refine ⟨hα, hx, (img_pair hj ⟨_, od ho⟩ x f').mpr ?_⟩
      rw [fix ⟨_, od ho⟩ hα]; exact k
    · rintro ⟨hα, hw, k⟩
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
      let x : Lev V (typeLT δ₁.ToType) := ⟨w, lev_transitive _ _ m.2 _ hw⟩
      have hq : ZFSet.pair (j x).1 w ∈ G := (kG _).mpr ⟨_, (hX _).mpr ⟨x, hw, rfl⟩, by rw [cc x hw]⟩
      have k := (img_pair hj ⟨_, od ho⟩ x f').mp k
      rw [fix ⟨_, od ho⟩ hα] at k
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hα, mem_im.mpr ⟨_, hq, (p2_pair _ _).symm⟩⟩, _, hα, _, hq, by rw [p1_pair]; exact k, by rw [p2_pair]⟩
  refine ⟨a', _, mP, fun α y y' k k' => f1 _ _ _ ((val _ _).mp k).2.2 ((val _ _).mp k').2.2, ?_⟩
  rintro _ ⟨o, ho, rfl⟩
  obtain ⟨b, hb, k⟩ := f2 _ ⟨o, ho, rfl⟩
  exact ⟨b, hb, (val _ _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr ho, k⟩⟩

/-- **μ < θ is not mapped onto each e < θ inside L[V']**, for a cardinal θ. -/
theorem no_maps {θ : Cardinal.{u}} {δ' μ : Ordinal.{u}} {V' : Set ZFSet.{u}} (hθ : ℵ₀ ≤ θ) (h' : NormalFor V' θ.ord δ') (l' : succL V' θ.ord ≤ δ') (hμ : μ < θ.ord) :
    ¬ ∀ e < θ.ord, Bnd.OntoV V' μ (Bnd.Od e) := by
  intro all
  choose E f hf f1 f2 using fun e : Iio θ.ord => all e.1 e.2
  let s : Ordinal.{u} := ⨆ e : θ.ord.ToType, E ⟨place e, by have := typein_lt_type (α := θ.ord.ToType) (· < ·) e; rwa [type_toType] at this⟩
  let δ : Ordinal.{u} := max s θ.ord + ω
  have θδ : θ.ord < δ := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ omega0_pos)
  have hδ : Order.IsSuccLimit δ := isSuccLimit_add _ isSuccLimit_omega0
  have sδ : Order.succ s < δ := hδ.succ_lt ((le_max_left _ _).trans_lt (lt_add_of_pos_right _ omega0_pos))
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ θδ (long_plain h' l' δ)
  haveI : ∀ a : Stage θ, WfI hE H (Iio a) := fun a => wf_lib h' l' hδ θδ hc hE H _
  -- a stage where θ moves
  haveI : Nonempty (Stage θ) := ⟨(MainCoit.above_finite hθ (∅ : Finset (Stage θ))).choose⟩
  obtain ⟨a, -, ha⟩ := (wellFounded_lt (α := Stage θ)).has_min univ univ_nonempty
  obtain ⟨b, hb⟩ := MainCoit.above_finite hθ ({a} : Finset (Stage θ))
  have mv : θ.ord < kp hE H b := by
    have := Stages.kap_lt hE H (hb a (Finset.mem_singleton_self a))
    rwa [kp_start hE H fun i => ha i trivial, hc] at this
  let j (x : Lev V' (typeLT δ.ToType)) : Lev (vv hE H b) (dl hE H b) := (col hE H (Iio b)).e (cst hE H (Iio b) x)
  have hj : MainCoitPart.Dir.Bdd V' (vv hE H b) j := cst_bdd hE H (col hE H (Iio b))
  let Θ : Lev V' (typeLT δ.ToType) := ⟨θ.ord.toZFSet, (ord_mem _ _).mpr (by rw [t]; exact θδ)⟩
  let M : Lev V' (typeLT δ.ToType) := ⟨μ.toZFSet, (ord_mem _ _).mpr (by rw [t]; exact hμ.trans θδ)⟩
  let Y : Lev V' (typeLT δ.ToType) := ⟨bx V' s, lev_mono (by rw [t]; exact sδ.le) (bx_mem V' s)⟩
  have jΘ : (j Θ).1 = (kp hE H b).toZFSet := by
    change ((col hE H (Iio b)).e (cst hE H (Iio b) Θ)).1 = _
    rw [cst_kap hE H _ Θ (by rw [hc]), Stages.col_k]
  have jM : (j M).1 = μ.toZFSet := cst_fix hE H b M (by rw [hc]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hμ)
  have tr := (Uf.transfer hj (Q := fun _ v => ∀ e ∈ v 0, ∃ f ∈ v 1, (∀ α ∈ v 2, ∀ ξ ∈ e, ∀ ξ' ∈ e, ZFSet.pair α ξ ∈ f → ZFSet.pair α ξ' ∈ f → ξ = ξ') ∧ ∀ ξ ∈ e, ∃ α ∈ v 2, ZFSet.pair α ξ ∈ f) (by uf) ![Θ, Y, M]).mp (by
    intro e he
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp he
    refine ⟨f ⟨o, ho⟩, mem_bx.mpr (lev_mono ?_ (hf ⟨o, ho⟩)), fun α _ ξ _ ξ' _ k k' => f1 _ _ _ _ k k', fun ξ hξ => ?_⟩
    · obtain ⟨i, hi⟩ := place_onto (A := θ.ord.ToType) (o := o) (by rw [type_toType]; exact ho)
      have := Ordinal.le_iSup (fun e : θ.ord.ToType => E ⟨place e, by have := typein_lt_type (α := θ.ord.ToType) (· < ·) e; rwa [type_toType] at this⟩) i
      exact (le_of_eq (congrArg E (Subtype.ext hi.symm))).trans this
    · obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      obtain ⟨α, hα, k⟩ := f2 ⟨o, ho⟩ _ ⟨x, hx, rfl⟩
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα, k⟩)
  obtain ⟨g, -, g1, g2⟩ := tr θ.ord.toZFSet (by change _ ∈ (j Θ).1; rw [jΘ]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr mv)
  change ∀ α ∈ (j M).1, _ at g1
  change ∀ ξ ∈ _, ∃ α ∈ (j M).1, _ at g2
  rw [jM] at g1 g2
  have g3 (ξ : Iio θ.ord) : ∃ α : Iio μ, ZFSet.pair α.1.toZFSet ξ.1.toZFSet ∈ g := by
    obtain ⟨α, hα, k⟩ := g2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ξ.2)
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
    exact ⟨⟨o, ho⟩, k⟩
  choose q hq using g3
  have := Cardinal.mk_le_of_injective (f := q) fun ξ ξ' e => Subtype.ext (Ordinal.toZFSet_injective (g1 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (q ξ).2) _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ξ.2) _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr ξ'.2) (hq ξ) (by rw [e]; exact hq ξ')))
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, card_ord] at this
  exact absurd this (not_le.mpr (lt_ord.mp hμ))

/-- **κ⁺ of L[V] is below θ**, for κ < θ, θ a cardinal, and long measures V on κ and V' on θ. -/
theorem plus_lt {θ : Cardinal.{u}} {κ δ₀ δ' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (hθ : ℵ₀ ≤ θ) (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (h' : NormalFor V' θ.ord δ') (l' : succL V' θ.ord ≤ δ') (κθ : κ < θ.ord) :
    Bnd.plus V κ < θ.ord := by
  by_contra no
  exact no_maps hθ h' l' κθ fun e he => onto_down h l h' l' κθ.le (he.trans_le (not_lt.mp no))

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.succ_card
#print axioms LogicUnity.CrossRepo.PlainMeas.plus_lt

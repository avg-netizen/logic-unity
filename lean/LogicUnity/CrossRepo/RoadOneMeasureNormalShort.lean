import LogicUnity.CrossRepo.RoadOneMeasureNormalShortCol
import LogicUnity.CrossRepo.RoadOneMeasureInside

/-!
# One measure: a short first level on κ < κ', V normal up to κ⁺ of L[V]

V is a normal measure on κ for a level of length at least κ⁺ of L[V] (`succL V κ`); so it is one for all lengths. V' is a normal measure on κ' at a length from κ'⁺ of L[V'] on.

* **`wf_all`**: the iterates of L_δ[V] along all well-orders are well-founded, for every limit δ, also δ < κ⁺ of L[V].
* **`short_sets`**: for κ ≤ κ' and δ < κ⁺ of L[V], the sets L_δ[V] and V ∩ L_δ[V] are elements of levels of L[V']. In L[V] κ is mapped onto L_δ[V]. A stage of the iteration of a longer level of V is a level of L[V'];
  it contains the image of this map, and so the set X of the images of the elements of L_δ[V]; the collapse of X is L_δ[V] (`collapse_img`).
* **`short_normal`**: so for κ < κ' = θ regular and uncountable the iterate of length θ of L_δ[V] is L_e[V'], κ ↦ θ, and the second level is not moved. No hypothesis on L_δ[V] in L[V'] and none on well-foundedness.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale
open MainCoitPart.Dir.Ale.Stages (WfI col vv dl)
open MainCoitPart.Stg (mos mem_mos)
open MainCoit (Stage)
open Inside

set_option autoImplicit false

universe u

/-! ### The image of a level under a map that keeps bounded formulas -/

section Image
variable {V U : Set ZFSet.{u}} {δ d κ : Ordinal.{u}} {j : Lev V δ → Lev U d} (hj : MainCoitPart.Dir.Bdd V U j)
include hj

theorem img_mem (x y : Lev V δ) : x.1 ∈ y.1 ↔ (j x).1 ∈ (j y).1 := Uf.transfer hj (Q := fun _ v => v 0 ∈ v 1) (by uf) ![x, y]
theorem img_big (x : Lev V δ) : x.1 ∈ V ↔ (j x).1 ∈ U := Uf.transfer hj (Q := fun V v => v 0 ∈ V) (by uf) ![x]

/-- The images of the elements of m, from the image of a map f of κ onto m. -/
theorem img_set (κδ : κ ≤ δ) (fix : ∀ x : Lev V δ, x.1 ∈ κ.toZFSet → (j x).1 = x.1) (m f : Lev V δ) (f1 : ∀ a y y', ZFSet.pair a y ∈ f.1 → ZFSet.pair a y' ∈ f.1 → y = y')
    (f2 : ∀ y ∈ m.1, ∃ a < κ, ZFSet.pair a.toZFSet y ∈ f.1) (z : ZFSet.{u}) :
    (z ∈ (j m).1 ∧ ∃ α ∈ κ.toZFSet, ZFSet.pair α z ∈ (j f).1) ↔ ∃ x : Lev V δ, x.1 ∈ m.1 ∧ z = (j x).1 := by
  have od {a : Ordinal.{u}} (h : a < κ) : a.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr (h.trans_le κδ)
  have pt (a x : Lev V δ) : ZFSet.pair a.1 x.1 ∈ f.1 ↔ ZFSet.pair (j a).1 (j x).1 ∈ (j f).1 := Uf.transfer hj (Q := fun _ v => ZFSet.pair (v 0) (v 1) ∈ v 2) (by uf) ![a, x, f]
  constructor
  · rintro ⟨hz, α, hα, k⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
    let a' : Lev V δ := ⟨_, od ha⟩
    have ea : (j a').1 = a.toZFSet := fix a' hα
    have ex : ∃ y ∈ m.1, ZFSet.pair a'.1 y ∈ f.1 :=
      (Uf.transfer hj (Q := fun _ v => ∃ y ∈ v 0, ZFSet.pair (v 1) y ∈ v 2) (by uf) ![m, a', f]).mpr ⟨z, hz, by change ZFSet.pair (j a').1 z ∈ _; rw [ea]; exact k⟩
    obtain ⟨y, hy, k'⟩ := ex
    let x : Lev V δ := ⟨y, lev_transitive _ _ m.2 _ hy⟩
    have un := (Uf.transfer hj (Q := fun _ v => ∀ y ∈ v 0, ZFSet.pair (v 1) y ∈ v 2 → y = v 3) (by uf) ![m, a', f, x]).mp fun y' _ h => f1 _ _ _ h k'
    exact ⟨x, hy, un z hz (by change ZFSet.pair (j a').1 z ∈ _; rw [ea]; exact k)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, k⟩ := f2 _ hx
    have hα := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
    refine ⟨(img_mem hj x m).mp hx, _, hα, ?_⟩
    have := (pt ⟨_, od ha⟩ x).mp k
    rwa [fix ⟨_, od ha⟩ hα] at this

/-- The collapse of the set of the images of the elements of a transitive set m is m. -/
theorem img_mos {m : Lev V δ} (tm : ∀ x ∈ m.1, ∀ y ∈ x, y ∈ m.1) {X : ZFSet.{u}} (hX : ∀ z, z ∈ X ↔ ∃ x : Lev V δ, x.1 ∈ m.1 ∧ z = (j x).1) (z : ZFSet.{u}) :
    ∀ x : Lev V δ, x.1 = z → z ∈ m.1 → mos (Cs X) (j x).1 = z := by
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    rintro x rfl hx
    ext w
    rw [mem_mos]
    constructor
    · rintro ⟨y, hy, hyX, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (hX y).mp hyX
      have := (img_mem hj x' x).mpr hy
      rw [ih _ this x' rfl hx']; exact this
    · intro hw
      let x' : Lev V δ := ⟨w, lev_transitive _ _ x.2 _ hw⟩
      exact ⟨(j x').1, (img_mem hj x' x).mp hw, (hX _).mpr ⟨x', tm _ hx _ hw, rfl⟩, ih w hw x' rfl (tm _ hx _ hw)⟩
end Image

/-! ### The map of the level into its stages -/

section Lib
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem cst_mem {I : Type u} [LinearOrder I] (x y : Lev V (typeLT A)) : Dir.Ale.mem hE H I (cst hE H I x) (cst hE H I y) ↔ x.1 ∈ y.1 := cst_sat hE H (.mem 0 1 : MainCoitPart.Fm 2) ![x, y]

/-- The first stage is the level itself. -/
theorem start_id {I : Type u} [LinearOrder I] [IsEmpty I] [WfI hE H I] (z : ZFSet.{u}) : ∀ x : Lev V (typeLT A), x.1 = z → ((col hE H I).e (cst hE H I x)).1 = z := by
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    rintro x rfl
    have t := lev_transitive (V := Stages.VI hE H I) (typeLT (Stages.OI hE H I))
    ext w
    constructor
    · intro hw
      obtain ⟨p, hp⟩ := (col hE H I).e.surjective ⟨w, t _ ((col hE H I).e _).2 _ hw⟩
      obtain ⟨y, rfl⟩ := (cst_bijective hE H I).2 p
      have ep : ((col hE H I).e (cst hE H I y)).1 = w := congrArg Subtype.val hp
      rw [← ep] at hw
      have m : y.1 ∈ x.1 := (cst_mem hE H y x).mp (((col hE H I).mem _ _).mpr hw)
      rw [← ep, ih _ m y rfl]; exact m
    · intro hw
      let y : Lev V (typeLT A) := ⟨w, lev_transitive _ _ x.2 _ hw⟩
      have := ((col hE H I).mem (cst hE H I y) (cst hE H I x)).mp ((cst_mem hE H y x).mpr hw)
      have e := ih w hw y rfl
      rw [← e]; exact this

/-- **The elements of κ do not move.** -/
theorem cst_fix {W : Type u} [LinearOrder W] [WellFoundedLT W] [∀ a : W, WfI hE H (Iio a)] (b : W) (x : Lev V (typeLT A)) (hx : x.1 ∈ (place c).toZFSet) :
    ((col hE H (Iio b)).e (cst hE H (Iio b) x)).1 = x.1 := by
  obtain ⟨a, -, ha⟩ := (wellFounded_lt (α := W)).has_min univ ⟨b, trivial⟩
  haveI : IsEmpty (Iio a) := ⟨fun i => ha i.1 trivial i.2⟩
  have k : ∀ y : Lev V (typeLT A), y.1 = (place c).toZFSet → cst hE H (Iio a) y = kap hE H (Iio a) := fun y hy => cl_eq.mpr (AE.mono (ae_of_forall _ fun _ => trivial) fun _ _ => hy)
  refine Stages.col_fix hE H (not_lt.mp (ha b trivial)) x.1 (cst hE H (Iio a) x) (start_id hE H _ x rfl) ?_
  rw [← k ⟨_, (ord_mem _ _).mpr (typein_lt_type _ c)⟩ rfl]
  exact (cst_mem hE H _ _).mpr hx

include hE H in
/-- **A stage of a long level is a level of L[V']**, with the map into it. V' is normal for all lengths. -/
theorem stage_in (hc : Closed (place c)) {κ' : Ordinal.{u}} (cl' : Closed κ') (κκ : place c ≤ κ') (l : MainCoitPart.Bnd.plus V (place c) ≤ typeLT A) {V' : Set ZFSet.{u}} (n' : ∀ d, NormalAt V' κ' d) :
    ∃ (d : Ordinal.{u}) (U : Set ZFSet.{u}) (j : Lev V (typeLT A) → Lev U d), MainCoitPart.Dir.Bdd V U j ∧ (∀ x, x.1 ∈ (place c).toZFSet → (j x).1 = x.1) ∧ Lev U d = Lev V' d ∧ ∀ y ∈ Lev U d, y ∈ U ↔ y ∈ V' := by
  let θ : Cardinal.{u} := Order.succ (2 ^ κ'.card)
  have run (δ' : Ordinal.{u}) (hδ' : Order.IsSuccLimit δ') (κδ' : κ' < δ') (l' : MainCoitPart.Bnd.plus V' κ' ≤ δ') : ∃ (_ : ∀ a : Stage θ, WfI hE H (Iio a)) (a : Stage θ),
      (∀ y ∈ Lev (vv hE H a) (dl hE H a), y ∈ Lev V' δ' → (y ∈ vv hE H a ↔ y ∈ V')) ∧ ∀ d ≤ dl hE H a, d ≤ δ' → Lev (vv hE H a) d = Lev V' d := by
    have t' : typeLT δ'.ToType = δ' := type_toType _
    obtain ⟨c', hc'⟩ := place_onto (A := δ'.ToType) (κδ'.trans_eq t'.symm)
    have card : #(Iio c') = κ'.card := by
      rw [← hc']; exact (card_typein (r := ((· < ·) : δ'.ToType → δ'.ToType → Prop)) c').symm
    obtain ⟨w, b, -, k2, k3⟩ := MainCoitPart.Dir.Ale.Low.level_two_plus hE H (V' := V') (c' := c') (by rw [hc']; exact n' _) hc (by rw [hc']; exact cl') (by rw [hc']; exact κκ) l
      (by rw [hc', t']; exact l') (θ := θ) (by rw [card])
    exact ⟨w, b, by rwa [t'] at k2, by rwa [t'] at k3⟩
  let δ₀ : Ordinal.{u} := max κ' (MainCoitPart.Bnd.plus V' κ') + ω
  obtain ⟨w, -⟩ := run δ₀ (isSuccLimit_add _ isSuccLimit_omega0) ((le_max_left _ _).trans_lt (lt_add_of_pos_right _ omega0_pos)) ((le_max_right _ _).trans le_self_add)
  let s : Ordinal.{u} := ⨆ a : Stage θ, dl hE H a
  obtain ⟨w', b, k2, k3⟩ := run (max s δ₀ + ω) (isSuccLimit_add _ isSuccLimit_omega0)
    (((le_max_left _ _).trans le_self_add).trans_lt ((le_max_right _ _).trans_lt (lt_add_of_pos_right _ omega0_pos))) ((((le_max_right _ _).trans le_self_add).trans (le_max_right _ _)).trans le_self_add)
  have up : dl hE H b ≤ max s δ₀ + ω := ((Ordinal.le_iSup (fun a : Stage θ => dl hE H a) b).trans (le_max_left _ _)).trans le_self_add
  have e := k3 _ le_rfl up
  exact ⟨dl hE H b, vv hE H b, fun x => (col hE H (Iio b)).e (cst hE H (Iio b) x), cst_bdd hE H (col hE H (Iio b)), cst_fix hE H b, e, fun y hy => k2 y hy (lev_mono up (e ▸ hy))⟩
end Lib

/-! ### Plain statements -/

/-- Normal at κ⁺ of L[V] gives κ closed. -/
theorem closed_long {κ δ₀ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) : Closed κ := closed_opow.mpr (kappa_form_plus' κ δ₀ V l h)

/-- Normal at κ⁺ of L[V] is normal at all lengths. -/
theorem long_plain {κ δ₀ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (d : Ordinal.{u}) : NormalFor V κ d := by
  have cl := closed_long h l
  rw [succL_eq] at l
  have p : 0 < MainCoitPart.Bnd.plus V κ := (add_pos_of_pos_of_nonneg (omega0_pos.trans cl.omega_lt) zero_le).trans_le (plus_om cl.omega_lt.le)
  exact (normal_iff _ _ _).mpr (MainCoitPart.Bnd.normal_plus cl ((normal_iff _ _ _).mp h) l (p.trans_le l) d)

/-- **Well-founded iterates at every limit length**, for V normal at κ⁺ of L[V]. -/
theorem wf_all {κ δ₀ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (hδ : Order.IsSuccLimit δ) : WfIterates V κ δ := by
  intro K hK W _ _ N j hN
  have κδ := kap_of K hK
  have all := long_plain h l
  let ν : Cardinal.{u} := Order.succ (max ℵ₀ δ.card)
  have r : ν.IsRegular := isRegular_succ (le_max_left _ _)
  have big : ℵ₀ < ν := Order.lt_succ_of_le (le_max_left _ _)
  have δν : δ < ν.ord := lt_ord.mpr (Order.lt_succ_of_le (le_max_right _ _))
  have lν : Order.IsSuccLimit ν.ord := isSuccLimit_ord big.le
  obtain ⟨c, hc, t, hE, H⟩ := dataL lν (κδ.trans δν) (all ν.ord)
  obtain ⟨c', hc', t', hE', H'⟩ := dataL hδ κδ (all δ)
  haveI : WfI hE H W := by
    obtain ⟨K1, hK1, ex⟩ := limit_iterates_exist κ ν.ord V lν (κδ.trans δν) (all ν.ord)
    obtain ⟨N1, j1, hN1⟩ := ex W
    obtain ⟨-, i, -⟩ := toLim hc t hE H K1 hK1 hN1
    exact ⟨i.wf (iterates_wf κ V ν ν r le_rfl big (all _) K1 hK1 W N1 j1 hN1)⟩
  have w' : WfI hE' H' W := MainCoitPart.Dir.Ale.Low.wf_len hE H hE' H' (hc'.trans hc.symm) (by rw [t, t']; exact δν.le)
  obtain ⟨-, i, -⟩ := toLim hc' t' hE' H' K hK hN
  exact i.symm.wf w'.wf

/-- **A short level of a long V is in L[V']**: V is normal on κ at a length from κ⁺ of L[V] on, V' on κ' ≥ κ at a length from κ'⁺ of L[V'] on. For δ < κ⁺ of L[V] the sets L_δ[V] and V ∩ L_δ[V] are
elements of a level of L[V']. δ need not be a limit. -/
theorem short_sets {κ κ' δ δ₀ δ' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (h' : NormalFor V' κ' δ') (l' : succL V' κ' ≤ δ') (κκ : κ ≤ κ') (lδ : δ < succL V κ) :
    ∃ d, ∃ m ∈ L V' d, ∃ v ∈ L V' d, (∀ z, z ∈ m ↔ z ∈ L V δ) ∧ ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ L V δ := by
  have cl := closed_long h l
  have cl' := closed_long h' l'
  have all := long_plain h l
  rw [succL_eq] at lδ
  have T := MainCoitPart.Bnd.topd_of ((normal_iff V κ 1).mp (all 1)) one_pos
  -- κ is mapped onto the level
  obtain ⟨d0, l0, -, -, -, on, -⟩ := MainCoitPart.Bnd.exists_onto T cl (V := V) (E := κ) (x := ∅) (by simpa using (ord_mem (V := V) κ 0).mpr (omega0_pos.trans cl.omega_lt)) lδ
  obtain ⟨E, f, hf, f1, f2⟩ := on.mono (lev_mono (V := V) l0.le)
  let δ₁ : Ordinal.{u} := max (max E (Order.succ δ)) (max κ (MainCoitPart.Bnd.plus V κ)) + ω
  have up {x : Ordinal.{u}} (h : x ≤ max (max E (Order.succ δ)) (max κ (MainCoitPart.Bnd.plus V κ))) : x < δ₁ := h.trans_lt (lt_add_of_pos_right _ omega0_pos)
  have κ1 : κ < δ₁ := up ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c, hc, t, hE, H⟩ := dataL (isSuccLimit_add _ isSuccLimit_omega0) κ1 (all δ₁)
  obtain ⟨d, U, j, hj, fix, e, ag⟩ := stage_in hE H (by rw [hc]; exact cl) cl' (by rw [hc]; exact κκ) (by rw [hc, t]; exact (up ((le_max_right _ _).trans (le_max_right _ _))).le) (V' := V')
    fun d => (normal_iff _ _ _).mp (long_plain h' l' d)
  let m : Lev V (typeLT δ₁.ToType) := ⟨bx V δ, lev_mono (by rw [t]; exact (up ((le_max_right _ _).trans (le_max_left _ _))).le) (bx_mem V δ)⟩
  let f' : Lev V (typeLT δ₁.ToType) := ⟨f, lev_mono (by rw [t]; exact (up ((le_max_left _ _).trans (le_max_left _ _))).le) hf⟩
  have im := img_set hj (κ := κ) (by rw [t]; exact κ1.le) (fun x hx => fix x (by rw [hc]; exact hx)) m f' f1 fun y hy => f2 y (mem_bx.mp hy)
  -- the set of the images is in L[V']
  let X : ZFSet.{u} := ZFSet.sep (fun z => ∃ α ∈ κ.toZFSet, ZFSet.pair α z ∈ (j f').1) (j m).1
  have hX (z : ZFSet.{u}) : z ∈ X ↔ ∃ x : Lev V (typeLT δ₁.ToType), x.1 ∈ m.1 ∧ z = (j x).1 := ZFSet.mem_sep.trans (im z)
  let a : Ordinal.{u} := max d (Order.succ κ) + ω
  have da : d ≤ a := (le_max_left _ _).trans le_self_add
  have mj (x : Lev V (typeLT δ₁.ToType)) : (j x).1 ∈ Lev V' a := lev_mono da (e ▸ (j x).2)
  have mX : X ∈ Lev V' a := by
    haveI : Fact (Order.IsSuccLimit a) := ⟨isSuccLimit_add _ isSuccLimit_omega0⟩
    have mκ : κ.toZFSet ∈ Lev V' a := (ord_mem _ _).mpr ((Order.lt_succ κ).trans_le ((le_max_right _ _).trans le_self_add))
    have mf := mj f'
    exact set_mem (P := fun z => ∃ α ∈ κ.toZFSet, ZFSet.pair α z ∈ (j f').1) (by bqp) (mj m)
  -- its collapse
  obtain ⟨d', m', hm, v, hv, km, kv⟩ := collapse_img mX
  have tm : ∀ x ∈ m.1, ∀ y ∈ x, y ∈ m.1 := fun x hx y hy => mem_bx.mpr (lev_transitive _ _ (mem_bx.mp hx) _ hy)
  have cc (x : Lev V (typeLT δ₁.ToType)) (hx : x.1 ∈ m.1) : mos (Cs X) (j x).1 = x.1 := img_mos hj tm hX _ x rfl hx
  have el {z : ZFSet.{u}} (hz : z ∈ L V δ) : ∃ x : Lev V (typeLT δ₁.ToType), x.1 ∈ m.1 ∧ x.1 = z := by
    rw [L_eq] at hz
    exact ⟨⟨z, lev_transitive _ _ m.2 _ (mem_bx.mpr hz)⟩, mem_bx.mpr hz, rfl⟩
  have big (x : Lev V (typeLT δ₁.ToType)) : (j x).1 ∈ V' ↔ x.1 ∈ V := (ag _ (j x).2).symm.trans (img_big hj x).symm
  refine ⟨d', m', by rw [L_eq]; exact hm, v, by rw [L_eq]; exact hv, fun z => ?_, fun z => ?_⟩
  · rw [km]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hX p).mp hp
      rw [cc x hx, L_eq]; exact mem_bx.mp hx
    · intro hz
      obtain ⟨x, hx, rfl⟩ := el hz
      exact ⟨_, (hX _).mpr ⟨x, hx, rfl⟩, (cc x hx).symm⟩
  · rw [kv]
    constructor
    · rintro ⟨p, hp, k, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hX p).mp hp
      rw [cc x hx, L_eq]; exact ⟨(big x).mp k, mem_bx.mp hx⟩
    · rintro ⟨k, hz⟩
      obtain ⟨x, hx, rfl⟩ := el hz
      exact ⟨_, (hX _).mpr ⟨x, hx, rfl⟩, (big x).mpr k, (cc x hx).symm⟩

/-- **A short first level on κ < κ', V normal up to κ⁺ of L[V].** V is a normal measure on κ at a length δ₀ from κ⁺ of L[V] on; δ < κ⁺ of L[V] is a limit; θ > κ is regular and uncountable; N is the iterate of L_δ[V]
of length θ. Then N is L_e[V'], with κ ↦ θ, for every V' that is a normal measure on θ at a length from θ⁺ of L[V'] on. Here e depends on the first level only, and the second level is not moved. -/
theorem short_normal (κ δ δ₀ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (h : NormalFor V κ δ₀) (l : succL V κ ≤ δ₀) (hδ : Order.IsSuccLimit δ) (lδ : δ < succL V κ) (r : θ.IsRegular) (hθ : ℵ₀ < θ) (κθ : κ < θ.ord)
    (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (N : Str.{u+1}) (j : (lev V δ).M → N.M) (hN : IsIterate K θ.ord.ToType N j) :
    ∃ e : Ordinal.{u}, Order.IsSuccLimit e ∧ δ ≤ e ∧ θ.ord < e ∧ ∀ (V' : Set ZFSet.{u}) (δ' : Ordinal.{u}), NormalFor V' θ.ord δ' → succL V' θ.ord ≤ δ' →
      ∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet := by
  have δθ : δ < θ.ord := by
    rw [succL_eq] at lδ
    exact (lδ.trans_le MainCoitPart.Bnd.plus_le).trans_le (ord_le_ord.mpr (Order.succ_le_of_lt (lt_ord.mp κθ)))
  obtain ⟨e, e1, e2, e3, k⟩ := short_inside κ δ V θ hδ (long_plain h l δ) r hθ δθ K hK N j hN (wf_all h l hδ K hK _ N j hN)
  exact ⟨e, e1, e2, e3, fun V' δ' h' l' => k V' δ' h' l' (short_sets h l h' l' κθ.le lδ)⟩

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.wf_all
#print axioms LogicUnity.CrossRepo.PlainMeas.short_sets
#print axioms LogicUnity.CrossRepo.PlainMeas.short_normal

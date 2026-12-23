import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp

/-!
# Comparison of two structures L_δ[V], δ a closed limit of closed ordinals

`theta_level`: **θ is regular and uncountable, the structure has fewer than θ functions on κ (for example |δ| < θ), and the iterate along θ is
well-founded. Then it is isomorphic to (L_δ'[C_θ], ∈, C_θ)**, δ' > θ, where C_θ is the family of the subsets of θ that contain a club.
`theta_compare`: so of two such iterates along the same θ one is an initial part of the other one.
δ need not be an epsilon number. These are the theorems of `CoitStepIter` for closed limits of closed ordinals.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Below
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I]

/-- An ordinal of the iterate of the measured structure, as an element of the iterate of L_δ[V]. -/
noncomputable def up (p : (dm hE.lims H).Iter I) : DIter hE.lims H I :=
  cl hE.lims H ⟨fun s => (place ((dm hE.lims H).nm p s).1).toZFSet, by
    obtain ⟨n, f, a, hf, e⟩ := (dm hE.lims H).nm_mem p
    exact ⟨n, _, a, hf, by rw [e]⟩⟩

theorem up_lt {p q : (dm hE.lims H).Iter I} : mem hE.lims H I (up hE H p) (up hE H q) ↔ p < q := by
  have := (dm hE.lims H).el_lt (hf := (dm hE.lims H).nm_mem p) (hg := (dm hE.lims H).nm_mem q)
  rw [(dm hE.lims H).el_nm, (dm hE.lims H).el_nm] at this
  rw [this]
  change Lg hE.lims H I {s | _ ∈ _} ↔ (dm hE.lims H).ae _
  refine iff_of_eq (congrArg _ (Set.ext fun s => ?_))
  exact zmem.trans place_lt

theorem up_el {f : (I → Iio c) → Iio c} (hf : f ∈ (dm hE.lims H).names I) {F : SName c V I} (h : Lg hE.lims H I {s | F.1 s = (place (f s).1).toZFSet}) :
    up hE H ((dm hE.lims H).el f hf) = cl hE.lims H F := by
  refine cl_eq.mpr (AE.mono (AE.inter ((dm hE.lims H).nm_el hf) h) fun s hs => ?_)
  have h1 : (dm hE.lims H).nm ((dm hE.lims H).el f hf) s = f s := hs.1
  have h2 : F.1 s = _ := hs.2
  change (place _).toZFSet = F.1 s
  rw [h1, h2]

/-- A function of L_δ[V] with its values below κ, elsewhere 0. -/
theorem trim (hL : Lims (typeLT A)) {n : ℕ} {f : (Fin n → Iio c) → ZFSet.{u}} (hf : SFun V f) (x₀ : Iio c) :
    ∃ g : (Fin n → Iio c) → Iio c, KF V g ∧ ∀ t, f t ∈ (place c).toZFSet → f t = (place (g t).1).toZFSet := by
  classical
  have ex (t) : ∃ x : Iio c, (f t ∈ (place c).toZFSet → f t = (place x.1).toZFSet) ∧ (f t ∉ (place c).toZFSet → x = x₀) := by
    by_cases h : f t ∈ (place c).toZFSet
    · obtain ⟨x, e⟩ := mem_kap.mp h; exact ⟨x, fun _ => e, fun k => absurd h k⟩
    · exact ⟨x₀, fun k => absurd k h, fun _ => rfl⟩
  choose g h1 h2 using ex
  refine ⟨g, ?_, h1⟩
  refine sfun_of hL (F := fun _ : Fin 1 => f) (fun _ => hf) (typein_lt_type _ c) (fun t => (ord_mem _ _).mpr (place_lt.mpr (g t).2))
    (Q := fun _ v => v 0 ∈ (place c).toZFSet ∧ v 1 = v 0 ∨ ¬ v 0 ∈ (place c).toZFSet ∧ v 1 = (place x₀.1).toZFSet) (fun b hb _ => ?_) fun b _ _ t y _ => ?_
  · have m : (place c).toZFSet ∈ Lev V b := (ord_mem _ _).mpr hb
    exact ((Dl.memc m 0).and (Dl.eq 1 0)).or ((Dl.memc m 0).not.and (Dl.eqc ((ord_mem _ _).mpr ((place_lt.mpr x₀.2).trans hb)) 1))
  · change f t ∈ (place c).toZFSet ∧ y = f t ∨ ¬ f t ∈ (place c).toZFSet ∧ y = _ ↔ _
    by_cases k : f t ∈ (place c).toZFSet
    · rw [← h1 t k]; simp [k]
    · rw [h2 t k]; simp [k]

/-- **Each element of j(κ) is given by a function to κ.** -/
theorem up_onto {p : DIter hE.lims H I} (h : mem hE.lims H I p (cst hE H I (kp V c))) : ∃ q, up hE H q = p := by
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  have h : Lg hE.lims H I {s | f (s ∘ a) ∈ (place c).toZFSet} := h
  obtain ⟨s, hs⟩ := lg_ne hE.lims H h
  obtain ⟨x₀, -⟩ := mem_kap.mp hs
  obtain ⟨g, hg, k⟩ := trim hE.lims hf x₀
  exact ⟨(dm hE.lims H).el (fun s => g (s ∘ a)) ⟨n, g, a, hg, rfl⟩, up_el hE H _ (AE.mono h fun s hs => k _ hs)⟩

theorem up_below (p : (dm hE.lims H).Iter I) : mem hE.lims H I (up hE H p) (cst hE H I (kp V c)) :=
  ae_of_forall _ fun s => zmem.mpr (place_lt.mpr ((dm hE.lims H).nm p s).2)

theorem wf_up (wf : WellFounded (mem hE.lims H I)) : WellFoundedLT ((dm hE.lims H).Iter I) :=
  ⟨Subrelation.wf (fun {p q} (h : p < q) => (up_lt hE H).mpr h) (InvImage.wf (up hE H) wf)⟩

end Below

/-! ### Along θ -/

theorem regr_mem {V : Set ZFSet.{u}} {δ κ : Ordinal.{u}} (LE : Order.IsSuccLimit δ) (hκ : κ < δ) {f : ZFSet.{u}} (hf : f ∈ Lev V δ) : regr κ f ∈ Lev V δ := by
  obtain ⟨b, h1, h2⟩ := lev_lt LE hf
  have m := LE.succ_lt (max_lt h1 hκ)
  let a := Order.succ (max b κ)
  have kb : κ.toZFSet ∈ Lev V a := (ord_mem _ _).mpr ((le_max_right _ _).trans_lt (Order.lt_succ _))
  have fb : f ∈ Lev V a := lev_mono ((le_max_left _ _).trans (Order.le_succ _)) h2
  have t := lev_transitive (V := V) a
  have D : Dl V (Lev V a) 2 fun v => ∃ y : Lev V a, y.1 ∈ (v 0).1 ∧ ZFSet.pair (v 0).1 y.1 ∈ (v 1).1 :=
    Df.ex (Q := fun (v : Fin 2 → Lev V a) (y : Lev V a) => y.1 ∈ (v 0).1 ∧ ZFSet.pair (v 0).1 y.1 ∈ (v 1).1) ((Dl.mem (2 : Fin 3) 0).and (Dl.at t (1 : Fin 3) 0 2))
  obtain ⟨y, hy, k⟩ := Dl.cut (V := V) (a := a) (Q := fun w => w ∈ κ.toZFSet ∧ ∃ y ∈ w, ZFSet.pair w y ∈ f)
    ((Dl.memc kb 0).and ((Df.fix (n := 1) D ⟨f, fb⟩).congr fun v => by
      constructor
      · rintro ⟨y, h1, h2⟩; exact ⟨⟨y, t _ (v 0).2 y h1⟩, h1, h2⟩
      · rintro ⟨y, h1, h2⟩; exact ⟨y.1, h1, h2⟩))
  have : regr κ f = y := ZFSet.ext fun w => mem_regr.trans ((k w).trans (and_iff_right_of_imp fun h => t _ kb w h.1)).symm
  rw [this]; exact lev_mono (LE.succ_lt m).le hy

section Theta
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

include h in
/-- **The number of functions** is below θ if |δ| < θ. -/
theorem dm_size (hA : #A < θ) : (dm hE.lims H).size < θ := by
  let κ₀ : Cardinal.{u} := max #A ℵ₀
  let Ω := κ₀.ord.ToType
  have cΩ : #Ω = κ₀ := by rw [mk_toType, card_ord]
  haveI : Infinite Ω := infinite_iff.mpr (by rw [cΩ]; exact le_max_right _ _)
  obtain ⟨g, hg⟩ := few_lev (Ω := Ω) V (typeLT A) (by rw [cΩ, card_type]; exact le_max_left _ _)
  have key (x : Σ n, (dm hE.lims H).fn n) : ∃ w : Ω, ∀ z, z ∈ g w ↔ ∃ s, z = ZFSet.pair (otup (pl c s)) (place (x.2.1 s).1).toZFSet := by
    obtain ⟨y, hy, k⟩ := x.2.2
    obtain ⟨w, rfl⟩ := hg hy
    exact ⟨w, k⟩
  choose i hi using key
  have inj : Function.Injective fun x : Σ n, (dm hE.lims H).fn n => (x.1, i x) := by
    rintro ⟨n, f, hf⟩ ⟨n', f', hf'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    have : f = f' := by
      funext s
      have m := (hi ⟨n, f, hf⟩ _).mpr ⟨s, rfl⟩
      rw [e] at m
      obtain ⟨s', k⟩ := (hi ⟨n, f', hf'⟩ _).mp m
      obtain ⟨k1, k2⟩ := ZFSet.pair_inj.mp k
      have es : s = s' := by
        funext j
        exact Subtype.ext (place_inj (congrFun (otup_inj k1) j))
      subst es
      exact Subtype.ext (place_inj (Ordinal.toZFSet_injective k2))
    subst this; rfl
  refine (mk_le_of_injective (β := ULift.{u} ℕ × Ω) (f := fun x => (⟨x.1⟩, i x)) fun x y e => inj ?_).trans_lt ?_
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg ULift.down e1) e2
  · rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, cΩ]
    exact mul_lt_of_lt h.le (by simpa using h) (max_lt hA h)

include r h in
/-- **Theorem.** The iterate along θ is a level over the club filter. -/
theorem theta_level (small : (dm hE.lims H).size < θ) (wf : WellFounded (mem hE.lims H (Stage θ))) :
    ∃ δ' : Ordinal.{u}, LimC δ' ∧ typeLT A ≤ δ' ∧ θ.ord < δ' ∧ NormalAt (clubZ θ) θ.ord δ' ∧ Nonempty (Str.Iso (dS hE.lims H (Stage θ)) (levZ (clubZ θ) δ')) := by
  let M := dm hE.lims H
  haveI : WellFoundedLT (M.Iter (Stage θ)) := wf_up hE H wf
  obtain ⟨δ', κ', V', e, h1, h2, h3, hV, h4, h5, h6, h7⟩ := iterate_map hE H (Stage θ) wf
  -- the ordinal of an element below κ'
  have ex (p : M.Iter (Stage θ)) : ∃ o < κ', (e (up hE H p)).1 = o.toZFSet := by
    have := (h5 _ _).mp (up_below hE H p)
    rw [h7] at this
    obtain ⟨o, ho, k⟩ := Ordinal.mem_toZFSet_iff.mp this
    exact ⟨o, ho, k.symm⟩
  choose o ho eo using ex
  have olt {p q} : o p < o q ↔ p < q := by
    rw [← up_lt hE H, h5, eo, eo, zmem]
  have onto {x : Ordinal.{u}} (hx : x < κ') : ∃ p, o p = x := by
    have m : x.toZFSet ∈ Lev V' δ' := (ord_mem _ _).mpr (hx.trans h3)
    obtain ⟨q, hq⟩ := e.surjective ⟨_, m⟩
    have hq : (e q).1 = x.toZFSet := congrArg Subtype.val hq
    obtain ⟨p, rfl⟩ := up_onto hE H (p := q) ((h5 _ _).mpr (by rw [hq, h7]; exact zmem.mpr hx))
    exact ⟨p, Ordinal.toZFSet_injective ((eo p).symm.trans hq)⟩
  have opos (p : M.Iter (Stage θ)) : o p = M.pos p := by
    induction p using WellFoundedLT.induction with
    | ind p ih =>
      rcases lt_trichotomy (o p) (M.pos p) with l | l | l
      · obtain ⟨q, hq⟩ := M.pos_onto (l.trans (typein_lt_type (α := M.Iter (Stage θ)) (· < ·) p))
        have hqp : q < p := M.pos_lt.mp (hq ▸ l)
        exact absurd (olt.mpr hqp) (by rw [ih q hqp, hq]; exact lt_irrefl _)
      · exact l
      · obtain ⟨q, hq⟩ := onto (l.trans (ho p))
        have hqp : q < p := olt.mp (hq ▸ l)
        exact absurd (M.pos_lt.mpr hqp) (by rw [← ih q hqp, hq]; exact lt_irrefl _)
  have ek : κ' = θ.ord := by
    rw [← M.height_eq h small]
    refine le_antisymm (le_of_forall_lt fun x hx => ?_) (le_of_forall_lt fun x hx => ?_)
    · obtain ⟨p, rfl⟩ := onto hx
      rw [opos]; exact typein_lt_type (α := M.Iter (Stage θ)) (· < ·) p
    · obtain ⟨p, rfl⟩ := M.pos_onto hx
      rw [← opos]; exact ho p
  subst ek
  -- the measure is the club filter
  have agree : ∀ x ∈ Lev V' δ', x ∈ V' ↔ x ∈ clubZ θ := by
    intro x hx
    obtain ⟨p, hp⟩ := e.surjective ⟨x, hx⟩
    have hp : (e p).1 = x := congrArg Subtype.val hp
    by_cases hs : x ⊆ θ.ord.toZFSet
    swap
    · exact ⟨fun k => absurd (h4.sub x k) hs, fun k => absurd k.1 hs⟩
    obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
    let G : SName c V (Stage θ) := ⟨fun s => f (s ∘ a), n, f, a, hf, rfl⟩
    -- almost all values are subsets of κ
    have sub : Lg hE.lims H (Stage θ) {s | f (s ∘ a) ⊆ (place c).toZFSet} := by
      have b : Bd.{u+1} 2 fun S x => ∀ z, S.E z (x 0) → S.E z (x 1) := by bdf
      refine (los_bd hE H b ![G, ⟨fun _ => (place c).toZFSet, cst_mem_name hE.lims (kp V c).2⟩]).mp fun z hz => ?_
      refine (h5 _ _).mpr ?_
      have k1 : (e z).1 ∈ x := by rw [← hp]; exact (h5 _ _).mp hz
      have := hs k1
      rw [← h7] at this; exact this
    let R : Set (Fin (n+1) → Iio c) := {t | (place (t (Fin.last n)).1).toZFSet ∈ f (t ∘ Fin.castSucc)}
    have hR : R ∈ M.rel (n+1) :=
      rl_of hE.lims (F := ![fun t => (place (t (Fin.last n)).1).toZFSet, fun t => f (t ∘ Fin.castSucc)])
        (Fin.forall_fin_two.mpr ⟨sfun_co hE.lims _, hf.re hE.lims _⟩) (Q := fun v => v 0 ∈ v 1) fun b => Dl.mem 0 1
    have inR (t : Fin n → Iio c) (y : Iio c) : sn t y ∈ R ↔ (place y.1).toZFSet ∈ f t := by
      change (place (sn t y (Fin.last n)).1).toZFSet ∈ f (sn t y ∘ Fin.castSucc) ↔ _
      have e1 : sn t y (Fin.last n) = y := Fin.snoc_last ..
      have e2 : sn t y ∘ Fin.castSucc = t := funext fun i => Fin.snoc_castSucc (α := fun _ => Iio c) ..
      rw [e1, e2]
    have sh : M.shadow R a = {o : Ordinal.{u} | o.toZFSet ∈ x} := by
      have key (p : M.Iter (Stage θ)) : p ∈ M.Sect R a ↔ (o p).toZFSet ∈ x := by
        rw [← eo, ← hp, ← h5]
        change M.ae _ ↔ Lg hE.lims H _ _
        exact iff_of_eq (congrArg _ (Set.ext fun s => inR _ _))
      ext y
      constructor
      · rintro ⟨p, hp', rfl⟩; rw [← opos]; exact (key p).mp hp'
      · intro hy
        obtain ⟨p, rfl⟩ := onto (zmem.mp (hs hy))
        exact ⟨p, (key p).mpr hy, (opos p).symm⟩
    have lar : M.Large R a ↔ x ∈ V' := by
      rw [← hp, ← h6]
      change M.ae {s | {y | sn (s ∘ a) y ∈ R} ∈ dfil hE.lims H} ↔ Lg hE.lims H _ {s | f (s ∘ a) ∈ V}
      have one (s : Stage θ → Iio c) (hs : f (s ∘ a) ⊆ (place c).toZFSet) : {y | sn (s ∘ a) y ∈ R} ∈ dfil hE.lims H ↔ f (s ∘ a) ∈ V := by
        rw [mem_dfil hE.lims H (RL.sec hE.lims hR (s ∘ a))]
        have : zs c {y | sn (s ∘ a) y ∈ R} = f (s ∘ a) := by
          ext z
          rw [mem_zs]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact (inR _ _).mp hy
          · intro hz
            obtain ⟨y, rfl⟩ := mem_kap.mp (hs hz)
            exact ⟨y, (inR _ _).mpr hz, rfl⟩
        rw [this]
      exact ⟨fun k => AE.mono (AE.inter k sub) fun s hs => (one s hs.2).mp hs.1, fun k => AE.mono (AE.inter k sub) fun s hs => (one s hs.2).mpr hs.1⟩
    rw [← lar, M.large_iff_club a hR r h small, sh]
    exact ⟨fun k => ⟨hs, k⟩, fun k => k.2⟩
  have eL : Lev V' δ' = Lev (clubZ θ) δ' := Stg.lev_congr agree δ' le_rfl
  refine ⟨δ', h1, h2, h3, ?_, ⟨⟨e.trans (Equiv.setCongr eL), h5, fun p => (h6 p).trans (agree _ (e p).2)⟩⟩⟩
  have LE := h1.1.limit
  have fwd {x} (k : x ∈ V') : x ∈ clubZ θ := (agree x (hV k)).mp k
  have back {x} (hx : x ∈ Lev (clubZ θ) δ') (k : x ∈ clubZ θ) : x ∈ V' := (agree x (eL ▸ hx)).mpr k
  have h0 : (∅ : ZFSet.{u}) ∈ Lev (clubZ θ) δ' := by
    have := (ord_mem (V := clubZ θ) δ' 0).mpr (pos_of_gt h3)
    rwa [Ordinal.toZFSet_zero] at this
  refine ⟨fun x k => k.1, fun k => h4.empty (back h0 k), fun x hx y hy k k' => ?_, fun x hx k => ?_, fun a ha => fwd (h4.tail a ha), fun f hf k k' => ?_⟩
  · exact fwd (h4.inter x (eL ▸ hx) y (eL ▸ hy) (back hx k) (back hy k'))
  · exact (h4.ultra x (eL ▸ hx) k).imp fwd fwd
  · obtain ⟨a, ha, l⟩ := h4.normal f (eL ▸ hf) k (back (regr_mem LE h3 hf) k')
    exact ⟨a, ha, fwd l⟩

include r h in
/-- **Theorem.** (L_δ[V], ∈, V) and (L_ε[W], ∈, W), where δ and ε are closed limits of closed ordinals and V, W are normal for the sets and functions
in these levels; θ is regular, uncountable and larger than |δ| and |ε|; the iterates along θ are well-founded. Then one of the iterates is isomorphic
to an initial part of the other one. -/
theorem theta_compare {B : Type u} [LinearOrder B] [WellFoundedLT B] {d : B} {W : Set ZFSet.{u}} (hE' : LimC (typeLT B)) (H' : NormalAt W (place d) (typeLT B))
    (hA : #A < θ) (hB : #B < θ) (wf : WellFounded (mem hE.lims H (Stage θ))) (wf' : WellFounded (mem hE'.lims H' (Stage θ))) :
    (∃ j : (dS hE.lims H (Stage θ)).M → (dS hE'.lims H' (Stage θ)).M, Str.Init j) ∨ ∃ j : (dS hE'.lims H' (Stage θ)).M → (dS hE.lims H (Stage θ)).M, Str.Init j := by
  obtain ⟨E, -, -, -, -, ⟨i⟩⟩ := theta_level hE H r h (dm_size hE H h hA) wf
  obtain ⟨E', -, -, -, -, ⟨i'⟩⟩ := theta_level hE' H' r h (dm_size hE' H' h hB) wf'
  rcases le_total E E' with l | l
  · exact .inl ⟨_, (levZ_init (clubZ θ) l).comp i i'.symm⟩
  · exact .inr ⟨_, (levZ_init (clubZ θ) l).comp i' i.symm⟩

end Theta
end Dir
end LogicUnity.CrossRepo.MainCoitPart

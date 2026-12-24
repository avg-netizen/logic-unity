import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleMaps
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeTail

/-!
# Agreement of the stages of two structures on a club, for each limit δ

The results of `CoitAgreeTail`. `tail_iff`: at a limit b the predicate V_b is given by the tails of the points κ_a. `stage_iso_eq`: δ', κ', V' depend on the order type of I only.
`wf_theta`: M_θ is well-founded if all M_a, a < θ, are. `kap_theta`: κ_a < θ for a < θ. `agree_club`: **for two structures and a regular θ > |δ|, |δ'|, ℵ₀ there is a club of λ < θ with
κ_λ = λ = κ'_λ, where V_λ and V'_λ agree on the common sets, so that one of N_λ, N'_λ is an initial part of the other one.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.Stages
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert
open MainCoitPart.Stg (il ir sm il_mono ir_mono sm_mono sum_cases sm_comp tp tp_mono tp_onto theta_absorb bd_at bd_tr ord_trans iso_id iso_len seq_lt cof_theta theta_bound seq_close Norm wt tpI pl_lt pl_onto lev_common)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Tail
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W]
variable [wf : ∀ a : W, WfI hE H (Iio a)]

/-- Each element of N_b comes from an earlier stage. -/
theorem pi_onto {b : W} (mn : ¬ IsMin b) (sc : ∀ a, ¬ a ⋖ b) (y : Lev (vv hE H b) (dl hE H b)) : ∃ a, ∃ h : a < b, ∃ x, pi hE H h.le x = y := by
  obtain ⟨p, rfl⟩ := exists_col hE H y
  obtain ⟨a, h, x, rfl⟩ := (iter_isIter hE H W).lim_onto b mn sc p
  exact ⟨a, h, _, pi_col hE H h.le x⟩

/-- **The tails of the critical points decide the predicate at a limit.** -/
theorem tail_iff {b : W} (mn : ¬ IsMin b) (sc : ∀ a, ¬ a ⋖ b) (y : Lev (vv hE H b) (dl hE H b)) (hy : y.1 ⊆ (kp hE H b).toZFSet) :
    ∃ a < b, ∀ d, a ≤ d → d < b → (y.1 ∈ vv hE H b ↔ (kp hE H d).toZFSet ∈ y.1) := by
  obtain ⟨a, h, x, rfl⟩ := pi_onto hE H mn sc y
  refine ⟨a, h, fun d ad db => ?_⟩
  have sub : (pi hE H ad x).1 ⊆ (kp hE H d).toZFSet := by
    intro z hz
    have hz' : z ∈ Lev (vv hE H d) (dl hE H d) := lev_transitive _ _ (pi hE H ad x).2 _ hz
    have h1 := (pi_mem hE H db.le ⟨z, hz'⟩ (pi hE H ad x)).mpr hz
    rw [pi_trans] at h1
    have h2 := hy h1
    rw [show (kp hE H b).toZFSet = (kl hE H b).1 from rfl, ← pi_kap hE H db.le] at h2
    exact (pi_mem hE H db.le ⟨z, hz'⟩ (kl hE H d)).mp h2
  have k := pred_iff hE H db (pi hE H ad x)
  rw [pi_trans] at k
  rw [← pi_trans hE H ad db.le x, pi_big, k, pi_trans]
  exact ⟨fun h => h.2, fun h => ⟨sub, h⟩⟩

end Tail

section Order
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- Well-foundedness said with the ordinals, or with the sets. -/
theorem wf_set [WfI hE H I] : WellFounded (mem hE H I) :=
  (col hE H I).wf (InvImage.wf (fun x : Lev (VI hE H I) (typeLT (OI hE H I)) => x.1) ZFSet.mem_wf)

theorem wf_iso (r : I ≃o J) [WfI hE H I] : WfI hE H J := by
  obtain ⟨i, -⟩ := iso_of_surj hE H r.strictMono r.surjective
  exact ⟨i.symm.wf (wf_set hE H)⟩

/-- **δ', κ' and V' depend on the order type only.** -/
theorem stage_iso_eq (r : I ≃o J) [WfI hE H I] [WfI hE H J] :
    typeLT (OI hE H I) = typeLT (OI hE H J) ∧ place (cI hE H I) = place (cI hE H J) ∧ VI hE H I = VI hE H J := by
  obtain ⟨i, hi⟩ := iso_of_surj hE H r.strictMono r.surjective
  let k : Iso (levZ (VI hE H I) (typeLT (OI hE H I))) (levZ (VI hE H J) (typeLT (OI hE H J))) := ((col hE H I).symm.trans i).trans (col hE H J)
  have ek : k.e (Ale.kp (VI hE H I) (cI hE H I)) = Ale.kp (VI hE H J) (cI hE H J) := by
    change (col hE H J).e (i.e ((col hE H I).e.symm _)) = _
    rw [col_symm_kap, hi, ← col_kap]; rfl
  have kv {V V' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (k : Iso (levZ V d) (levZ V' d')) (h : ∀ y ∈ V, y ∈ Lev V d) : V ⊆ V' := fun y hy => by
    have := (k.big ⟨y, h y hy⟩).mp hy
    change (k.e _).1 ∈ V' at this
    rwa [iso_id k] at this
  refine ⟨iso_len k, ?_, subset_antisymm (kv k fun y => stV_lev hE H I) (kv k.symm fun y => stV_lev hE H J)⟩
  have h1 := iso_id k (Ale.kp (VI hE H I) (cI hE H I))
  rw [ek] at h1
  exact (Ordinal.toZFSet_injective h1).symm

end Order

section Theta
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **A limit of uncountable cofinality keeps well-foundedness.** -/
theorem wf_limit {W : Type u} [LinearOrder W] [WellFoundedLT W] {b : W} (mn : ¬ IsMin b) (sc : ∀ a, ¬ a ⋖ b) (hb : ∀ f : ℕ → W, (∀ n, f n < b) → ∃ a < b, ∀ n, f n ≤ a)
    (wf : ∀ a < b, WfI hE H (Iio a)) : WfI hE H (Iio b) := by
  refine ⟨?_⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  choose f hf y hy using fun n => (iter_isIter hE H W).lim_onto b mn sc (x n)
  obtain ⟨a, ha, l⟩ := hb f hf
  have := wf a ha
  have w := wf_set hE H (I := Iio a)
  rw [wellFounded_iff_isEmpty_descending_chain] at w
  refine w.false ⟨fun n => mp hE H (l n) (y n), fun n => (map_mem hE H (incl_mono ha.le) _ _).mp ?_⟩
  have e (n) : map hE H (incl_mono ha.le) (mp hE H (l n) (y n)) = x n := (mp_trans hE H (l n) ha.le (y n)).trans (hy n)
  rw [e, e]; exact hx n

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) [wf : ∀ a : Stage θ, WfI hE H (Iio a)]
include r h wf

theorem wf_top (a : WithTop (Stage θ)) : WfI hE H (Iio a) := by
  have fin (a : Stage θ) : WfI hE H (Iio (a : WithTop (Stage θ))) := wf_iso hE H (wt a)
  induction a with
  | coe a => exact fin a
  | top =>
    obtain ⟨a₀, -⟩ := theta_bound r h fun _ => (place_onto (A := Stage θ) (o := 0) (by
      rw [Ordinal.type_toType]; exact ord_pos.mpr (aleph0_pos.trans h))).choose
    refine wf_limit hE H (not_isMin_iff.mpr ⟨a₀, WithTop.coe_lt_top _⟩) (fun d hd => ?_) (fun f hf => ?_) fun d hd => ?_
    · obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.mp hd.lt.ne
      obtain ⟨e, he⟩ := theta_bound r h fun _ => d
      exact hd.2 (WithTop.coe_lt_coe.mpr (he 0)) (WithTop.coe_lt_top e)
    · choose g hg using fun n => WithTop.ne_top_iff_exists.mp (hf n).ne
      obtain ⟨e, he⟩ := theta_bound r h g
      exact ⟨e, WithTop.coe_lt_top e, fun n => by rw [← hg]; exact (WithTop.coe_lt_coe.mpr (he n)).le⟩
    · obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.mp hd.ne
      exact fin d

/-- **M_θ is well-founded if the earlier iterates are.** -/
theorem wf_theta : WfI hE H (Stage θ) :=
  have := wf_top hE H r h (⊤ : WithTop (Stage θ))
  wf_iso hE H (tpI (Stage θ)).symm

omit wf in
/-- The image of κ in M_θ is θ. -/
theorem place_theta (hA : #A < θ) [WfI hE H (Stage θ)] : place (cI hE H (Stage θ)) = θ.ord := by
  obtain ⟨δ', h1, h2, h3, h4, ⟨k⟩, -⟩ := theta_level hE H r h (dm_size hE H h hA) (WfI.wf (hE := hE) (H := H) (I := Stage θ))
  have full {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (N : NormalAt V κ δ) (l : κ < δ) : κ.toZFSet ∈ V := by
    have h0 : (∅ : ZFSet.{u}) ∈ Lev V δ := by
      have := (ord_mem (V := V) δ 0).mpr (zero_le.trans_lt l)
      rwa [Ordinal.toZFSet_zero] at this
    have := (N.ultra ∅ h0 (ZFSet.empty_subset _)).resolve_left N.empty
    rwa [show κ.toZFSet \ ∅ = κ.toZFSet from ZFSet.ext fun z => by simp] at this
  let i : Iso (levZ (VI hE H (Stage θ)) (typeLT (OI hE H (Stage θ)))) (levZ (clubZ θ) δ') := (col hE H (Stage θ)).symm.trans k
  have go {V V' : Set ZFSet.{u}} {d d' κ κ' : Ordinal.{u}} (i : Iso (levZ V d) (levZ V' d')) (N : NormalAt V κ d) (l : κ < d) (N' : NormalAt V' κ' d') : κ ≤ κ' := by
    have h5 := (i.big ⟨κ.toZFSet, (ord_mem _ _).mpr l⟩).mp (full N l)
    change (i.e _).1 ∈ V' at h5
    rw [iso_id i] at h5
    exact le_of_forall_lt fun x hx => Cld.ozm.mp (N'.sub _ h5 (Cld.ozm.mpr hx))
  exact le_antisymm (go i (norI hE H _) (typein_lt_type _ _) h4) (go i.symm h4 h3 (norI hE H _))

/-- **κ_a < θ for a < θ.** -/
theorem kap_theta (hA : #A < θ) (a : Stage θ) : kp hE H a < θ.ord := by
  have w := wf_top hE H r h
  have w' := wf_theta hE H r h
  have e1 := (stage_iso_eq hE H (wt a)).2.1
  have e2 := (stage_iso_eq hE H (tpI (Stage θ))).2.1
  have k := kap_lt hE H (WithTop.coe_lt_top a)
  rw [show kp hE H a = place (cI hE H (Iio a)) from rfl, e1]
  refine k.trans_eq (e2.symm.trans ?_)
  exact place_theta hE H r h hA

end Theta

/-! ### Agreement on a club -/

section Kap
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {θ : Cardinal.{u}} [wf : ∀ a : Stage θ, WfI hE H (Iio a)]

open Classical in
/-- The critical points as a function on the ordinals below θ. -/
noncomputable def kn (o : Ordinal.{u}) : Ordinal.{u} := if h : o < θ.ord then kp hE H (pl_onto h).choose else o

theorem kn_place (a : Stage θ) : kn hE H (θ := θ) (place a) = kp hE H a := by
  rw [kn, dif_pos (pl_lt a)]
  exact congrArg _ (place_inj (pl_onto (pl_lt a)).choose_spec)

theorem kn_norm : Norm θ.ord (kn hE H (θ := θ)) where
  mono x y l hy := by
    obtain ⟨b, rfl⟩ := pl_onto hy
    obtain ⟨a, rfl⟩ := pl_onto (l.trans hy)
    rw [kn_place, kn_place]; exact kap_lt hE H (place_lt.mp l)
  cont b hb pos lim x hx := by
    obtain ⟨b, rfl⟩ := pl_onto hb
    rw [kn_place] at hx
    obtain ⟨z, ez⟩ := pl_onto (pos.trans hb)
    obtain ⟨a, ha, k⟩ := kap_lim hE H (not_isMin_iff.mpr ⟨z, place_lt.mp (by rw [ez]; exact pos)⟩) (fun a h => by
      obtain ⟨d, h1, h2⟩ := lim _ (place_lt.mpr h.lt)
      obtain ⟨d, rfl⟩ := pl_onto (h1.trans hb)
      exact h.2 (place_lt.mp h2) (place_lt.mp h1)) hx
    exact ⟨place a, place_lt.mpr ha, by rwa [kn_place]⟩
end Kap

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {θ : Cardinal.{u}} [wf : ∀ a : Stage θ, WfI hE H (Iio a)] [wf' : ∀ a : Stage θ, WfI hE' H' (Iio a)]

/-- The limits λ < θ of common fixed points μ = κ_μ = κ'_μ. -/
def agr : Set Ordinal.{u} := {l | l < θ.ord ∧ 0 < l ∧ ∀ o < l, ∃ m < l, o < m ∧ kn hE H (θ := θ) m = m ∧ kn hE' H' (θ := θ) m = m}

/-- **At such λ both critical points are λ, and the measures agree on the common sets.** λ may have countable cofinality. -/
theorem agree_at (a : Stage θ) (ha : place a ∈ agr hE H hE' H' (θ := θ)) : kp hE H a = place a ∧ kp hE' H' a = place a ∧
    ∀ y ∈ Lev (vv hE H a) (dl hE H a), y ∈ Lev (vv hE' H' a) (dl hE' H' a) → (y ∈ vv hE H a ↔ y ∈ vv hE' H' a) := by
  obtain ⟨-, pos, lim⟩ := ha
  have f1 : kp hE H a = place a := by
    rw [← kn_place]; exact (kn_norm hE H).fix (pl_lt a) pos fun x hx => by
      obtain ⟨m, h1, h2, h3, -⟩ := lim x hx; exact ⟨m, h1, h2, h3.trans_lt h1⟩
  have f2 : kp hE' H' a = place a := by
    rw [← kn_place]; exact (kn_norm hE' H').fix (pl_lt a) pos fun x hx => by
      obtain ⟨m, h1, h2, -, h3⟩ := lim x hx; exact ⟨m, h1, h2, h3.trans_lt h1⟩
  refine ⟨f1, f2, fun y hy hy' => ?_⟩
  by_cases sub : y ⊆ (place a).toZFSet
  · have mn : ¬ IsMin a := by
      obtain ⟨z, ez⟩ := pl_onto (pos.trans (pl_lt a))
      exact not_isMin_iff.mpr ⟨z, place_lt.mp (by rw [ez]; exact pos)⟩
    have sc (d : Stage θ) : ¬ d ⋖ a := fun h => by
      obtain ⟨m, h1, h2, -⟩ := lim _ (place_lt.mpr h.lt)
      obtain ⟨m, rfl⟩ := pl_onto (h1.trans (pl_lt a))
      exact h.2 (place_lt.mp h2) (place_lt.mp h1)
    obtain ⟨d, h1, k1⟩ := tail_iff hE H mn sc ⟨y, hy⟩ (by rw [f1]; exact sub)
    obtain ⟨d', h1', k1'⟩ := tail_iff hE' H' mn sc ⟨y, hy'⟩ (by rw [f2]; exact sub)
    obtain ⟨m, h2, h3, e, e'⟩ := lim (max (place d) (place d')) (max_lt (place_lt.mpr h1) (place_lt.mpr h1'))
    obtain ⟨m, rfl⟩ := pl_onto (h2.trans (pl_lt a))
    rw [kn_place] at e e'
    refine (k1 m (place_lt.mp ((le_max_left _ _).trans_lt h3)).le (place_lt.mp h2)).trans ?_
    rw [e]
    have := k1' m (place_lt.mp ((le_max_right _ _).trans_lt h3)).le (place_lt.mp h2)
    rw [e'] at this; exact this.symm
  · exact ⟨fun k => absurd (f1 ▸ (norI hE H (Iio a)).sub y k) sub, fun k => absurd (f2 ▸ (norI hE' H' (Iio a)).sub y k) sub⟩

/-- **So the shorter one of the two stages at λ is an initial part of the other one.** -/
theorem levels_at (a : Stage θ) (ha : place a ∈ agr hE H hE' H' (θ := θ)) (d : Ordinal.{u}) (h : d ≤ dl hE H a) (h' : d ≤ dl hE' H' a) :
    Lev (vv hE H a) d = Lev (vv hE' H' a) d := lev_common (agree_at hE H hE' H' a ha).2.2 d h h'

/-- An ordinal of uncountable cofinality that is closed under a ↦ κ_a, κ'_a is such a λ. -/
theorem agr_of_cof {l : Ordinal.{u}} (hl : l < θ.ord) (hc : ℵ₀ < l.cof) (cl : ∀ a : Stage θ, place a < l → kp hE H a < l ∧ kp hE' H' a < l) :
    l ∈ agr hE H hE' H' (θ := θ) := by
  have ls : Order.IsSuccLimit l := Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans hc)
  refine ⟨hl, ls.bot_lt, fun o ho => (kn_norm hE H).common (kn_norm hE' H') hl.le hc (fun o ho => ?_) (fun o ho => ?_) ho⟩ <;>
  obtain ⟨a, rfl⟩ := pl_onto (ho.trans hl) <;> rw [kn_place]
  · exact (cl a ho).1
  · exact (cl a ho).2

/-- **These λ form a club in θ.** θ is regular and uncountable, |δ|, |δ'| < θ, and all stages below θ are well-founded. -/
theorem agr_club (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) : MainCoit.ClubIn θ (agr hE H hE' H' (θ := θ)) := by
  have hc := cof_theta r h
  have fixed (o) (ho : o < θ.ord) := (kn_norm hE H (θ := θ)).common (kn_norm hE' H') le_rfl hc (fun o ho => by
    obtain ⟨a, rfl⟩ := pl_onto ho; rw [kn_place]; exact kap_theta hE H r h hA a) (fun o ho => by
    obtain ⟨a, rfl⟩ := pl_onto ho; rw [kn_place]; exact kap_theta hE' H' r h hB a) ho
  refine ⟨fun l hl => hl.1, ?_, ?_⟩
  · intro t ht ne _ x hx
    by_cases xt : x ∈ t
    · exact ht xt
    have strict (y) (hy : y ∈ t) : y < x := lt_of_le_of_ne (hx.1 hy) fun e => xt (e ▸ hy)
    obtain ⟨y0, h0⟩ := ne
    refine ⟨x.2, (ht h0).2.1.trans (strict _ h0), fun o ho => ?_⟩
    obtain ⟨y, hy, oy⟩ : ∃ y ∈ t, o < y.1 := by
      by_contra k; push Not at k
      exact absurd (hx.2 (show (⟨o, lt_trans ho x.2⟩ : Iio θ.ord) ∈ upperBounds t from fun y hy => k y hy)) (not_le.mpr ho)
    obtain ⟨m, h1, h2⟩ := (ht hy).2.2 o oy
    exact ⟨m, h1.trans (strict y hy), h2⟩
  · intro o
    choose! g hg using fixed
    obtain ⟨m, hm, om, cl⟩ := seq_close hc g (fun o ho => ⟨(hg o ho).2.1, (hg o ho).1⟩) o.2
    refine ⟨⟨m, hm⟩, ⟨hm, zero_le.trans_lt om, fun x hx => ?_⟩, om.le⟩
    obtain ⟨y, h1, h2, -, h3⟩ := cl x hx
    have k := hg y (h1.trans hm)
    exact ⟨g y, h3, h2.trans k.2.1, k.2.2⟩

/-- **Theorem.** Two structures (L_δ[V], ∈, V), (L_δ'[V'], ∈, V') with δ is a limit, δ' is a limit and one normal measure each, on κ and κ'; θ is regular and uncountable, |δ|, |δ'| < θ, and
all iterates of length < θ are well-founded. For a club of λ < θ the images of κ and κ' in the iterates of length λ are both λ, and the images V_λ, V'_λ of the predicates agree
on the sets that are in both iterates. So the shorter one of the two levels is an initial part of the longer one. -/
theorem agree_club (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) : ∃ C, MainCoit.ClubIn θ C ∧ ∀ a : Stage θ, place a ∈ C →
    kp hE H a = place a ∧ kp hE' H' a = place a ∧
      (∀ y ∈ Lev (vv hE H a) (dl hE H a), y ∈ Lev (vv hE' H' a) (dl hE' H' a) → (y ∈ vv hE H a ↔ y ∈ vv hE' H' a)) ∧
      ∀ d ≤ dl hE H a, d ≤ dl hE' H' a → Lev (vv hE H a) d = Lev (vv hE' H' a) d :=
  ⟨_, agr_club hE H hE' H' r h hA hB, fun a ha => ⟨(agree_at hE H hE' H' a ha).1, (agree_at hE H hE' H' a ha).2.1,
    (agree_at hE H hE' H' a ha).2.2, levels_at hE H hE' H' a ha⟩⟩

end Two

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.Stages

import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldTail
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldDiag
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain

/-!
# One measure, two lengths

V is normal on κ in L_δ[V] and in L_δ'[V], δ' ≤ δ, ω·δ = δ, ω·δ' = δ'. A name for the length δ' is a name for the length δ (`jn`), and "for almost all points" does not change. So the iterate of L_δ'[V] along I
is a part of the iterate of L_δ[V] along I, with the same truth of bounded formulas (`jm_sat`). Hence `kp_le`: κ_a(δ') ≤ κ_a(δ) for each stage a.
**`kp_same`: if δ' ≥ κ⁺ of L[V], then κ_a(δ') = κ_a(δ)**, and the large sets are the same.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Cld Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Almost all points -/

section Ae
variable {I Ω Ω' : Type u} [LinearOrder I] {D : Filter Ω} {D' : Filter Ω'} (g : Ω' → Ω)

theorem q_move (h : ∀ X ∈ D, g ⁻¹' X ∈ D') (T : Set (I → Ω)) : ∀ (L : List I) (b : I → Ω'), Q (fun _ => D) L T (g ∘ b) → Q (fun _ => D') L {s | g ∘ s ∈ T} b
  | [], _, k => k
  | i :: L, b, k => by
    refine Filter.mem_of_superset (h _ k) fun x hx => q_move h T L _ ?_
    have hx : Q (fun _ => D) L T (Function.update (g ∘ b) i (g x)) := hx
    rwa [← Function.comp_update] at hx

theorem ae_move (h : ∀ X ∈ D, g ⁻¹' X ∈ D') {T : Set (I → Ω)} (k : AE (fun _ => D) T) : AE (fun _ => D') {s | g ∘ s ∈ T} := by
  obtain ⟨F, T0, s0, hS, hQ⟩ := k
  exact ⟨F, {s | g ∘ s ∈ T0}, fun s hs => s0 hs, fun s s' e hs => hS (g ∘ s) (g ∘ s') (fun i hi => congrArg g (e i hi)) hs, fun b => q_move g h T0 _ b (hQ _)⟩
end Ae

section Len
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} (hE' : Omc (typeLT B)) (H' : NormalAt V (place c') (typeLT B))
variable (ec : place c' = place c)

/-- The points below κ in the two orders. -/
theorem exists_pts (ec : place c' = place c) : ∃ g : Iio c → Iio c', (∀ x, place (g x).1 = place x.1) ∧ Function.Bijective g := by
  have h (x : Iio c) : ∃ y : Iio c', place y.1 = place x.1 := by
    have lt : place x.1 < place c' := ec ▸ place_lt.mpr x.2
    obtain ⟨y, hy⟩ := place_onto (A := B) (lt.trans (typein_lt_type _ c'))
    exact ⟨⟨y, place_lt.mp (hy ▸ lt)⟩, hy⟩
  choose g hg using h
  refine ⟨g, hg, fun x x' e => Subtype.ext (place_inj ?_), fun y => ?_⟩
  · rw [← hg, ← hg, e]
  · have lt : place y.1 < place c := ec ▸ place_lt.mpr y.2
    obtain ⟨x, hx⟩ := place_onto (A := A) (lt.trans (typein_lt_type _ c))
    exact ⟨⟨x, place_lt.mp (hx ▸ lt)⟩, Subtype.ext (place_inj ((hg _).trans hx))⟩

noncomputable def pts : Iio c → Iio c' := (exists_pts ec).choose
theorem pts_pl (x : Iio c) : place (pts ec x).1 = place x.1 := (exists_pts ec).choose_spec.1 x
theorem pts_bij : Function.Bijective (pts ec) := (exists_pts ec).choose_spec.2

theorem pl_pts {n : ℕ} (s : Fin n → Iio c) : pl c' (pts ec ∘ s) = pl c s := funext fun i => pts_pl ec (s i)

/-- Functions of the shorter level are functions of the longer one. -/
theorem sfun_up (le : typeLT B ≤ typeLT A) {n : ℕ} {f : (Fin n → Iio c') → ZFSet.{u}} (h : SFun V f) : SFun V fun s : Fin n → Iio c => f (pts ec ∘ s) := by
  obtain ⟨y, hy, k⟩ := h
  refine ⟨y, lev_mono le hy, fun z => (k z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    choose t ht using fun i => (pts_bij (c := c) ec).2 (s i)
    obtain rfl : pts ec ∘ t = s := funext ht
    exact ⟨t, by rw [pl_pts]⟩
  · rintro ⟨s, rfl⟩; exact ⟨pts ec ∘ s, by rw [pl_pts]⟩

variable (le : typeLT B ≤ typeLT A)
include ec le

theorem fil_up (X : Set (Iio c')) (h : X ∈ dfil hE'.lims H') : pts ec ⁻¹' X ∈ dfil hE.lims H := by
  obtain ⟨Y, h1, h2, h3⟩ := h
  have e : zs c (pts ec ⁻¹' Y) = zs c' Y := by
    ext z; rw [mem_zs, mem_zs]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, by rw [pts_pl]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := (pts_bij (c := c) ec).2 y
      exact ⟨x, hy, by rw [pts_pl]⟩
  refine ⟨pts ec ⁻¹' Y, ?_, by rw [e]; exact h2, preimage_mono h3⟩
  change zs c _ ∈ _
  rw [e]; exact lev_mono le h1

section Name
variable {I : Type u} [LinearOrder I]

theorem lg_up {T : Set (I → Iio c')} (h : Lg hE'.lims H' I T) : Lg hE.lims H I {s | pts ec ∘ s ∈ T} := ae_move (pts ec) (fil_up hE H hE' H' ec le) h

/-- The name for the longer level. -/
noncomputable def jn (F : SName c' V I) : SName c V I := ⟨fun s => F.1 (pts ec ∘ s), by
  obtain ⟨n, f, a, hf, e⟩ := F.2
  exact ⟨n, _, a, sfun_up ec le hf, by rw [e]; rfl⟩⟩

theorem jn_fm {n : ℕ} (φ : Fm n) (F : Fin n → SName c' V I) : Lg hE.lims H I {s | φ.Sat (ZV V) fun i => (jn ec le (F i)).1 s} ↔ Lg hE'.lims H' I {s | φ.Sat (ZV V) fun i => (F i).1 s} := by
  refine ⟨fun h => ?_, fun h => lg_up hE H hE' H' ec le h⟩
  by_contra no
  obtain ⟨s, h1, h2⟩ := lg_ne hE.lims H (AE.inter h (lg_up hE H hE' H' ec le ((lg_not hE'.lims H' φ F).mpr no)))
  exact h2 h1

/-- **The iterate of the shorter level goes into the iterate of the longer one.** -/
noncomputable def jm : DIter hE'.lims H' I → DIter hE.lims H I := Quotient.lift (fun F => cl hE.lims H (jn ec le F)) fun _ _ e => cl_eq.mpr (lg_up hE H hE' H' ec le e)

theorem jm_cl (F : SName c' V I) : jm hE H hE' H' ec le (cl hE'.lims H' F) = cl hE.lims H (jn ec le F) := rfl

/-- **Bounded formulas.** -/
theorem jm_sat {n : ℕ} (φ : Fm n) (x : Fin n → DIter hE'.lims H' I) : φ.Sat (dS hE.lims H I) (fun i => jm hE H hE' H' ec le (x i)) ↔ φ.Sat (dS hE'.lims H' I) x := by
  choose F hF using fun i => exists_cl (x i)
  obtain rfl : (fun i => cl hE'.lims H' (F i)) = x := funext hF
  exact (los hE H φ _).trans ((jn_fm hE H hE' H' ec le φ F).trans (los hE' H' φ F).symm)

theorem jm_mem (x y : DIter hE'.lims H' I) : mem hE.lims H I (jm hE H hE' H' ec le x) (jm hE H hE' H' ec le y) ↔ mem hE'.lims H' I x y := jm_sat hE H hE' H' ec le (.mem 0 1 : Fm 2) ![x, y]
theorem jm_big (x : DIter hE'.lims H' I) : big hE.lims H I (jm hE H hE' H' ec le x) ↔ big hE'.lims H' I x := jm_sat hE H hE' H' ec le (.big 0 : Fm 1) ![x]
theorem jm_kap : jm hE H hE' H' ec le (kap hE' H' I) = kap hE H I := cl_eq.mpr (ae_of_forall _ fun _ => congrArg Ordinal.toZFSet ec)

/-- **Well-foundedness goes to the shorter level.** -/
theorem wf_len [w : Stages.WfI hE H I] : Stages.WfI hE' H' I :=
  ⟨Subrelation.wf (fun {x y} k => (jm_mem hE H hE' H' ec le x y).mpr k) (InvImage.wf (jm hE H hE' H' ec le) w.wf)⟩

/-- **From κ⁺ of L[V] on, no new functions into κ.** -/
theorem jm_onto (hc : Closed (place c)) (long : Bnd.plus V (place c) ≤ typeLT B) (q : DIter hE.lims H I) (hq : mem hE.lims H I q (kap hE H I)) : ∃ p, jm hE H hE' H' ec le p = q := by
  classical
  obtain ⟨F, rfl⟩ := exists_cl q
  obtain ⟨n, f, a, hf, e⟩ := F.2
  have hq : Lg hE.lims H I {s | F.1 s ∈ (place c).toZFSet} := hq
  have κA := typein_lt_type (α := A) (· < ·) c
  have m0 (b : Ordinal.{u}) (h : 0 < b) : (∅ : ZFSet.{u}) ∈ Lev V b := by simpa using (ord_mem (V := V) b 0).mpr h
  -- the values outside κ are replaced by 0
  let f' : (Fin n → Iio c) → ZFSet.{u} := fun s => if f s ∈ (place c).toZFSet then f s else ∅
  have low (s) : f' s ∈ (place c).toZFSet := by
    by_cases h : f s ∈ (place c).toZFSet
    · simpa only [f', if_pos h] using h
    · simp only [f', if_neg h]
      have := Ordinal.toZFSet_mem_toZFSet_iff.mpr hc.limit.bot_lt
      simpa using this
  have lowL (s) : f' s ∈ Lev V (place c) := by
    obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp (low s)
    rw [← e]; exact (ord_mem _ _).mpr ho
  have hf' : SFun V f' := by
    refine sfun_of hE.lims (k := 1) (F := fun _ => f) (fun _ => hf) κA lowL (Q := fun _ x => (x 0 ∈ (place c).toZFSet ∧ x 1 = x 0) ∨ (x 0 ∉ (place c).toZFSet ∧ x 1 = ∅)) (fun b hb lb => ?_) fun b hb lb s y hy => ?_
    · have kb : (place c).toZFSet ∈ Lev V b := (ord_mem _ _).mpr hb
      exact ((Dl.memc kb 0).and (Dl.eq 1 0)).or ((Dl.memc kb 0).not.and (Dl.eqc (m0 b lb.bot_lt) 1))
    · change ((f s ∈ (place c).toZFSet ∧ y = f s) ∨ (f s ∉ (place c).toZFSet ∧ y = ∅)) ↔ y = f' s
      by_cases h : f s ∈ (place c).toZFSet
      · simp only [f', h, if_true, true_and, not_true, false_and, or_false]
      · simp only [f', h, if_false, false_and, not_false_eq_true, true_and, false_or]
  obtain ⟨y, hy, ky⟩ := hf'
  obtain ⟨d, h1, h2⟩ := Bnd.small_plus (Bnd.topd_of H hE.1) hc hy fun z hz => by
    obtain ⟨s, rfl⟩ := (ky z).mp hz
    exact pair_lim hc.limit (ztup_mem hc.limit fun i => (ord_mem _ _).mpr (place_lt.mpr (s i).2)) (lowL s)
  -- the function in the shorter level
  choose r hr using (pts_bij (c := c) ec).2
  have rp (s : Fin n → Iio c) : r ∘ (pts ec ∘ s) = s := funext fun i => (pts_bij ec).1 (hr _)
  have hg : SFun V fun t : Fin n → Iio c' => f' (r ∘ t) := by
    refine ⟨y, lev_mono (h1.le.trans long) h2, fun z => (ky z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨s, rfl⟩; exact ⟨pts ec ∘ s, by rw [pl_pts]; exact congrArg (fun t => ZFSet.pair _ (f' t)) (rp s).symm⟩
    · rintro ⟨t, rfl⟩
      have : pts ec ∘ (r ∘ t) = t := funext fun i => hr _
      exact ⟨r ∘ t, by rw [← pl_pts ec, this]⟩
  refine ⟨cl hE'.lims H' ⟨fun s => f' (r ∘ (s ∘ a)), n, _, a, hg, rfl⟩, cl_eq.mpr (AE.mono hq fun s hs => ?_)⟩
  have hs : F.1 s ∈ (place c).toZFSet := hs
  change f' (r ∘ (pts ec ∘ (s ∘ a))) = F.1 s
  rw [rp]
  rw [e] at hs ⊢
  exact if_pos hs
end Name

/-! ### The levels -/

section Lev
open Dir.Cld.Stages
variable (I : Type u) [LinearOrder I] [WfI hE H I] [WfI hE' H' I]

/-- The map between the two levels. -/
noncomputable def jl (x : Lev (VI hE' H' I) (typeLT (OI hE' H' I))) : Lev (VI hE H I) (typeLT (OI hE H I)) := (col hE H I).e (jm hE H hE' H' ec le ((col hE' H' I).e.symm x))

theorem jl_mem (x y) : (jl hE H hE' H' ec le I x).1 ∈ (jl hE H hE' H' ec le I y).1 ↔ x.1 ∈ y.1 := by
  refine ((col hE H I).mem _ _).symm.trans ((jm_mem hE H hE' H' ec le _ _).trans (((col hE' H' I).mem _ _).trans ?_))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
theorem jl_big (x) : (jl hE H hE' H' ec le I x).1 ∈ VI hE H I ↔ x.1 ∈ VI hE' H' I := by
  refine ((col hE H I).big _).symm.trans ((jm_big hE H hE' H' ec le _).trans (((col hE' H' I).big _).trans ?_))
  rw [Equiv.apply_symm_apply]; rfl
theorem jl_kap : (jl hE H hE' H' ec le I (Cld.kp (VI hE' H' I) (cI hE' H' I))).1 = (place (cI hE H I)).toZFSet := by
  rw [jl, Stages.col_symm_kap, jm_kap, Stages.col_kap]; rfl

theorem jl_low {x} (hx : x.1 ∈ (place (cI hE' H' I)).toZFSet) : (jl hE H hE' H' ec le I x).1 ∈ (place (cI hE H I)).toZFSet := by
  rw [← jl_kap hE H hE' H' ec le I]; exact (jl_mem hE H hE' H' ec le I x _).mpr hx

/-- **κ_I(δ') ≤ κ_I(δ).** -/
theorem kp_le : place (cI hE' H' I) ≤ place (cI hE H I) := by
  have mI {o : Ordinal.{u}} (ho : o < place (cI hE' H' I)) : o.toZFSet ∈ Lev (VI hE' H' I) (typeLT (OI hE' H' I)) := (ord_mem _ _).mpr (ho.trans (typein_lt_type _ _))
  have h (o : Ordinal.{u}) (ho : o < place (cI hE' H' I)) : ∃ p < place (cI hE H I), (jl hE H hE' H' ec le I ⟨_, mI ho⟩).1 = p.toZFSet := by
    obtain ⟨p, hp, e⟩ := Ordinal.mem_toZFSet_iff.mp (jl_low hE H hE' H' ec le I (x := ⟨_, mI ho⟩) (Ordinal.toZFSet_mem_toZFSet_iff.mpr ho))
    exact ⟨p, hp, e.symm⟩
  choose! φ φ1 φ2 using h
  have mono (o o') (ho : o < place (cI hE' H' I)) (ho' : o' < place (cI hE' H' I)) (l : o < o') : φ o < φ o' := by
    have := (jl_mem hE H hE' H' ec le I ⟨_, mI ho⟩ ⟨_, mI ho'⟩).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    rw [φ2 o ho, φ2 o' ho'] at this
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp this
  have ge (o : Ordinal.{u}) : o < place (cI hE' H' I) → o ≤ φ o := by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro ho
      by_contra l
      have l := not_le.mp l
      exact absurd (mono _ _ (l.trans ho) ho l) (not_lt.mpr (ih _ l (l.trans ho)))
  exact le_of_forall_lt fun o ho => (ge o ho).trans_lt (φ1 o ho)

/-- **From κ⁺ of L[V] on, κ_I and the large sets do not depend on the length.** -/
theorem kp_same (hc : Closed (place c)) (long : Bnd.plus V (place c) ≤ typeLT B) : place (cI hE' H' I) = place (cI hE H I) ∧ VI hE' H' I ⊆ VI hE H I ∧
    ∀ y ∈ Lev (VI hE' H' I) (typeLT (OI hE' H' I)), y ∈ Lev (VI hE H I) (typeLT (OI hE H I)) → (y ∈ VI hE' H' I ↔ y ∈ VI hE H I) := by
  let k' := place (cI hE' H' I)
  let k := place (cI hE H I)
  let J := jl hE H hE' H' ec le I
  have tr' := lev_transitive (V := VI hE' H' I) (typeLT (OI hE' H' I))
  have tr := lev_transitive (V := VI hE H I) (typeLT (OI hE H I))
  have onto (z : ZFSet.{u}) (hz : z ∈ k.toZFSet) : ∃ x, x.1 ∈ k'.toZFSet ∧ (J x).1 = z := by
    obtain ⟨q, hq⟩ := (col hE H I).e.surjective ⟨z, tr _ (Cld.kp (VI hE H I) (cI hE H I)).2 _ hz⟩
    have eq : ((col hE H I).e q).1 = z := congrArg Subtype.val hq
    have mq : mem hE.lims H I q (kap hE H I) := by
      refine ((col hE H I).mem _ _).mpr ?_
      rw [Stages.col_kap]; change ((col hE H I).e q).1 ∈ k.toZFSet; rw [eq]; exact hz
    obtain ⟨p, rfl⟩ := jm_onto hE H hE' H' ec le hc long q mq
    refine ⟨(col hE' H' I).e p, ?_, ?_⟩
    · have := (jm_mem hE H hE' H' ec le p (kap hE' H' I)).mp (by rw [jm_kap]; exact mq)
      have := ((col hE' H' I).mem _ _).mp this
      rw [Stages.col_kap] at this; exact this
    · change ((col hE H I).e (jm hE H hE' H' ec le ((col hE' H' I).e.symm ((col hE' H' I).e p)))).1 = z
      rw [Equiv.symm_apply_apply]; exact eq
  have kt {o : Ordinal.{u}} {x y : ZFSet.{u}} (h : x ∈ y) (h' : y ∈ o.toZFSet) : x ∈ o.toZFSet := Stg.ord_trans h h'
  -- sets of ordinals below κ_I are not moved
  have fix (z : ZFSet.{u}) : ∀ x : Lev (VI hE' H' I) (typeLT (OI hE' H' I)), x.1 = z → z ∈ k'.toZFSet → (J x).1 = z := by
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      rintro x rfl hx
      ext w
      constructor
      · intro hw
        obtain ⟨y, hy, rfl⟩ := onto w (kt hw (jl_low hE H hE' H' ec le I hx))
        have m := (jl_mem hE H hE' H' ec le I y x).mp hw
        rw [ih _ m y rfl hy]; exact m
      · intro hw
        have m := (jl_mem hE H hE' H' ec le I ⟨w, tr' _ x.2 _ hw⟩ x).mpr hw
        rwa [show (jl hE H hE' H' ec le I ⟨w, tr' _ x.2 _ hw⟩).1 = w from ih w hw _ rfl (kt hw hx)] at m
  have ek : k' = k := by
    refine le_antisymm (kp_le hE H hE' H' ec le I) (le_of_forall_lt fun o ho => ?_)
    obtain ⟨x, hx, e⟩ := onto _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ho)
    rw [fix _ x rfl hx] at e
    rw [e] at hx; exact Ordinal.toZFSet_mem_toZFSet_iff.mp hx
  have fixV (x : Lev (VI hE' H' I) (typeLT (OI hE' H' I))) (sub : x.1 ⊆ k'.toZFSet) (sub' : (J x).1 ⊆ k.toZFSet) : (J x).1 = x.1 := by
    ext w
    constructor
    · intro hw
      obtain ⟨y, hy, rfl⟩ := onto w (sub' hw)
      have m := (jl_mem hE H hE' H' ec le I y x).mp hw
      rw [fix _ y rfl hy]; exact m
    · intro hw
      have m := (jl_mem hE H hE' H' ec le I ⟨w, tr' _ x.2 _ hw⟩ x).mpr hw
      rwa [show (jl hE H hE' H' ec le I ⟨w, tr' _ x.2 _ hw⟩).1 = w from fix w _ rfl (sub hw)] at m
  have up : VI hE' H' I ⊆ VI hE H I := fun y hy => by
    have b := (jl_big hE H hE' H' ec le I ⟨y, stV_lev hE' H' I hy⟩).mpr hy
    have := fixV ⟨y, stV_lev hE' H' I hy⟩ ((norI hE' H' I).sub y hy) ((norI hE H I).sub _ b)
    rw [← show _ = y from this]; exact b
  refine ⟨ek, up, fun y hy hy2 => ⟨fun h => up h, fun h => ?_⟩⟩
  -- one of y, κ_I \ y is large
  have sub : y ⊆ k'.toZFSet := by rw [ek]; exact (norI hE H I).sub y h
  rcases (norI hE' H' I).ultra y hy sub with h' | h'
  · exact h'
  · have := (norI hE H I).inter y hy2 _ (stV_lev hE H I (up h')) h (up h')
    refine absurd ?_ (norI hE H I).empty
    convert this using 1
    ext w; rw [ZFSet.mem_inter, ZFSet.mem_sdiff]
    exact ⟨fun h => absurd h (ZFSet.notMem_empty _), fun h => absurd h.1 h.2.2⟩
end Lev
end Len

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low

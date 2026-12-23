import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeNormal

/-!
# An ordinal between two critical points as a least element

N_a are the stages of an iteration, a ⋖ s ≤ b, and κ_a < γ < κ_s.

`mark`: **there is a subset y of κ_a in N_a such that γ is the least element above κ_a of the image of y in N_b.**

γ is the value at κ_a of a function f ∈ N_a. Let C be the set of the x < κ_a with f(x') < x for all x' < x with f(x') < κ_a, and y := {f(x) : x ∈ C, x < f(x) < κ_a}. For x ∈ C the value
f(x), if it is above x, is the least element of y above x. This is a bounded statement on f, y, κ_a, so it goes over to N_s, and κ_a is in the image of C.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- x is closed under f for values below K. -/
def Cl (S : Str.{v}) (f K x : S.M) : Prop := ∀ x', S.E x' x → ∀ v, S.E v K → S.Vl f x' v → S.E v x

theorem bd_cl {n : ℕ} {f g h : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) : Bd.{v} n fun S x => Cl S (f S x) (g S x) (h S x) := by
  have b : Bd.{v} 3 fun S x => Cl S (x 0) (x 1) (x 2) := Bd.all ⟨2, fun _ _ => rfl⟩ (Bd.all ⟨1, fun _ _ => rfl⟩
    ((bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).imp (Bd.mem ⟨4, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)))
  exact b.sub (f := ![f, g, h]) (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_two.mpr ⟨hg, hh⟩⟩)

/-- v is a value above its argument, at a closed argument. -/
def Mk (S : Str.{v}) (f K v : S.M) : Prop := ∃ x, S.E x v ∧ S.Vl f x v ∧ Cl S f K x

theorem bd_mk : Bd.{v} 3 fun S x => Mk S (x 0) (x 1) (x 2) :=
  Bd.ex ⟨2, fun _ _ => rfl⟩ (Bd.and (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) (bd_cl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩))

/-- g is the least element of y above k. -/
def Nx (S : Str.{v}) (y k g : S.M) : Prop := S.E g y ∧ ∀ v, S.E v y → S.E k v → v = g ∨ S.E g v

theorem bd_nx {n : ℕ} {f g h : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) : Bd.{v} n fun S x => Nx S (f S x) (g S x) (h S x) := by
  have b : Bd.{v} 3 fun S x => Nx S (x 0) (x 1) (x 2) := Bd.and (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) (Bd.all ⟨0, fun _ _ => rfl⟩
    ((Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩).imp ((Bd.eq ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).or (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩))))
  exact b.sub (f := ![f, g, h]) (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_two.mpr ⟨hg, hh⟩⟩)

/-- The bounded statement on f, y and K. -/
def Ps (S : Str.{v}) (f y K : S.M) : Prop := ∀ x, S.E x K → ∀ g, S.E g K → S.Vl f x g → S.E x g → Cl S f K x → Nx S y x g

theorem bd_ps : Bd.{v} 3 fun S x => Ps S (x 0) (x 1) (x 2) :=
  Bd.all ⟨2, fun _ _ => rfl⟩ (Bd.all ⟨2, fun _ _ => rfl⟩ ((bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).imp
    ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).imp ((bd_cl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩).imp
      (bd_nx ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩)))))

/-- It is true for the set y of the marked values. -/
theorem ps_true {V : Set ZFSet.{u}} {κ : Ordinal.{u}} {f y : ZFSet.{u}} (fn : ∀ x v v' : ZFSet.{u}, x ∈ κ.toZFSet → ZFSet.pair x v ∈ f → ZFSet.pair x v' ∈ f → v = v')
    (hy : ∀ v, v ∈ y ↔ v ∈ κ.toZFSet ∧ Mk (ZV V) f κ.toZFSet v) : Ps (ZV V) f y κ.toZFSet := by
  intro x hx g hg h1 h2 h3
  have hx : @Membership.mem ZFSet.{u} ZFSet.{u} _ κ.toZFSet x := hx
  have hg : @Membership.mem ZFSet.{u} ZFSet.{u} _ κ.toZFSet g := hg
  refine ⟨(hy g).mpr ⟨hg, x, h2, h1, h3⟩, fun v hv xv => ?_⟩
  obtain ⟨hv, x1, k1, k2, k3⟩ := (hy v).mp hv
  have hx1 : @Membership.mem ZFSet.{u} ZFSet.{u} _ κ.toZFSet x1 := ord_trans k1 hv
  obtain ⟨o, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨o1, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx1
  obtain ⟨w, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
  obtain ⟨e, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hg
  have xv : o < w := Ordinal.toZFSet_mem_toZFSet_iff.mp xv
  rcases lt_trichotomy o1 o with l | rfl | l
  · have := h3 o1.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) w.toZFSet hv k2
    exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.mp this) (not_lt.mpr xv.le)
  · exact .inl (fn _ _ _ hx (vlZ.mp k2) (vlZ.mp h1))
  · have := k3 o.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) e.toZFSet hg h1
    exact .inr (ord_trans this k1)

section Mark
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W]
variable [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

/-- Bounded statements on the sets, before and after the map. -/
theorem pi_zv {a b : W} (h : a ≤ b) {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → Lev (vv hE H a) (dl hE H a)) :
    Q (ZV (vv hE H b)) (fun i => (pi hE H h (x i)).1) ↔ Q (ZV (vv hE H a)) fun i => (x i).1 := by
  rw [← lev_bd _ _ hQ x, ← lev_bd _ _ hQ fun i => pi hE H h (x i)]
  obtain ⟨φ, e⟩ := hQ
  rw [e, e]; exact pi_sat hE H h φ x

/-- **Marking an ordinal between two critical points.** -/
theorem mark {a s b : W} (h : a ⋖ s) (sb : s ≤ b) {γ : Ordinal.{u}} (h1 : kp hE H a < γ) (h2 : γ < kp hE H s) :
    ∃ y : Lev (vv hE H a) (dl hE H a), y.1 ⊆ (kp hE H a).toZFSet ∧ γ.toZFSet ∈ (pi hE H (h.le.trans sb) y).1 ∧
      ∀ o : Ordinal.{u}, o.toZFSet ∈ (pi hE H (h.le.trans sb) y).1 → kp hE H a < o → γ ≤ o := by
  have γs : γ.toZFSet ∈ Lev (vv hE H s) (dl hE H s) := (ord_mem _ _).mpr (h2.trans (typein_lt_type _ _))
  have κs : (kp hE H a).toZFSet ∈ Lev (vv hE H s) (dl hE H s) := (ord_mem _ _).mpr ((h1.trans h2).trans (typein_lt_type _ _))
  have ts := lev_transitive (V := vv hE H s) (dl hE H s)
  -- γ is the value of a function at κ_a
  have lt : ∀ i : Iio a, (⟨i.1, i.2.trans h.lt⟩ : Iio s) < ⟨a, h.lt⟩ := fun i => i.2
  obtain ⟨ev, k1, k2⟩ := siter_succ hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) lt (next_cov h)
  obtain ⟨p, hp⟩ := exists_col hE H (⟨_, γs⟩ : Lev (vv hE H s) (dl hE H s))
  obtain ⟨f, rfl⟩ := k1.onto p
  let F := (col hE H (Iio a)).e f.1
  have FA : (levZ (vv hE H a) (dl hE H a)).Fn F (kl hE H a) := by
    have := (iso_bd (col hE H (Iio a)) bd_fn ![f.1, SIter.kap hE H (Iio a)]).mp f.2
    change Str.Fn _ F ((col hE H (Iio a)).e (SIter.kap hE H (Iio a))) at this
    rwa [col_k] at this
  have FZ : (ZV (vv hE H a)).Fn F.1 (kp hE H a).toZFSet := (lev_bd _ _ bd_fn ![F, kl hE H a]).mp FA
  have FS : (ZV (vv hE H s)).Fn (pi hE H h.le F).1 (kp hE H s).toZFSet := by
    have := (pi_zv hE H h.le bd_fn ![F, kl hE H a]).mpr FZ
    change (ZV (vv hE H s)).Fn (pi hE H h.le F).1 (pi hE H h.le (kl hE H a)).1 at this
    rwa [pi_kap] at this
  have val : (ZV (vv hE H s)).Vl (pi hE H h.le F).1 (kp hE H a).toZFSet γ.toZFSet := by
    have e1 : ((col hE H (Iio s)).e (ev f)).1 = γ.toZFSet := congrArg Subtype.val hp
    have := (col hE H (Iio s)).vl.mp (k2 f)
    have := (vlZ (V := vv hE H s)).mpr ((lev_vl (a := dl hE H s) _ _ _).mp this)
    rw [pt_col, e1, show SIter.map hE H (incl_mono h.le) f.1 = mp hE H h.le f.1 from rfl, ← pi_col] at this
    exact this
  -- the set y
  obtain ⟨g, hg, kg⟩ := sfun_sep (n := 0) (c := cI hE H (Iio a)) (V := vv hE H a) (ampI hE H (Iio a)) (k := 2) (F := ![fun _ => F.1, fun _ => (kp hE H a).toZFSet])
    (Fin.forall_fin_two.mpr ⟨sfun_const₀ (ampI hE H (Iio a)) F.2, sfun_const₀ (ampI hE H (Iio a)) (kl hE H a).2⟩)
    (B := fun _ => (kp hE H a).toZFSet) (sfun_const₀ (ampI hE H (Iio a)) (kl hE H a).2) bd_mk
  let y : Lev (vv hE H a) (dl hE H a) := ⟨g Fin.elim0, hg.into _⟩
  have ky (v : ZFSet.{u}) : v ∈ y.1 ↔ v ∈ (kp hE H a).toZFSet ∧ Mk (ZV (vv hE H a)) F.1 (kp hE H a).toZFSet v := kg _ v
  have ps := ps_true (V := vv hE H a) (κ := kp hE H a) (f := F.1) (fun x v v' hx h1 h2 => by
    obtain ⟨w, -, hw⟩ := FZ.1 x hx
    exact (hw v (vlZ.mpr h1)).trans (hw v' (vlZ.mpr h2)).symm) ky
  have ps := (pi_zv hE H h.le bd_ps ![F, y, kl hE H a]).mpr ps
  change Ps (ZV (vv hE H s)) (pi hE H h.le F).1 (pi hE H h.le y).1 (pi hE H h.le (kl hE H a)).1 at ps
  rw [pi_kap] at ps
  -- κ_a is closed under the image of f
  have cl : Cl (ZV (vv hE H s)) (pi hE H h.le F).1 (kp hE H s).toZFSet (kp hE H a).toZFSet := by
    intro x hx v hv hxv
    have hx : @Membership.mem ZFSet.{u} ZFSet.{u} _ (kp hE H a).toZFSet x := hx
    obtain ⟨w, hw, uw⟩ := FA.1 ⟨x, lev_transitive _ _ (kl hE H a).2 _ hx⟩ hx
    have m := (pi_zv hE H h.le (n := 3) (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![F, ⟨x, lev_transitive _ _ (kl hE H a).2 _ hx⟩, w]).mpr
      ((lev_bd _ _ (n := 3) (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![F, ⟨x, lev_transitive _ _ (kl hE H a).2 _ hx⟩, w]).mp hw)
    change (ZV (vv hE H s)).Vl (pi hE H h.le F).1 (pi hE H h.le ⟨x, _⟩).1 (pi hE H h.le w).1 at m
    rw [pi_fix hE H h.le ⟨x, lev_transitive _ _ (kl hE H a).2 _ hx⟩ hx] at m
    have hx' : @Membership.mem ZFSet.{u} ZFSet.{u} _ (kp hE H s).toZFSet x := ord_trans hx (Ordinal.toZFSet_mem_toZFSet_iff.mpr (h1.trans h2))
    obtain ⟨w', -, hw'⟩ := FS.1 x hx'
    have ew : v = (pi hE H h.le w).1 := (hw' v hxv).trans (hw' _ m).symm
    have hv : @Membership.mem ZFSet.{u} ZFSet.{u} _ (kp hE H s).toZFSet v := hv
    rw [ew, ← show (pi hE H h.le (kl hE H a)).1 = (kp hE H s).toZFSet from congrArg Subtype.val (pi_kap hE H h.le), pi_mem] at hv
    rw [ew, pi_fix hE H h.le _ hv]; exact hv
  have nx := ps (kp hE H a).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (h1.trans h2)) γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr h2) val (Ordinal.toZFSet_mem_toZFSet_iff.mpr h1) cl
  have nx := (pi_zv hE H sb (n := 3) (bd_nx ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![pi hE H h.le y, ⟨_, κs⟩, ⟨_, γs⟩]).mpr nx
  change Nx (ZV (vv hE H b)) (pi hE H sb (pi hE H h.le y)).1 (pi hE H sb ⟨_, κs⟩).1 (pi hE H sb ⟨_, γs⟩).1 at nx
  rw [pi_trans, pi_fix hE H sb _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (h1.trans h2)), pi_fix hE H sb _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h2)] at nx
  refine ⟨y, fun v hv => ((ky v).mp hv).1, nx.1, fun o ho hk => ?_⟩
  rcases nx.2 o.toZFSet ho (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk) with e | e
  · exact (Ordinal.toZFSet_injective e).ge
  · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp e).le

end Mark
end Stg
end LogicUnity.CrossRepo.MainCoitPart

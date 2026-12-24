import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldStage
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMaps

/-!
# Elements below the points, and traces, for ω·δ = δ

`seed_elements`: the elements of κ_l in M_J, J = I + {l}, are the images of the elements of κ in M_I. `map_sigma`: the maps keep ∃y φ for bounded φ. `trace`: for f in L_δ[V] the set of the q ∈ κ with
{x < κ : q ∈ f(x)} ∈ V is in L_δ[V]. The proofs are those of `CoitStepSucc`, `CoitStepIter` and `CoitStageMaps`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert
open MainCoitPart.Stg (il ir sm il_mono ir_mono sm_mono sum_cases sm_comp tp tp_mono tp_onto theta_absorb bd_at bd_tr ord_trans)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Seed
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J]
variable {σ : I → J} (hσ : StrictMono σ)

/-- **The maps are Σ₁-elementary.** φ is a bounded formula. -/
theorem map_sigma {n : ℕ} (φ : Fm (n+1)) (x : Fin n → DIter hE.lims H I) :
    (∃ y, φ.Sat (dS hE.lims H J) (Fin.snoc (fun i => map hE H hσ (x i)) y : Fin (n+1) → DIter hE.lims H J)) ↔
      ∃ y, φ.Sat (dS hE.lims H I) (Fin.snoc x y : Fin (n+1) → DIter hE.lims H I) := by
  have sn (y) : (fun i => map hE H hσ ((Fin.snoc x y : Fin (n+1) → DIter hE.lims H I) i)) =
      (Fin.snoc (fun i => map hE H hσ (x i)) (map hE H hσ y) : Fin (n+1) → DIter hE.lims H J) := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨B, hB⟩ := cst_cofinal hE H (I := J) y
    have hφ : Bd.{u+1} (n+1) fun S x => φ.Sat S x := ⟨φ, fun _ _ => Iff.rfl⟩
    have hQ : Bd.{u+1} (n+1) fun S x => ∃ y, S.E y (x (Fin.last n)) ∧ φ.Sat S (Fin.snoc (fun i => x i.castSucc) y : Fin (n+1) → S.M) :=
      Bd.ex ⟨_, fun _ _ => rfl⟩ (hφ.sub_snoc (fun i => ⟨i.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)
    have k := map_bd hE H hσ hQ (Fin.snoc x (cst hE H I B) : Fin (n+1) → DIter hE.lims H I)
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at k
    obtain ⟨z, -, hz⟩ := k.mp ⟨y, hB, hy⟩
    exact ⟨z, hz⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, by rw [← sn]; exact (map_sat hE H hσ φ _).mpr hy⟩

/-- The points increase. -/
theorem pt_lt {i j : I} (h : i < j) : mem hE.lims H I (pt hE H i) (pt hE H j) := by
  let M := dm hE.lims H
  refine AE.mono (M.ae_snoc (a := fun _ : Fin 1 => i) (i := j) (fun _ => h) (fun t => Ioi (t 0)) (ae_of_forall _ fun s => M.tail _)) fun s hs => ?_
  exact zmem.mpr (place_lt.mpr hs)

variable {l : J} (hl : ∀ i, σ i < l)
include hl

/-- **The elements of κ_l are the images of the elements of κ_I.** So below κ_I the map M_I → M_J adds nothing, and κ_l is there in place of κ_I. -/
theorem seed_elements (cov : ∀ j, j = l ∨ ∃ i, σ i = j) (p : DIter hE.lims H J) :
    mem hE.lims H J p (pt hE H l) ↔ ∃ q, mem hE.lims H I q (kap hE H I) ∧ map hE H hσ q = p := by
  let M := dm hE.lims H
  classical
  constructor
  · intro h
    obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, b, f, hf, e⟩ := split_last hl cov F hE
    have h : M.ae {s | F.1 s ∈ (place (s l).1).toZFSet} := h
    obtain ⟨s₀, hs₀⟩ := lg_ne hE.lims H h
    obtain ⟨g', hg', kg'⟩ := trim hE.lims hf (s₀ l)
    obtain ⟨q, hq, kq⟩ := M.press hg'
    -- F(s) < s(l) almost everywhere
    have h2 : M.ae {s : J → Iio c | sn (s ∘ σ ∘ b) (s l) ∈ {t : Fin (n+1) → Iio c | g' t < t (Fin.last n)}} := by
      refine AE.mono h fun s hs => ?_
      have hs : F.1 s ∈ (place (s l).1).toZFSet := hs
      have lt : sn (s ∘ σ ∘ b) (s l) (Fin.last n) = s l := Fin.snoc_last ..
      change g' _ < sn (s ∘ σ ∘ b) (s l) (Fin.last n)
      rw [lt]
      rw [e] at hs
      obtain ⟨x, hx, ex⟩ := Ordinal.mem_toZFSet_iff.mp hs
      have k : f (sn (s ∘ σ ∘ b) (s l)) ∈ (place c).toZFSet := by
        rw [← ex]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hx.trans (place_lt.mpr (s l).2))
      rw [kg' _ k] at hs
      have : (g' (sn (s ∘ σ ∘ b) (s l))).1 < (s l).1 := place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hs)
      exact this
    have h3 := (M.ae_last (M.lt hg' (M.coord (Fin.last n))) (a := σ ∘ b) (i := l) fun i => hl _).mp h2
    have h4 : M.ae {s : J → Iio c | s l ∈ {x | g' (sn (s ∘ σ ∘ b) x) = q (s ∘ σ ∘ b)}} := by
      refine M.ae_snoc (a := σ ∘ b) (i := l) (fun i => hl _) (fun t => {x | g' (sn t x) = q t}) (AE.mono h3 fun s hs => kq _ ?_)
      have hs : {x | sn (s ∘ σ ∘ b) x ∈ {t : Fin (n+1) → Iio c | g' t < t (Fin.last n)}} ∈ M.D := hs
      refine Filter.mem_of_superset hs fun x hx => ?_
      have hx : g' (sn (s ∘ σ ∘ b) x) < sn (s ∘ σ ∘ b) x (Fin.last n) := hx
      rwa [show sn (s ∘ σ ∘ b) x (Fin.last n) = x from Fin.snoc_last ..] at hx
    let P : SName c V I := ⟨fun s => (place (q (s ∘ b)).1).toZFSet, n, _, b, hq, rfl⟩
    refine ⟨cl hE.lims H P, ?_, cl_eq.mpr (AE.mono (AE.inter h h4) fun s hs => ?_)⟩
    · change Lg hE.lims H I {s | (place (q (s ∘ b)).1).toZFSet ∈ (place c).toZFSet}
      exact ae_of_forall _ fun s => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (q _).2)
    · have h5 : F.1 s ∈ (place (s l).1).toZFSet := hs.1
      have h6 : g' (sn (s ∘ σ ∘ b) (s l)) = q (s ∘ σ ∘ b) := hs.2
      change (place (q ((s ∘ σ) ∘ b)).1).toZFSet = F.1 s
      rw [e] at h5 ⊢
      obtain ⟨x, hx, ex⟩ := Ordinal.mem_toZFSet_iff.mp h5
      have k : f (sn (s ∘ σ ∘ b) (s l)) ∈ (place c).toZFSet := by
        rw [← ex]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hx.trans (place_lt.mpr (s l).2))
      rw [kg' _ k]
      exact congrArg (fun y : Iio c => (place y.1).toZFSet) h6.symm
  · rintro ⟨q, hq, rfl⟩
    -- the elements of κ_I are bounded in almost all sections
    have hQ : Bd.{u+1} 2 fun S x => S.E (x 0) (x 1) := Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩
    obtain ⟨F, rfl⟩ := exists_cl q
    obtain ⟨n, f, a, hf, e⟩ := F.2
    have hq : M.ae {s | F.1 s ∈ (place c).toZFSet} := hq
    have h1 := M.ae_map hσ hq
    refine AE.mono (M.ae_snoc (a := σ ∘ a) (i := l) (fun i => hl _) (fun t => {x : Iio c | f t ∈ (place x.1).toZFSet}) (AE.mono h1 fun s hs => ?_)) fun s hs => ?_
    · have hs : F.1 (s ∘ σ) ∈ (place c).toZFSet := hs
      rw [e] at hs
      obtain ⟨x, ex⟩ := mem_kap.mp hs
      refine Filter.mem_of_superset (M.tail x) fun y hy => ?_
      change f ((s ∘ σ) ∘ a) ∈ (place y.1).toZFSet
      rw [show f ((s ∘ σ) ∘ a) = _ from ex]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hy)
    · have hs : f (s ∘ σ ∘ a) ∈ (place (s l).1).toZFSet := hs
      change F.1 (s ∘ σ) ∈ (place (s l).1).toZFSet
      rw [e]; exact hs

end Seed

section Trace
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **The trace of a function is in the level.** -/
theorem trace (f : (levS A V).M) : ∃ u : (levS A V).M, ∀ q : (levS A V).M, q.1 ∈ (place c).toZFSet →
    (q.1 ∈ u.1 ↔ (levS A V).Large (Cld.kp V c) fun x => ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1) := by
  have t := lev_transitive (V := V) (typeLT A)
  have hL := hE.lims
  have hk := kap_lev (c := c) (V := V) hL
  obtain ⟨g, hg, kg⟩ := sep_fun (n := 1) (c := c) hL (k := 2) (F := ![fun _ => f.1, fun s => (place (s 0).1).toZFSet])
    (Fin.forall_fin_two.mpr ⟨sfun_cst hL f.2, sfun_co hL 0⟩) (B := fun _ => (place c).toZFSet) (sfun_cst hL hk) bd_at
  obtain ⟨d, -, hdA, -, hcd, hd⟩ := fb_all (k := 1) (F := fun _ => g) hL (fun _ => hg) (pos_type c)
  have hd (s) : g s ∈ Lev V d := (hd 0).1 s
  obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := d) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  have LE := hE.limit
  have hB : B ∈ Lev V (typeLT A) := lev_mono (LE.succ_lt hdA).le hB
  obtain ⟨u, hu, ku⟩ := sep_fun (n := 0) (c := c) hL (k := 3) (F := ![fun _ => f.1, fun _ => (place c).toZFSet, fun _ => B])
    (Fin.forall_fin_succ.mpr ⟨sfun_cst hL f.2, Fin.forall_fin_two.mpr ⟨sfun_cst hL hk, sfun_cst hL hB⟩⟩)
    (B := fun _ => (place c).toZFSet) (sfun_cst hL hk) bd_tr
  refine ⟨⟨u Fin.elim0, hu.into _⟩, fun q hq => (ku _ _).trans ?_⟩
  -- values in the universe and in the level
  have val (x : (levS A V).M) : (∃ z, (ZV V).Vl f.1 x.1 z ∧ (ZV V).E q.1 z) ↔ ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1 := by
    constructor
    · rintro ⟨z, h1, h2⟩
      have h1' := vlZ.mp h1
      have hz : z ∈ Lev V (typeLT A) := right_mem t (t _ f.2 _ h1')
      exact ⟨⟨z, hz⟩, (lev_vl (a := typeLT A) f x ⟨z, hz⟩).mpr h1', h2⟩
    · rintro ⟨z, h1, h2⟩; exact ⟨z.1, vlZ.mpr ((lev_vl (a := typeLT A) f x z).mp h1), h2⟩
  constructor
  · rintro ⟨-, r, hr, h1, h2, h3⟩
    have h1 : r ∈ V := h1
    have hr : r ∈ B := hr
    refine ⟨⟨r, t _ hB _ hr⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, h1⟩
    · obtain ⟨a, b⟩ := h2 x.1 hx; exact ⟨a, (val x).mp b⟩
    · exact h3 x.1 hx.1 ((val x).mpr hx.2)
  · rintro ⟨r, h1, h2⟩
    refine ⟨hq, r.1, ?_, h2, fun y hy => ?_, fun y hy hz => ?_⟩
    · obtain ⟨a, ha, ea⟩ := Ordinal.mem_toZFSet_iff.mp hq
      obtain ⟨a, rfl⟩ := below ha
      have : r.1 = g fun _ => a := by
        ext y
        rw [kg]
        constructor
        · intro hy
          obtain ⟨h3, h4⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy
          refine ⟨h3, ?_⟩
          have := (val ⟨y, t _ r.2 _ hy⟩).mpr h4
          rw [← ea] at this; exact this
        · rintro ⟨h3, h4⟩
          refine (h1 ⟨y, t _ hk _ h3⟩).mpr ⟨h3, (val ⟨y, t _ hk _ h3⟩).mp ?_⟩
          rw [← ea]; exact h4
      change r.1 ∈ B
      rw [this]; exact (kB _).mpr ⟨hd _, trivial⟩
    · obtain ⟨a, b⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy; exact ⟨a, (val ⟨y, t _ r.2 _ hy⟩).mpr b⟩
    · have hy : y ∈ (place c).toZFSet := hy
      exact (h1 ⟨y, t _ hk _ hy⟩).mpr ⟨hy, (val ⟨y, t _ hk _ hy⟩).mp hz⟩

end Trace

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld

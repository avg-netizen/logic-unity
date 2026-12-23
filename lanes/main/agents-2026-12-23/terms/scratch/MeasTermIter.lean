import MeasTermShift
import LogicUnity.CrossRepo.RoadCrossRootMainMeasInIter
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColLevel

/-!
# Moving indices up, for the iterates of a measure with a predicate

V is a normal measure on κ for the functions in L_δ[V], M_I the iterate along I, `KI I` the image of κ in M_I.
* `inner_choice`, `inner_const`: the structure of the functions κⁿ → κ in L_δ[V] has definable choice and constants.
* `kel_onto`: its iterate along I is `KI I`.
* `kmap_shift`: **if σ, τ : I → J are increasing and σ ≤ τ, then kmap σ x ≤ kmap τ x for each x in `KI I`.** No well-foundedness is assumed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-! ### Choice and constants -/

section Inner
variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))
include hV hE m

/-- A function in L_δ[V] with values below κ is a function of the structure. -/
theorem fn_of_sfun {n : ℕ} {G : (Fin n → Iio c) → ZFSet.{u}} (hG : SFun V G) (h : ∀ s, G s ∈ (place c).toZFSet) :
    ∃ f ∈ (inner (hE.limC (pos_type c)) m).fn n, ∀ s, G s = (place (f s).1).toZFSet := by
  obtain ⟨g, hg, kg⟩ := num_ord hV hE hG
  have kg' (s) : G s = (place (g s)).toZFSet := kg s (by
    obtain ⟨x, e⟩ := mem_kap.mp (h s); rw [e]; exact ZFSet.isOrdinal_toZFSet _)
  have gc (s) : g s < c := place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp (kg' s ▸ h s))
  exact ⟨fun s => ⟨g s, gc s⟩, hg, kg'⟩

theorem inner_const : (inner (hE.limC (pos_type c)) m).Constants := by
  intro x
  have hx : (place x.1).toZFSet ∈ (place c).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2)
  obtain ⟨f, hf, e⟩ := fn_of_sfun hV hE m (sfun_const₀ (c := c) hE ((ord_mem (V := V) _ _).mpr ((place_lt.mpr x.2).trans (typein_lt_type _ c)))) fun _ => hx
  refine cast (congrArg (· ∈ (inner (hE.limC (pos_type c)) m).fn 0) (funext fun s => ?_)) hf
  exact (Subtype.ext (place_inj (Ordinal.toZFSet_injective (e s)))).symm

/-- **Definable choice.** -/
theorem inner_choice : (inner (hE.limC (pos_type c)) m).Choice := by
  intro n R hR
  obtain ⟨Y, hY, kY⟩ := (numR_lev hV hE R).mp hR
  -- x follows t in Y
  let P : ∀ S : Str.{u+1}, S.M → S.M → S.M → Prop := fun S Y t x => if n = 0 then S.E x Y else ∃ q, S.E q Y ∧ S.Pr q t x
  have bP {k : ℕ} {f g h : ∀ S : Str.{u+1}, (Fin k → S.M) → S.M} (hf : Vr k f) (hg : Vr k g) (hh : Vr k h) : Bd k fun S x => P S (f S x) (g S x) (h S x) := by
    by_cases e : n = 0
    · simp only [P, if_pos e]; exact Bd.mem hh hf
    · simp only [P, if_neg e]
      obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨l, hl⟩ := hh
      exact Bd.ex (Q := fun S x q => S.Pr q (g S x) (h S x)) ⟨i, hi⟩ (bd_pr ⟨Fin.last k, fun _ _ => rfl⟩ ⟨j.castSucc, fun S x => hj S _⟩ ⟨l.castSucc, fun S x => hl S _⟩)
  have kP (s : Fin n → Iio c) (x : Iio c) : P (ZV V) Y (otup (pl c s)) (place x.1).toZFSet ↔ sn s x ∈ R := by
    have e1 : otup (pl c (sn s x)) ∈ Y ↔ sn s x ∈ R := (kY _).trans ⟨fun ⟨s', h, e⟩ => by
      have : sn s x = s' := funext fun i => Subtype.ext (place_inj (congrFun (otup_inj e) i))
      rwa [this], fun h => ⟨_, h, rfl⟩⟩
    refine Iff.trans ?_ e1
    cases n with
    | zero =>
      simp only [P, if_true]
      exact Iff.rfl
    | succ n =>
      simp only [P, if_neg (Nat.succ_ne_zero n)]
      have e2 : otup (pl c (sn s x)) = ZFSet.pair (otup (pl c s)) (place x.1).toZFSet := by
        change ZFSet.pair (ztup _) _ = _
        congr 1
        · refine congrArg ztup (funext fun i => ?_)
          change (place (sn s x i.castSucc).1).toZFSet = _
          rw [show sn s x i.castSucc = s i from Fin.snoc_castSucc ..]; rfl
        · change (place (sn s x (Fin.last _)).1).toZFSet = _
          rw [show sn s x (Fin.last _) = x from Fin.snoc_last ..]
      rw [e2]
      constructor
      · rintro ⟨q, hq, k⟩; rw [prZ] at k; exact k ▸ hq
      · exact fun h => ⟨_, h, prZ.mpr rfl⟩
  have hF : ∀ i, SFun V ((![fun _ => Y, fun _ => (place c).toZFSet, fun s => otup (pl c s)] : Fin 3 → (Fin n → Iio c) → ZFSet.{u}) i) := by
    intro i
    match i with
    | 0 => exact sfun_const hV hE m hY
    | 1 => exact sfun_const hV hE m (lev_kap hE)
    | 2 => exact sfun_tup hV hE m n
  obtain ⟨G, hG, kG⟩ := sfun_skolem hV hE m hF c
    (R := fun S x => S.E (x 3) (x 1) ∧ (P S (x 0) (x 2) (x 3) ∨ (∀ y, S.E y (x 1) → ¬ P S (x 0) (x 2) y) ∧ ∀ z, S.E z (x 3) → False))
    (Bd.and (Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) (Bd.or (bP ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩)
      (Bd.and (Bd.all ⟨1, fun _ _ => rfl⟩ (bP ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).not) (Bd.all ⟨3, fun _ _ => rfl⟩ Bd.false))))
  have val (s : Fin n → Iio c) : G s ∈ (place c).toZFSet ∧ (P (ZV V) Y (otup (pl c s)) (G s) ∨ (∀ y ∈ (place c).toZFSet, ¬ P (ZV V) Y (otup (pl c s)) y) ∧ ∀ z ∈ G s, False) := by
    refine kG s ?_
    by_cases h : ∃ y ∈ (place c).toZFSet, P (ZV V) Y (otup (pl c s)) y
    · obtain ⟨y, hy, k⟩ := h
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      exact ⟨_, (ord_mem _ _).mpr (place_lt.mpr x.2), hy, .inl k⟩
    · push Not at h
      have h0 : (∅ : ZFSet.{u}) = (0 : Ordinal.{u}).toZFSet := Ordinal.toZFSet_zero.symm
      have pos : (0 : Ordinal.{u}) < place c := by
        obtain ⟨x⟩ := Filter.nonempty_of_neBot (inner (hE.limC (pos_type c)) m).D
        exact zero_le.trans_lt (place_lt.mpr x.2)
      exact ⟨∅, h0 ▸ (ord_mem _ _).mpr pos, h0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr pos, .inr ⟨h, fun z hz => ZFSet.notMem_empty z hz⟩⟩
  obtain ⟨f, hf, e⟩ := fn_of_sfun hV hE m hG fun s => (val s).1
  refine ⟨f, hf, fun s x hx => (kP s _).mp ?_⟩
  rw [← e]
  exact (val s).2.resolve_right fun k => k.1 _ (mem_kap.mpr ⟨x, rfl⟩) ((kP s x).mpr hx)

end Inner

/-! ### The iterate below the image of κ -/

section Iterates
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- The structure of the functions κⁿ → κ in L_δ[V]. -/
noncomputable abbrev inM : Measured (Iio c) := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2

/-- The function in L_δ[V] of a name. -/
theorem name_sname {f : (I → Iio c) → Iio c} (h : f ∈ (inM hE H).names I) : (fun s => (place (f s).1).toZFSet) ∈ SName c V I := by
  obtain ⟨n, g, a, hg, rfl⟩ := h
  exact ⟨n, fun t => (place (g t).1).toZFSet, a, sfun_ord ((normalAt_iff hE).mp H).1 hE hg, rfl⟩

/-- The element of M_I with the name f. -/
noncomputable def knm {f : (I → Iio c) → Iio c} (h : f ∈ (inM hE H).names I) : KI hE H I :=
  ⟨SIter.cl hE H ⟨_, name_sname hE H h⟩, ae_of_forall _ fun s => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (f s).2)⟩

theorem knm_le {f g : (I → Iio c) → Iio c} (hf : f ∈ (inM hE H).names I) (hg : g ∈ (inM hE H).names I) :
    knm hE H hf ≤ knm hE H hg ↔ (inM hE H).el f hf ≤ (inM hE H).el g hg := by
  rw [← not_lt, ← not_lt, Measured.el_lt]
  refine not_congr (iff_of_eq (congrArg (inM hE H).ae (Set.ext fun s => ?_)))
  exact Ordinal.toZFSet_mem_toZFSet_iff.trans place_lt

/-- **Each element below the image of κ has a name.** -/
theorem knm_onto (x : KI hE H I) : ∃ (f : (I → Iio c) → Iio c) (h : f ∈ (inM hE H).names I), knm hE H h = x := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  classical
  obtain ⟨F, hF⟩ := exists_cl hE H x.1
  obtain ⟨n, f, a, hf, e⟩ := F.2
  have h : Lg hE H I {s | F.1 s ∈ (place c).toZFSet} := by have := x.2; rw [← hF] at this; exact this
  let f₁ : (Fin n → Iio c) → ZFSet.{u} := fun t => if f t ∈ (place c).toZFSet then f t else ∅
  have pos {t} (k : f t ∈ (place c).toZFSet) : f₁ t = f t := if_pos k
  have neg {t} (k : f t ∉ (place c).toZFSet) : f₁ t = ∅ := if_neg k
  obtain ⟨d, -, hcd, hd⟩ := sfun_bound hE (k := 1) (F := fun _ => f) (fun _ => hf) c
  have h0 : (∅ : ZFSet.{u}) ∈ Lev V (place d) := by
    have := (ord_mem (V := V) (place d) 0).mpr ((zero_le).trans_lt hcd)
    rwa [Ordinal.toZFSet_zero] at this
  have hf₁ : SFun V f₁ := by
    have hF : ∀ i, SFun V ((![f, fun _ => (place c).toZFSet] : Fin 2 → (Fin n → Iio c) → ZFSet.{u}) i) :=
      Fin.forall_fin_two.mpr ⟨hf, sfun_const hV hE m (lev_kap hE)⟩
    refine sfun_def (k := 1) hE hF (d := d) (fun t => ?_) (Q := fun S x => (S.E (x 0) (x 1) ∧ x 2 = x 0) ∨ (¬ S.E (x 0) (x 1) ∧ ∀ z, S.E z (x 2) → False)) ?_ fun t y => ?_
    · by_cases k : f t ∈ (place c).toZFSet
      · rw [pos k]; exact hd 0 t
      · rw [neg k]; exact h0
    · bdf
    · change (f t ∈ (place c).toZFSet ∧ y = f t) ∨ (f t ∉ (place c).toZFSet ∧ ∀ z, z ∈ y → False) ↔ _
      by_cases k : f t ∈ (place c).toZFSet
      · rw [pos k]; simp [k]
      · rw [neg k, ZFSet.eq_empty]; simp [k]
  have kf₁ (t) : f₁ t ∈ (place c).toZFSet := by
    by_cases k : f t ∈ (place c).toZFSet
    · rw [pos k]; exact k
    · rw [neg k, ← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_pos hE H)
  obtain ⟨g, hg, kg⟩ := fn_of_sfun hV hE m hf₁ kf₁
  refine ⟨fun s => g (s ∘ a), ⟨n, g, a, hg, rfl⟩, Subtype.ext (Eq.trans ?_ hF)⟩
  refine (cl_eq hE H).mpr (AE.mono h fun s hs => ?_)
  have hs : F.1 s ∈ (place c).toZFSet := hs
  have es : F.1 s = f (s ∘ a) := congrFun e s
  rw [es] at hs
  change (place (g (s ∘ a)).1).toZFSet = F.1 s
  rw [es, ← pos hs, kg]

/-- **Moving indices up moves the elements up.** -/
theorem kmap_shift {σ τ : I → J} (hσ : StrictMono σ) (hτ : StrictMono τ) (le : ∀ i, σ i ≤ τ i) (x : KI hE H I) : kmap hE H hσ x ≤ kmap hE H hτ x := by
  obtain ⟨f, h, rfl⟩ := knm_onto hE H x
  have := Measured.shift (inner_choice ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2) (inner_const ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2)
    hσ hτ le ((inM hE H).el f h)
  rw [Measured.ext_el, Measured.ext_el] at this
  exact (knm_le hE H _ _).mpr this

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.kmap_shift

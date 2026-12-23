import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirImg
import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepIter

/-!
# A well-founded iterate of L_δ[V] is a level L_δ'[V']

δ is a closed limit of closed ordinals (not necessarily an epsilon number), V is normal on κ for the sets and functions in L_δ[V], and `dS` is the
iterate along I, made of the functions in L_δ[V].

`iterate_level`: **if the iterate is well-founded, it is isomorphic to (L_δ'[V'], ∈, V')**, where δ' ≥ δ is a closed limit of closed ordinals and V'
is normal on κ' < δ' for the sets and functions in L_δ'[V'].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### The transitive collapse -/

section Collapse
variable (S : Str.{u+1}) [Small.{u} S.M] (wf : WellFounded S.E)

/-- **The transitive collapse** of a well-founded structure. -/
noncomputable def coll : S.M → ZFSet.{u} := wf.fix fun p ih => ZFSet.range fun q : {q // S.E q p} => ih q.1 q.2

variable {S}
theorem mem_coll {p : S.M} {z : ZFSet.{u}} : z ∈ coll S wf p ↔ ∃ q, S.E q p ∧ coll S wf q = z := by
  rw [coll, wf.fix_eq, ZFSet.mem_range]
  exact ⟨fun ⟨q, h⟩ => ⟨q.1, q.2, h⟩, fun ⟨q, h, k⟩ => ⟨⟨q, h⟩, k⟩⟩

variable (ext : ∀ p q : S.M, (∀ z, S.E z p ↔ S.E z q) → p = q)
include ext

theorem coll_inj : Function.Injective (coll S wf) := by
  intro p
  induction p using wf.induction with
  | h p ih =>
    intro q e
    refine ext p q fun z => ⟨fun h => ?_, fun h => ?_⟩
    · have : coll S wf z ∈ coll S wf q := e ▸ (mem_coll wf).mpr ⟨z, h, rfl⟩
      obtain ⟨z', h1, h2⟩ := (mem_coll wf).mp this
      exact ih z h h2.symm ▸ h1
    · have : coll S wf z ∈ coll S wf p := e ▸ (mem_coll wf).mpr ⟨z, h, rfl⟩
      obtain ⟨z', h1, h2⟩ := (mem_coll wf).mp this
      exact ih z' h1 h2 ▸ h1

theorem coll_mem {p q : S.M} : coll S wf p ∈ coll S wf q ↔ S.E p q :=
  ⟨fun h => by obtain ⟨z, h1, h2⟩ := (mem_coll wf).mp h; exact coll_inj wf ext h2 ▸ h1, fun h => (mem_coll wf).mpr ⟨p, h, rfl⟩⟩

/-- The image of the predicate. -/
def cP : Set ZFSet.{u} := {x | ∃ p, S.P p ∧ coll S wf p = x}

omit ext in
theorem range_trans : Trans' (range (coll S wf)) := by
  rintro _ ⟨p, rfl⟩ y hy
  obtain ⟨q, -, h⟩ := (mem_coll wf).mp hy; exact ⟨q, h⟩

theorem coll_big {p : S.M} : coll S wf p ∈ cP wf ↔ S.P p := ⟨fun ⟨_, h, e⟩ => coll_inj wf ext e ▸ h, fun h => ⟨p, h, rfl⟩⟩

/-- **Bounded formulas** are true in S iff they are true for the images. -/
theorem coll_sat {n : ℕ} (φ : Fm n) (x : Fin n → S.M) : φ.Sat S x ↔ φ.Sat (ZV (cP wf)) fun i => coll S wf (x i) := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact (coll_mem wf ext).symm
  | eq i j => exact (coll_inj wf ext).eq_iff.symm
  | big i => exact (coll_big wf ext).symm
  | imp φ ψ h h' => exact imp_congr (h x) (h' x)
  | all j φ h =>
    have sn (q : S.M) : (fun i => coll S wf ((Fin.snoc x q : Fin (_+1) → S.M) i)) = (Fin.snoc (fun i => coll S wf (x i)) (coll S wf q) : Fin (_+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    constructor
    · intro k y hy
      obtain ⟨q, h1, rfl⟩ := (mem_coll wf).mp hy
      have := (h _).mp (k q h1); rw [sn] at this; exact this
    · intro k q hq
      refine (h _).mpr ?_
      rw [sn]; exact k _ ((mem_coll wf).mpr ⟨q, hq, rfl⟩)
end Collapse

/-! ### The iterate is small -/

theorem small_lev (V : Set ZFSet.{u}) (a : Ordinal.{u}) : Small.{u} (Lev V a) := by
  refine small_of_injective (β := {z // z ∈ ZFSet.vonNeumann a}) (f := fun y => ⟨y.1, ZFSet.mem_vonNeumann.mpr (rank_lt y.2)⟩) fun x y h => ?_
  exact Subtype.ext (congrArg (fun z : {z // z ∈ ZFSet.vonNeumann a} => z.1) h)

section Iterate
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

theorem small_iter (hL : Lims (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] : Small.{u} (DIter hL H I) := by
  haveI := small_lev V (typeLT A)
  let X := Σ n : ℕ, {f : (Fin n → Iio c) → Lev V (typeLT A) // SFun V fun s => (f s).1} × (Fin n → I)
  let g : X → DIter hL H I := fun x => cl hL H ⟨fun s => (x.2.1.1 (s ∘ x.2.2)).1, x.1, _, x.2.2, x.2.1.2, rfl⟩
  refine small_of_surjective (f := g) fun p => ?_
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  exact ⟨⟨n, ⟨fun s => ⟨f s, hf.into s⟩, hf⟩, a⟩, rfl⟩

variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

variable {I} in
/-- Each element of the iterate is an element of the image of an element of L_δ[V]. -/
theorem cst_cofinal (p : DIter hE.lims H I) : ∃ B, mem hE.lims H I p (cst hE H I B) := by
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  obtain ⟨d, hd, bd⟩ := sfun_bounded hE.lims hf
  obtain ⟨B, hB, kB⟩ := lev_set V d
  exact ⟨⟨B, lev_mono ((hE.lims.limit (pos_type c)).succ_lt hd).le hB⟩, ae_of_forall _ fun s => (kB _).mpr (bd _)⟩

/-- κ as an element of L_δ[V]. -/
noncomputable def kp (V : Set ZFSet.{u}) (c : A) : Lev V (typeLT A) := od V (typein_lt_type _ c)

/-- **The form of a well-founded iterate**, with the map. -/
theorem iterate_map (wf : WellFounded (mem hE.lims H I)) : ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}) (e : DIter hE.lims H I ≃ Lev V' δ'), LimC δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧
    V' ⊆ Lev V' δ' ∧ NormalAt V' κ' δ' ∧ (∀ p q, mem hE.lims H I p q ↔ (e p).1 ∈ (e q).1) ∧ (∀ p, big hE.lims H I p ↔ (e p).1 ∈ V') ∧
      (e (cst hE H I (kp V c))).1 = κ'.toZFSet := by
  haveI : Small.{u} (dS hE.lims H I).M := small_iter hE.lims H I
  have wf' : WellFounded (dS hE.lims H I).E := wf
  have ext : ∀ p q : (dS hE.lims H I).M, (∀ z, (dS hE.lims H I).E z p ↔ (dS hE.lims H I).E z q) → p = q := fun p q h => ext_iter hE H h
  let T := range (coll (dS hE.lims H I) wf')
  let j : Lev V (typeLT A) → T := fun x => ⟨coll (dS hE.lims H I) wf' (cst hE H I x), _, rfl⟩
  have hj : Bdd V (cP wf') j := fun n φ x => (cst_sat hE H φ x).symm.trans (coll_sat wf' ext φ _)
  have cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1 := by
    rintro ⟨_, p, rfl⟩
    obtain ⟨B, hB⟩ := cst_cofinal hE H p
    exact ⟨B, (coll_mem wf' ext).mpr hB⟩
  have hT : cP wf' ⊆ T := fun x ⟨p, _, e⟩ => ⟨p, e⟩
  obtain ⟨δ', κ', h1, h2, h3, h4, h5⟩ := image_normal hE (typein_lt_type _ c) (range_trans wf') hT hj cof H
  let e₀ : DIter hE.lims H I ≃ T := Equiv.ofInjective (coll (dS hE.lims H I) wf') (coll_inj wf' ext)
  refine ⟨δ', κ', cP wf', e₀.trans (Equiv.setCongr h2), h1, ?_, h3, h2 ▸ hT, h5, fun p q => (coll_mem wf' ext).symm, fun p => (coll_big wf' ext).symm, h4⟩
  -- the length
  refine le_of_forall_lt fun x hx => ?_
  have key : ∀ x (hx : x < typeLT A), x ≤ (j (od V hx)).1.rank := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      refine le_of_forall_lt fun y hy => (ih y hy (hy.trans hx)).trans_lt (ZFSet.rank_lt_of_mem ?_)
      exact hj.mem.mp (zmem.mpr hy : (od V (hy.trans hx)).1 ∈ (od V hx).1)
  exact (key x hx).trans_lt (rank_lt (V := cP wf') (by rw [← h2]; exact (j (od V hx)).2))

/-- **Theorem.** δ is a closed limit of closed ordinals, V is normal on κ for the sets and functions in L_δ[V], and the iterate along I is
well-founded. Then it is isomorphic to (L_δ'[V'], ∈, V') for a closed limit δ' ≥ δ of closed ordinals and a V' that is normal on some κ' < δ' for the
sets and functions in L_δ'[V']. -/
theorem iterate_level (wf : WellFounded (mem hE.lims H I)) : ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), LimC δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧
    NormalAt V' κ' δ' ∧ Nonempty (Str.Iso (dS hE.lims H I) (levZ V' δ')) := by
  obtain ⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -⟩ := iterate_map hE H I wf
  exact ⟨δ', κ', V', h1, h2, h3, h4, ⟨⟨e, h5, h6⟩⟩⟩

end Iterate
end Dir
end LogicUnity.CrossRepo.MainCoitPart

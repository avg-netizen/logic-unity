import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapWell

/-!
# How large the outer level must be

`wf_level`: **δ is ample, μ ≥ δ is a regular cardinal, κ < δ, and V is a normal measure on κ for the sets and functions in L_μ[V]. Then all iterates of (L_δ[V], ∈, V) along well-orders are
well-founded.** So for every δ the next regular cardinal is enough for the outer level.

`level_two_kappas`: the theorem on κ ≤ κ' with this hypothesis on both structures; the lengths δ, δ' need not be cardinals.

The proof carries a descending sequence for δ over to μ: the names are the same functions, and a set that is large for δ is large for μ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

theorem NormalAt.anti {V : Set ZFSet.{u}} {κ δ δ' : Ordinal.{u}} (h : δ ≤ δ') (H : NormalAt V κ δ') : NormalAt V κ δ where
  sub := H.sub
  empty := H.empty
  inter x hx y hy := H.inter x (lev_mono h hx) y (lev_mono h hy)
  ultra x hx := H.ultra x (lev_mono h hx)
  tail := H.tail
  normal f hf := H.normal f (lev_mono h hf)

/-- Large sets for a product, along an isomorphism of the sample points. -/
theorem ae_iso {Ω Ω' : Type u} [LinearOrder Ω] [LinearOrder Ω'] {I : Type v} [LinearOrder I] {D : Filter Ω} {D' : Filter Ω'} (φ : Ω' ≃ Ω) (h : ∀ X ∈ D, φ ⁻¹' X ∈ D')
    {T : Set (I → Ω)} (k : AE (fun _ => D) T) : AE (fun _ => D') {s : I → Ω' | φ ∘ s ∈ T} := by
  have key : ∀ (L : List I) (T : Set (I → Ω)) (b : I → Ω'), Q (fun _ => D) L T (φ ∘ b) → Q (fun _ => D') L {s | φ ∘ s ∈ T} b := by
    intro L
    induction L with
    | nil => intro T b k; exact k
    | cons i L ih =>
      intro T b k
      refine Filter.mem_of_superset (h _ k) fun x hx => ih T _ ?_
      have hx : Q (fun _ => D) L T (Function.update (φ ∘ b) i (φ x)) := hx
      have e : φ ∘ Function.update b i x = Function.update (φ ∘ b) i (φ x) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [e]; exact hx
  obtain ⟨F, T', h1, h2, h3⟩ := k
  exact ⟨F, {s | φ ∘ s ∈ T'}, fun s hs => h1 hs, fun s s' e hs => h2 _ _ (fun i hi => congrArg φ (e i hi)) hs, fun b => key _ _ _ (h3 _)⟩

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {μ : Cardinal.{u}} (r : μ.IsRegular) (le : typeLT A ≤ μ.ord) (Hμ : NormalAt V (place c) μ.ord)

include r le Hμ in
/-- **Well-foundedness from normality in a level at a regular cardinal.** -/
theorem wf_level (I : Type u) [LinearOrder I] [WellFoundedLT I] : WellFounded (SIter.mem hE H I) := by
  have hμ : ℵ₀ < μ := by
    have h1 : ω < μ.ord := ((omega_lt_kap hE H).trans (typein_lt_type _ c)).trans_le le
    rw [← ord_aleph0] at h1; exact ord_lt_ord.mp h1
  let B := μ.ord.ToType
  have tB : typeLT B = μ.ord := type_toType _
  have hB : Ample (typeLT B) := by rw [tB]; exact ample_card hμ
  obtain ⟨d, hd⟩ := place_onto (A := B) (o := place c) (by rw [tB]; exact (typein_lt_type _ c).trans_le le)
  have HB : NormalAt V (place d) (typeLT B) := by rw [hd, tB]; exact Hμ
  have hV := ((normalAt_iff hE).mp H).1
  have hV' := ((normalAt_iff hB).mp HB).1
  have m := ((normalAt_iff hE).mp H).2
  have m' := ((normalAt_iff hB).mp HB).2
  -- the sample points are the same
  have ex1 (x : Iio d) : ∃ y : Iio c, place y.1 = place x.1 := below ((place_lt.mpr x.2).trans_eq hd)
  have ex2 (y : Iio c) : ∃ x : Iio d, place x.1 = place y.1 := below ((place_lt.mpr y.2).trans_eq hd.symm)
  choose φ hφ using ex1
  choose ψ hψ using ex2
  let e : Iio d ≃ Iio c := ⟨φ, ψ, fun x => Subtype.ext (place_inj ((hψ _).trans (hφ _))), fun y => Subtype.ext (place_inj ((hφ _).trans (hψ _)))⟩
  have he (x : Iio d) : place (e x).1 = place x.1 := hφ x
  have hD (X : Set (Iio c)) (hX : X ∈ (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).D) : e ⁻¹' X ∈ (inner (hB.limC (pos_type d)) ((normalAt_iff hB).mp HB).2).D := by
    obtain ⟨Y, h1, h2, h3⟩ := hX
    refine Filter.mem_of_superset (x := e ⁻¹' Y) ?_ (preimage_mono h1)
    have h2 := (numb_lev hV hE Y).mp h2
    have h3 : os (place c) (im c Y) ∈ V := h3
    refine (sec_mem hV' hB m' (lev_mono (le.trans tB.ge) h2) fun z => mem_oim.trans ⟨?_, ?_⟩).mpr h3
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, by change e (e.symm x) ∈ Y; rwa [Equiv.apply_symm_apply], by rw [← he, Equiv.apply_symm_apply]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, hx, by rw [he]⟩
  have hS {n : ℕ} {f : (Fin n → Iio c) → ZFSet.{u}} (hf : SFun V f) : SFun V fun s : Fin n → Iio d => f (e ∘ s) := by
    obtain ⟨y, hy, ky⟩ := hf
    have ep (s : Fin n → Iio d) : pl c (e ∘ s) = pl d s := funext fun i => he (s i)
    refine ⟨y, lev_mono (le.trans tB.ge) hy, fun z => (ky z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨s, rfl⟩
      have es : e ∘ (e.symm ∘ s) = s := funext fun i => e.apply_symm_apply _
      exact ⟨e.symm ∘ s, by rw [← ep, es]; exact congrArg (fun t => ZFSet.pair (otup (pl c s)) (f t)) es.symm⟩
    · rintro ⟨s, rfl⟩; exact ⟨e ∘ s, by rw [ep]⟩
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  choose F hF using fun i => Quotient.exists_rep (g i)
  have step (i : ℕ) : Lg hE H I {s | (F (i+1)).1 s ∈ (F i).1 s} := by
    have : SIter.mem hE H I (g (i+1)) (g i) := hg i
    rw [← hF, ← hF] at this; exact this
  have nm (i : ℕ) : (fun s : I → Iio d => (F i).1 (e ∘ s)) ∈ SName d V I := by
    obtain ⟨n, f, a, hf, k⟩ := (F i).2
    exact ⟨n, _, a, hS hf, by rw [k]; rfl⟩
  refine (wellFounded_iff_isEmpty_descending_chain.mp (wf_inner hB HB r tB I)).elim ⟨fun i => SIter.cl hB HB ⟨_, nm i⟩, fun i => ?_⟩
  exact ae_iso e hD (step i)

include r le Hμ in
theorem wf_level_ord (I : Type u) [LinearOrder I] [WellFoundedLT I] : WellFoundedLT (OI hE H I) := wf_ord hE H I (wf_level hE H r le Hμ I)

variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {μ' : Cardinal.{u}} (r' : μ'.IsRegular) (le' : typeLT B ≤ μ'.ord) (Hμ' : NormalAt V' (place c') μ'.ord)

include r le Hμ hE' H' r' le' Hμ' in
/-- **κ ≤ κ', with normality in larger levels.** -/
theorem level_two_kappas {θ : Cardinal.{u}} (eθ : θ = Order.succ (2 ^ #(Iio c'))) (kk : place c ≤ place c') (hA : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT A)
    (hB : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT B) :
    ∃ (_ : ∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))) (a : Stage θ), kp hE H a = place c' ∧ Same (place c') (vv hE H a) V' (dl hE H a) (typeLT B) := by
  have w1 := fun a : Stage θ => wf_level_ord hE H r le Hμ (Iio a)
  have w2 := fun a : Stage θ => wf_level_ord hE' H' r' le' Hμ' (Iio a)
  exact ⟨w1, two_kappas_explicit hE H hE' H' eθ kk hA hB⟩

end Level
end Stg
end LogicUnity.CrossRepo.MainCoitPart

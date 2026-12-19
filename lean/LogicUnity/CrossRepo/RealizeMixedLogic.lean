import LogicUnity.CrossRepo.RealizeElementaryBack
import LogicUnity.CrossRepo.RealizeSeedPrefix
import LogicUnity.CrossRepo.MeasuresAgree

/-!
# Elementary embeddings of arbitrary mixed iterations

The application includes noncofinal embeddings. On each side truth
is decided on finitely many coordinates. A change of variables then
sends true formulas forward, including negations.
-/

namespace LogicUnity.CrossRepo.MixedIter

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds (nonempty_of_normalMeasure)
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

open FactLogic ImageCore ImageMover

variable {J : Type v} [LinearOrder J] (T : J → NormalMeasure Ω)
  {σ : I → J} (h : StrictMono σ) (w : ∀ i, T (σ i) = S i)

theorem val_emb (p : Ult S) :
    AE T {s | val T (emb S T h w p) s = val S p (s ∘ σ)} := by
  have e : mk T ((out S p).comp σ) = emb S T h w p := by rw [←emb_mk S T h w,mk_out]
  rw [←e]
  exact val_mk T _

theorem ae_seed (i : I) (A : Set Ω) (a : A ∈ (S i).U) :
    AE S {s | s i ∈ A} := by
  have u : Sup {i} {s : I → Ω | s i ∈ A} := by
    intro s t b (g : s i ∈ A)
    change t i ∈ A
    rwa [←b i (Finset.mem_singleton_self i)]
  refine ae_of_sup u fun b => ?_
  have l : srt ({i} : Finset I) = [i] := (srt_unique (List.pairwise_singleton _ _)
    fun _ => by simp).symm
  rw [l]
  refine Filter.mem_of_superset a fun x hx => ?_
  change update b i x i ∈ A
  rwa [Function.update_self]

variable [WellFoundedLT Ω] [WellFoundedLT I] [Nonempty I]

theorem konst_el : Elementary (konst S) := by
  have forward (φ : Fm) (v : ℕ → Ω) (a : Sat φ v) : Sat φ (konst S ∘ v) := by
    have e : AE S {s | ∀ k ∈ List.range (bd φ), val S (konst S (v k)) s = v k} :=
      (pres S).ae_list _ (fun k => {s | val S (konst S (v k)) s = v k})
        fun k _ => val_konst S (v k)
    apply (GenLos.los_fm (pres S) _ _).mpr
    exact e.mono fun s es => (sat_congr φ (v := v) (w := GenLos.vals (pres S) (konst S ∘ v) s)
      (fun k hk => (es k (List.mem_range.mpr hk)).symm)).mp a
  exact fun φ v => ⟨fun b => Classical.byContradiction fun t => forward (.neg φ) v t b,forward φ v⟩

theorem seed_core (i : I) : CoreI (seed S i) := by
  rw [coreI_iff_sat]
  intro n
  apply (GenLos.los_fm (pres S) _ _).mpr
  have a := ae_seed S i _ (core_measure_one (S i))
  refine (a.inter (val_seed S i)).mono fun s h => ?_
  change Sat (coreFm n) (fun _ => val S (seed S i) s)
  rw [show val S (seed S i) s = s i from h.2]
  exact (coreI_iff_sat _).mp h.1 n

variable [WellFoundedLT J] [Nonempty J]

theorem emb_el : Elementary (emb S T h w) := by
  have forward (φ : Fm) (v : ℕ → Ult S) (a : Sat φ v) : Sat φ (emb S T h w ∘ v) := by
    have e : AE T {s | ∀ k ∈ List.range (bd φ),
        val T (emb S T h w (v k)) s = val S (v k) (s ∘ σ)} :=
      (pres T).ae_list _ (fun k => {s | val T (emb S T h w (v k)) s = val S (v k) (s ∘ σ)})
        fun k _ => val_emb S T h w (v k)
    have b : AE S {s | Sat φ (GenLos.vals (pres S) v s)} :=
      (GenLos.los_fm (pres S) φ v).mp a
    apply (GenLos.los_fm (pres T) _ _).mpr
    refine ((ae_comp S T h w b).inter e).mono fun s hs => ?_
    exact (sat_congr φ (v := GenLos.vals (pres T) (emb S T h w ∘ v) s)
      (w := GenLos.vals (pres S) v (s ∘ σ)) (fun k hk => hs.2 k (List.mem_range.mpr hk))).mpr hs.1
  exact fun φ v => ⟨fun b => Classical.byContradiction fun t => forward (.neg φ) v t b,forward φ v⟩

theorem mixed_mover {f : I → I} (m : StrictMono f) (e : ∀ i, S (f i) = S i)
    (k : I) (low : ∀ i < k, f i = i) (high : k < f k) :
    MoverI (emb S S m e) (seed S k) := by
  refine (emb_el S S m e).mover (fun p hp => (fixed_iff S m e p).mpr
    fun i hi => low _ ((lt_seed_iff S _ _).mp hp i hi)) ?_
  rw [emb_seed]
  exact seed_increasing S high

theorem prefix_elementary (U : NormalMeasure Ω) : Elementary (prefixIso U) := by
  have nomax (x : TriplesMeasureSeeds.IterUlt U) : ∃ y, x < y := by
    refine Quotient.inductionOn x fun a => ?_
    exact ⟨_,TriplesMeasureSeeds.arity_le_lt_seed U a.fn⟩
  exact fun φ v => (MeasuresAgree.sat_iso (prefixIso U) nomax φ v).symm

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.konst_el
#print axioms LogicUnity.CrossRepo.MixedIter.seed_core
#print axioms LogicUnity.CrossRepo.MixedIter.emb_el
#print axioms LogicUnity.CrossRepo.MixedIter.mixed_mover
#print axioms LogicUnity.CrossRepo.MixedIter.prefix_elementary

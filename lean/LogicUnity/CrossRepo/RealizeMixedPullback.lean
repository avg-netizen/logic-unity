import LogicUnity.CrossRepo.RealizeMixedMap

/-!
# Mixed seed iterations preserve pullbacks and directed unions
-/

namespace LogicUnity.CrossRepo.MixedIter

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds (nonempty_of_normalMeasure)
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

variable {J K L : Type v} [LinearOrder J] [LinearOrder K] [LinearOrder L]
  (T : J → NormalMeasure Ω) (R : K → NormalMeasure Ω) (V : L → NormalMeasure Ω)

theorem seed_increasing : StrictMono (seed S) := by
  intro i j l
  apply (lt_seed_iff S _ _).mpr
  intro a m
  rw [support_seed,Finset.mem_singleton] at m
  exact m ▸ l

theorem wf_exact : WellFoundedLT (Ult S) ↔ WellFoundedLT I ∧ WellFoundedLT Ω := by
  constructor
  · intro a
    have c : StrictMono (konst S) := fun _ _ l => (konst_lt S).mpr l
    exact ⟨(seed_increasing S).wellFoundedLT,c.wellFoundedLT⟩
  · rintro ⟨u,v⟩
    infer_instance

theorem emb_congr {σ τ : I → J} (h : StrictMono σ) (w : ∀ i, T (σ i) = S i)
    (g : StrictMono τ) (u : ∀ i, T (τ i) = S i) (e : ∀ i, σ i = τ i) (p : Ult S) :
    emb S T h w p = emb S T g u p := (emb_eq_iff S T h w g u p).mpr fun i _ => e i

/-- A commuting square that is a pullback on indices is a pullback upstairs.
The point over a compatible pair is unique, even for disjoint ranges. -/
theorem pullback {a : I → J} {b : I → K} {f : J → L} {g : K → L}
    (ha : StrictMono a) (wa : ∀ i, T (a i) = S i)
    (hb : StrictMono b) (wb : ∀ i, R (b i) = S i)
    (hf : StrictMono f) (wf : ∀ i, V (f i) = T i)
    (hg : StrictMono g) (wg : ∀ i, V (g i) = R i)
    (sq : ∀ i, f (a i) = g (b i))
    (pb : ∀ j k, f j = g k → ∃ i, a i = j ∧ b i = k)
    (x : Ult T) (y : Ult R) :
    emb T V hf wf x = emb R V hg wg y ↔
      ∃! z, emb S T ha wa z = x ∧ emb S R hb wb z = y := by
  have comm (z) : emb T V hf wf (emb S T ha wa z) = emb R V hg wg (emb S R hb wb z) := by
    rw [←emb_comp S T ha wa V hf wf,←emb_comp S R hb wb V hg wg]
    exact emb_congr S V _ _ _ _ sq z
  constructor
  · intro e
    have c : ∀ j ∈ support T x, j ∈ Set.range a := by
      intro j hj
      have h : f j ∈ support V (emb R V hg wg y) := by
        rw [←e,support_emb]
        exact Finset.mem_image_of_mem f hj
      obtain ⟨k,hk⟩ := (emb_range R V hg wg _).mp ⟨y,rfl⟩ _ h
      obtain ⟨i,hi,_⟩ := pb j k hk.symm
      exact ⟨i,hi⟩
    obtain ⟨z,hz⟩ := (emb_range S T ha wa x).mpr c
    refine ⟨z,⟨hz,(emb_strictMono R V hg wg).injective ?_⟩,fun t ht =>
      (emb_strictMono S T ha wa).injective (ht.1.trans hz.symm)⟩
    rw [←comm,hz,e]
  · rintro ⟨z,⟨rfl,rfl⟩,_⟩
    exact comm z

section Directed
variable {α : Type*} [Nonempty α] {X : α → Type v} [∀ i, LinearOrder (X i)]
  (f : ∀ i, X i → I) (h : ∀ i, StrictMono (f i))

omit [LinearOrder I] [∀ i, LinearOrder (X i)] in
/-- Every finite portion of a directed union comes from one stage. -/
theorem common_stage (d : Directed (· ⊆ ·) (fun i => Set.range (f i)))
    (c : ∀ a, ∃ i, a ∈ Set.range (f i)) (F : Finset I) :
    ∃ i, ∀ a ∈ F, a ∈ Set.range (f i) := by
  classical
  choose t ht using c
  obtain ⟨i,hi⟩ := d.finset_le (F.image t)
  exact ⟨i,fun a ha => hi (t a) (Finset.mem_image_of_mem t ha) (ht a)⟩

theorem union_range (d : Directed (· ⊆ ·) (fun i => Set.range (f i))) :
    (∀ a, ∃ i, a ∈ Set.range (f i)) ↔
      ∀ p, ∃ i, p ∈ Set.range (emb (S ∘ f i) S (h i) (fun _ => rfl)) := by
  constructor
  · intro c p
    obtain ⟨i,hi⟩ := common_stage f d c (support S p)
    exact ⟨i,(emb_range _ _ _ _ _).mpr hi⟩
  · intro c a
    obtain ⟨i,hi⟩ := c (seed S a)
    exact ⟨i,(emb_range _ _ _ _ _).mp hi a (by rw [support_seed]; simp)⟩

end Directed
end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.wf_exact
#print axioms LogicUnity.CrossRepo.MixedIter.pullback
#print axioms LogicUnity.CrossRepo.MixedIter.union_range

import LogicUnity.CrossRepo.RealizeMixedSupport

/-!
# Natural support and exact ranges on mixed iterated ultrapowers

Measures may vary by index. All maps of indices must respect those measures.
No well-foundedness or inhabitance assumption is needed here.
-/

namespace LogicUnity.CrossRepo.MixedIter

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds (nonempty_of_normalMeasure)
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

variable {J K : Type v} [LinearOrder J] [LinearOrder K] (T : J → NormalMeasure Ω)
  {σ : I → J} (h : StrictMono σ) (w : ∀ i, T (σ i) = S i)

theorem emb_id (p : Ult S) : emb S S (σ := id) strictMono_id (fun _ => rfl) p = p := by
  refine Quotient.inductionOn p fun g => ?_
  exact (mk_eq S).mpr (ae_of_forall S fun _ => rfl)

theorem emb_comp (R : K → NormalMeasure Ω) {τ : J → K}
    (g : StrictMono τ) (u : ∀ j, R (τ j) = T j) (p : Ult S) :
    emb S R (g.comp h) (fun i => (u (σ i)).trans (w i)) p =
      emb T R g u (emb S T h w p) := by
  refine Quotient.inductionOn p fun f => ?_
  exact (mk_eq R).mpr (ae_of_forall R fun _ => rfl)

theorem support_emb_subset (p : Ult S) :
    support T (emb S T h w p) ⊆ (support S p).image σ := by
  conv_lhs => rw [←mk_name S p]
  exact support_mk T ((name S p).comp σ)

/-- Pull the least name back, padding outside the range by arbitrary samples. -/
theorem descend (q : Ult T) (r : ∀ j ∈ support T q, j ∈ Set.range σ) :
    ∃ p, emb S T h w p = q ∧ ∀ i ∈ support S p, σ i ∈ support T q := by
  let F := (support T q).preimage σ h.injective.injOn
  let f : Fn I Ω := ⟨fun s => (name T q).f (Function.extend σ s (dflt T)),F,by
    intro s t e
    refine (name T q).sup _ _ fun j hj => ?_
    obtain ⟨i,rfl⟩ := r j hj
    rw [h.injective.extend_apply,h.injective.extend_apply]
    exact e i (Finset.mem_preimage.mpr hj)⟩
  refine ⟨mk S f,?_,fun i hi => Finset.mem_preimage.mp (show i ∈ F from support_mk S f hi)⟩
  refine Eq.trans ?_ (mk_name T q)
  rw [emb_mk]
  refine (mk_eq T).mpr (ae_of_forall T fun s => ?_)
  refine (name T q).sup _ _ fun j hj => ?_
  obtain ⟨i,rfl⟩ := r j hj
  exact h.injective.extend_apply (s ∘ σ) _ i

theorem emb_range (q : Ult T) : q ∈ Set.range (emb S T h w) ↔
    ∀ j ∈ support T q, j ∈ Set.range σ := by
  constructor
  · rintro ⟨p,rfl⟩ j hj
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (support_emb_subset S T h w p hj)
    exact ⟨i,e⟩
  · intro r
    obtain ⟨p,e,_⟩ := descend S T h w q r
    exact ⟨p,e⟩

theorem support_emb (p : Ult S) :
    support T (emb S T h w p) = (support S p).image σ := by
  obtain ⟨a,e,c⟩ := descend S T h w (emb S T h w p)
    ((emb_range S T h w _).mp ⟨p,rfl⟩)
  have eq := (emb_strictMono S T h w).injective e
  subst a
  exact Finset.Subset.antisymm (support_emb_subset S T h w p) (Finset.image_subset_iff.mpr c)

/-- Two increasing enumerations of the same finite image agree on their domain. -/
theorem finite_rigidity {a b : I → J} (ha : StrictMono a) (hb : StrictMono b)
    {F : Finset I} (e : F.image a = F.image b) (i : I) (hi : i ∈ F) : a i = b i := by
  classical
  by_contra neq
  let G := F.filter fun j => a j ≠ b j
  have ng : G.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,neq⟩⟩
  let k := G.min' ng
  obtain ⟨hk,nk⟩ := Finset.mem_filter.mp (G.min'_mem ng)
  have prev (j : I) (hj : j ∈ F) (l : j < k) : a j = b j := by
    by_contra v
    exact l.not_ge (G.min'_le j (Finset.mem_filter.mpr ⟨hj,v⟩))
  rcases lt_or_gt_of_ne nk with lt|gt
  · obtain ⟨j,hj,q⟩ := Finset.mem_image.mp (e ▸ Finset.mem_image_of_mem a hk : a k ∈ F.image b)
    have jk := hb.lt_iff_lt.mp (q.trans_lt lt)
    exact (ha jk).ne ((prev j hj jk).trans q)
  · obtain ⟨j,hj,q⟩ := Finset.mem_image.mp (e.symm ▸ Finset.mem_image_of_mem b hk : b k ∈ F.image a)
    have jk := ha.lt_iff_lt.mp (q.trans_lt gt)
    exact (hb jk).ne ((prev j hj jk).symm.trans q)

theorem emb_eq_iff {τ : I → J} (g : StrictMono τ) (u : ∀ i, T (τ i) = S i)
    (p : Ult S) : emb S T h w p = emb S T g u p ↔ ∀ i ∈ support S p, σ i = τ i := by
  constructor
  · intro e
    apply finite_rigidity h g
    rw [←support_emb S T h w,←support_emb S T g u,e]
  · intro a
    conv_lhs => rw [←mk_name S p]
    conv_rhs => rw [←mk_name S p]
    rw [emb_mk,emb_mk]
    exact (mk_eq T).mpr (ae_of_forall T fun s =>
      (name S p).sup (s ∘ σ) (s ∘ τ) fun i hi => congrArg s (a i hi))

theorem fixed_iff {τ : I → I} (g : StrictMono τ) (u : ∀ i, S (τ i) = S i) (p : Ult S) :
    emb S S g u p = p ↔ ∀ i ∈ support S p, τ i = i := by
  have a := emb_eq_iff S S g u (σ := τ) (τ := id) strictMono_id (fun _ => rfl) p
  rw [emb_id] at a
  exact a

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.emb_comp
#print axioms LogicUnity.CrossRepo.MixedIter.emb_range
#print axioms LogicUnity.CrossRepo.MixedIter.support_emb
#print axioms LogicUnity.CrossRepo.MixedIter.emb_eq_iff
#print axioms LogicUnity.CrossRepo.MixedIter.fixed_iff

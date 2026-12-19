import LogicUnity.CrossRepo.RealizeMixedLabels

/-!
# Canonical equality for all interleavings of two samples

Equality after reindexing depends precisely on agreement on the least
support. Diagonal intersections make that test valid on individual
increasing samples simultaneously for all finite interleavings.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

variable {J : Type v} [LinearOrder J] (T : J → NormalMeasure Ω)

theorem test_shuffle (f : Fn I Ω) {a b : I → J}
    (ma : StrictMono a) (mb : StrictMono b) (ha : ∀ i, T (a i) = S i)
    (hb : ∀ i, T (b i) = S i) :
    AE T {z | f.f (z ∘ a) = f.f (z ∘ b) ↔ ∀ i ∈ support S (mk S f), a i = b i} := by
  let A := {z | f.f (z ∘ a) = f.f (z ∘ b)}
  have d : AE T A ↔ ∀ i ∈ support S (mk S f), a i = b i :=
    (mk_eq T (g:=f.comp a) (g':=f.comp b)).symm.trans (emb_eq_iff S T ma ha mb hb (mk S f))
  rcases dich T (sup_rel (· = ·) (f.comp a) (f.comp b)) with h|h
  · exact h.mono fun _ e => iff_of_true e (d.mp h)
  refine h.mono fun _ e => iff_of_false e fun m => ?_
  obtain ⟨_,x,y⟩ := ((d.mpr m).inter h).ne
  exact y x

/- Pull measure-one sets back along a labelling, allowing repeated labels. -/
omit [LinearOrder I] [LinearOrder J] in
theorem pull_sets [Finite J] (e : J → I) (D : J → Set Ω) (h : LargeSets (S ∘ e) D) :
    ∃ B, LargeSets S B ∧ ∀ j, B (e j) ⊆ D j := by
  classical
  let F := fun j i => if e j = i then D j else Set.univ
  refine ⟨fun i => ⋂ j, F j i,meet_sets S (D:=F) (fun j i => ?_),fun j x u => ?_⟩
  · by_cases z : e j = i
    · subst i
      simp only [F,if_pos rfl]
      exact h j
    simp only [F,if_neg z]
    exact Filter.univ_mem
  have m : x ∈ F j (e j) := Set.mem_iInter.mp u j
  simpa only [F,if_pos rfl] using m

def GoodShuffle (f : Fn I Ω) (e : J → I) (a b : I → J) (D : I → Set Ω) : Prop :=
  StrictMono a → StrictMono b → (∀ i, S (e (a i)) = S i) → (∀ i, S (e (b i)) = S i) →
  ∀ z : J → Ω, StrictMono z → (∀ k, z k ∈ D (e k)) →
    (f.f (z ∘ a) = f.f (z ∘ b) ↔ ∀ i ∈ support S (mk S f), a i = b i)

theorem shuffle_block [Fintype J] (f : Fn I Ω) (e : J → I) (a b : I → J) :
    ∃ D, LargeSets S D ∧ GoodShuffle S f e a b D := by
  by_cases valid : StrictMono a ∧ StrictMono b ∧ (∀ i, S (e (a i)) = S i) ∧
      (∀ i, S (e (b i)) = S i)
  · obtain ⟨ma,mb,wa,wb⟩ := valid
    obtain ⟨D,p,c⟩ := (ae_block _ _).mp (test_shuffle S (S ∘ e) f ma mb wa wb)
    obtain ⟨B,u,v⟩ := pull_sets S e D p
    exact ⟨B,u,fun _ _ _ _ z m w => c z m (fun j => v j (w j))⟩
  exact ⟨fun _ => Set.univ,fun _ => Filter.univ_mem,fun m n h l => (valid ⟨m,n,h,l⟩).elim⟩

variable [Fintype I]

theorem all_shuffles (f : Fn I Ω) :
    ∃ D, LargeSets S D ∧
      ∀ (n : ℕ) (e : Positions.{v} n → I) (a b : I → Positions.{v} n), GoodShuffle S f e a b D := by
  classical
  let Config (n : ℕ) := (Positions.{v} n → I) × (I → Positions.{v} n) × (I → Positions.{v} n)
  choose B p h using (fun (n : ℕ) (c : Config n) => shuffle_block S f c.1 c.2.1 c.2.2)
  let D := fun i => ⋂ n, ⋂ c, B n c i
  refine ⟨D,fun i => (S i).countable _ fun n => (meet_sets S (p n)) i,?_⟩
  intro n e a b ma mb wa wb z mz dz
  exact h n (e,a,b) ma mb wa wb z mz fun j =>
    Set.mem_iInter.mp (Set.mem_iInter.mp (dz j) n) (e,a,b)

theorem canonical_block (f : Fn I Ω) :
    ∃ D, LargeSets S D ∧
      ∀ x y : I → Ω, StrictMono x → StrictMono y → (∀ i, x i ∈ D i) → (∀ i, y i ∈ D i) →
        (f.f x = f.f y ↔ ∀ i ∈ support S (mk S f), x i = y i) := by
  obtain ⟨A,p,g⟩ := all_shuffles S f
  obtain ⟨B,q,c⟩ := separate S
  let D := fun i => A i ∩ B i
  refine ⟨D,fun i => (S i).U.inter_mem (p i) (q i),?_⟩
  intro x y m n a b
  have l : ∀ i j u, u ∈ D i → u ∈ D j → S i = S j :=
    fun i j u x y => c i j u x.2 y.2
  obtain ⟨k,e,z,t,r,mz,mt,mr,rfl,rfl,wt,wr,d⟩ := merge S l m n a b
  rw [g k e t r mt mr wt wr z mz (fun i => (d i).1)]
  simp only [Function.comp_apply,mz.injective.eq_iff]

theorem canonical_ae (f : Fn I Ω) :
    ∃ R, AE S R ∧ ∀ x ∈ R, ∀ y ∈ R, f.f x = f.f y ↔
      ∀ i ∈ support S (mk S f), x i = y i := by
  obtain ⟨D,p,h⟩ := canonical_block S f
  have b := ae_finite S (fun i s => s i ∈ D i) (fun i => ae_seed S i _ (p i))
  exact ⟨_,(ae_strict S).inter b,fun x a y c => h x y a.1 c.1 a.2 c.2⟩

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.test_shuffle
#print axioms LogicUnity.CrossRepo.MixedIter.shuffle_block
#print axioms LogicUnity.CrossRepo.MixedIter.all_shuffles
#print axioms LogicUnity.CrossRepo.MixedIter.canonical_block
#print axioms LogicUnity.CrossRepo.MixedIter.canonical_ae

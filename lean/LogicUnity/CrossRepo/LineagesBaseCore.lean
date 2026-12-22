import LogicUnity.CrossRepo.LineagesAnchor

/-!
# The entire signed two-row core, and the anchored subproblem at order three
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}

open RnWilken2018Independence
open RnCarlson313 (coord coord_covers value value_lt_coreBound)
open RnCoreConverse313 (agreement)

theorem coord_below {c : ℕ} (P : pattern 2 c) (i : Fin (size c)) : coord c i < coreBound :=
  (coord_le_value P i).trans_lt (value_lt_coreBound c)

theorem coord_test {c : ℕ} (P : pattern 2 c) {f : Fin (size c) → Ord}
    (M : StrictMono f) (B : f ≤ coord c)
    (J : ∀ i j, Q 1 (coord c i) (coord c j) → Q 1 (f i) (f j))
    (K : ∀ i j, Q 2 (coord c i) (coord c j) → Q 2 (f i) (f j)) : f = coord c := by
  refine le_antisymm B (fun i => RnCarlson313.coord_le P ⟨M,?_⟩ i)
  intro k s u v r
  have a := agreement (coord c u) _ (coord_below P v)
  have b := agreement (f u) (f v) ((B v).trans_lt (coord_below P v))
  have t := (coord_covers P).2 k s u v r
  interval_cases k
  · exact M.monotone (show u ≤ v from r)
  · exact b.1.mp (J u v (a.1.mpr t))
  · exact b.2.mp (K u v (a.2.mpr t))

theorem compact_pin (s : x < coreBound) : ∃ d < coreBound, Pin d x := by
  obtain ⟨c,P,i,rfl⟩ := (exists_descriptivePattern_iff_lt_coreBound x).mpr s
  let F := Finset.univ.image (coord c)
  have E (j : Fin (size c)) : coord c j ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨value c,value_lt_coreBound c,F,E i,?_,?_⟩
  · intro y h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact coord_le_value P j
  · intro g T
    have M : StrictMono (g ∘ coord c) :=
      fun j k l => T.mono _ (E j) _ (E k) ((coord_covers P).1 l)
    exact congrFun (coord_test P M (fun j => T.down _ (E j))
      (fun j k => T.one _ (E j) _ (E k)) (fun j k => T.two _ (E j) _ (E k))) i

theorem signed_base (s : x < coreBound) : x ∈ sourceCore 2 false Q := by
  obtain ⟨c,P,i,rfl⟩ := (exists_descriptivePattern_iff_lt_coreBound x).mpr s
  refine ⟨_,_,coord c,⟨⟨(coord_covers P).1,by simp,rfl⟩,?_⟩,i,rfl⟩
  intro g H L
  have E := (signedDiagram_exact.mp H.2.2).1
  exact coord_test P H.1 L (fun j k => (E ⟨1,by decide⟩ j k).mpr)
    (fun j k => (E ⟨2,by decide⟩ j k).mpr)

/-- Reflection at C supplies the previously explicit least-signed-below hypothesis. -/
theorem least_signed : LeastSignedBelow Q coreBound := by
  intro m f M
  let F := Finset.univ.image f
  have E (i : Fin m) : f i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let u := max coreBound (F.sup id + 1)
  have b (x : Ord) (p : x ∈ F) : x < u :=
    ((show x ≤ F.sup id from Finset.le_sup (f := id) p).trans_lt
      (Order.lt_succ _)).trans_le (le_max_right _ _)
  have A := (Alexander313.Wilken.PureRelations.R1_iff_finiteReflection coreBound u).mp
    (coreBound_rowOne_all hQ (le_max_left _ _))
  obtain ⟨g,G,J,_,l,p,q⟩ := A.2 F b
  have L : StrictMono (g ∘ f) := fun i j r => (l _ (E i) _ (E j)).mpr (M r)
  refine ⟨g ∘ f,L,fun i => G _ (E i),signedDiagram_exact.mpr ⟨?_,by simp⟩,?_⟩
  · intro k i j
    fin_cases k
    · exact (L.le_iff_le.trans M.le_iff_le.symm)
    · exact p _ (E i) _ (E j)
    · exact q _ (E i) _ (E j)
  · intro i
    rcases lt_or_ge (f i) coreBound with h|h
    · exact (J _ (E i) h).le
    exact (G _ (E i)).le.trans h

theorem signed_two : sourceCore 2 false Q = Set.Iio coreBound := by
  refine Set.Subset.antisymm ?_ (fun _ h => signed_base h)
  rintro x ⟨m,d,f,H,i,rfl⟩
  obtain ⟨g,G,B,E,L⟩ := least_signed m f H.1.1
  have W := H.2 g ⟨G,by simp,E.trans H.1.2.2⟩ L
  exact W ▸ (show g i ∈ Set.Iio coreBound from B i)

theorem three_below (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (s : coreBound ≤ a) (u : x < coreBound) : x ∈ sourceCore 3 false R := by
  obtain ⟨d,v,P⟩ := compact_pin u
  exact (P.weaken (v.le.trans s)).mem H A

theorem three_relative (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    sourceCore 3 false R ∩ Set.Iic b = Set.Iio coreBound ∪ AnchoredCore₂ Q a b := by
  have s := (R3CoreAgreement.coreBound_lt_third_source H A.1 A.2.1).le
  exact first_third_core_relative H hQ A (s.trans A.1.le) least_signed
    (fun _ h => three_below H A s h)

#print axioms compact_pin
#print axioms least_signed
#print axioms signed_two
#print axioms three_relative

end
end LogicUnity.CrossRepo.Lineages

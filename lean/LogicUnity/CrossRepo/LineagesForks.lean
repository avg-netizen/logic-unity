import LogicUnity.CrossRepo.LineagesBlocks
import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq

/-!
# Finite tests at a limit of shift walls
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
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}

/-- Every earlier point is separated from the boundary by a completed block. -/
def Walls (x : Ord) := ∀ y < x, ∃ z < x, y ≤ z ∧ ShiftWall Q z

theorem Walls.far (W : Walls x) (l : y < x) (r : Q 1 y x) : Far y := by
  obtain ⟨z,h,m,T⟩ := W y l
  intro u p
  rcases le_or_gt u x with s|s
  · exact rows1_between hQ p s r
  exact ((T y m).1 x u h (h.trans s)).mp r

theorem walls_mul (p : 0 < x) (H : ShiftWall Q x) : Walls (x * ω) := by
  intro y l
  obtain ⟨j,e⟩ := exists_mul_nat_lt_of_lt_mul_omega l
  exact ⟨_,mul_nat_lt_mul_omega p j,e.le,H.mul_nat hQ j⟩

theorem pin_fork (W : Walls x) (B : x ≤ d) (R : Far x)
    (J : ∀ u < x, Far u → ¬ P3ChainFork Q k n u)
    (m s : Fin k → Ord) (t : Fin n → Ord)
    (A : ∀ i, x < m i ∧ m i < s i ∧ Q 2 x (m i) ∧ Q 1 (m i) (s i))
    (M : ∀ i j, i < j → s i < m j)
    (D : StrictMono t) (E : ∀ j, x < t j ∧ (∀ i, s i < t j) ∧ Q 2 x (t j))
    (H : ∀ i, s i ≤ d) (K : ∀ j, t j ≤ d) : Pin d x := by
  let F := insert x (Finset.univ.image m ∪ Finset.univ.image s ∪ Finset.univ.image t)
  have X : x ∈ F := Finset.mem_insert_self _ _
  have I (i) : m i ∈ F := by simp [F]
  have S (i) : s i ∈ F := by simp [F]
  have T (i) : t i ∈ F := by simp [F]
  refine ⟨F,X,?_,?_⟩
  · intro y w
    simp only [F,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,
      true_and] at w
    rcases w with rfl|((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact B
    · exact (A i).2.1.le.trans (H i)
    · exact H i
    · exact K i
  intro g P
  rcases (P.down x X).eq_or_lt with e|l
  · exact e
  have U := W.far l (rows1_between hQ l.le B (P.far x X R))
  refine (J _ l U ⟨g ∘ m,g ∘ s,?_,?_,g ∘ t,?_,?_⟩).elim
  · exact fun i => ⟨P.mono _ X _ (I i) (A i).1,P.mono _ (I i) _ (S i) (A i).2.1,
      P.two _ X _ (I i) (A i).2.2.1,P.one _ (I i) _ (S i) (A i).2.2.2⟩
  · exact fun i j l => P.mono _ (S i) _ (I j) (M i j l)
  · exact fun i j l => P.mono _ (T i) _ (T j) (D l)
  · exact fun j => ⟨P.mono _ X _ (T j) (E j).1,
      fun i => P.mono _ (S i) _ (T j) ((E j).2.1 i),P.two _ X _ (T j) (E j).2.2⟩

theorem Pin.next (P : Pin d x) (U : Pin d u) (l : u < y) (b : y ≤ d)
    (R : Q 2 x y) (N : ∀ z, u < z → Q 2 x z → y ≤ z) : Pin d y := by
  obtain ⟨F,i,A,E⟩ := P
  obtain ⟨G,j,B,H⟩ := U
  let V := insert y (F ∪ G)
  have I : F ⊆ V := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have J : G ⊆ V := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have Y : y ∈ V := Finset.mem_insert_self _ _
  refine ⟨V,Y,?_,?_⟩
  · intro z r
    simp only [V,Finset.mem_insert,Finset.mem_union] at r
    rcases r with rfl|r|r
    · exact b
    · exact A _ r
    · exact B _ r
  intro g T
  have a := T.mono _ (J j) _ Y l
  have r := T.two _ (I i) _ Y R
  rw [E g (T.sub I)] at r
  rw [H g (T.sub J)] at a
  exact le_antisymm (T.down _ Y) (N _ a r)

theorem Pin.interval (P : Pin d x) (S : Band x) (B : x+coreBound ≤ d) (l : x ≤ y)
    (a : y < x+coreBound) : Pin d y := by
  have e := Ordinal.add_sub_cancel_of_le l
  have r : y-x < coreBound := (add_lt_add_iff_left x).mp (e.trans_lt a)
  have W := P.inside S B r
  rwa [e] at W

#print axioms pin_fork
#print axioms Pin.next
#print axioms Pin.interval

end
end LogicUnity.CrossRepo.Lineages

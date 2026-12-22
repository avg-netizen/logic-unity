import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega
import LogicUnity.CrossRepo.RnWilken2018Independence
import Proofs.N61.FirstThirdAnchoredCore
import Proofs.Dec5.F.FirstPair

/-!
# II-7. Pinning an ordinal by testing reach to the first strict third-row source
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

abbrev Q := RnWilken313.rows
theorem hQ : presents (· ≤ 2) false Q := RnWilken313.presents_rows

def Far (x : Ord) := ∀ y, x ≤ y → Q 1 x y

/-- A downward move of a finite support. A point with unlimited reach must still
reach d after the move. Only the necessary positive information is imposed. -/
structure Trial (d : Ord) (F : Finset Ord) (g : Ord → Ord) : Prop where
  down : ∀ x ∈ F, g x ≤ x
  mono : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y
  one : ∀ x ∈ F, ∀ y ∈ F, Q 1 x y → Q 1 (g x) (g y)
  two : ∀ x ∈ F, ∀ y ∈ F, Q 2 x y → Q 2 (g x) (g y)
  far : ∀ x ∈ F, Far x → Q 1 (g x) d

def Pin (d x : Ord) : Prop := ∃ F : Finset Ord,
  x ∈ F ∧ (∀ y ∈ F, y ≤ d) ∧ ∀ g : Ord → Ord, Trial d F g → g x = x

theorem Trial.sub (T : Trial d F g) (S : G ⊆ F) : Trial d G g where
  down x h := T.down x (S h)
  mono x h y k := T.mono x (S h) y (S k)
  one x h y k := T.one x (S h) y (S k)
  two x h y k := T.two x (S h) y (S k)
  far x h := T.far x (S h)

theorem Pin.le (P : Pin d x) : x ≤ d := by
  obtain ⟨F,h,B,_⟩ := P
  exact B x h

theorem Pin.weaken (P : Pin d x) (a : d ≤ t) : Pin t x := by
  obtain ⟨F,h,B,E⟩ := P
  refine ⟨F,h,fun y hy => (B _ hy).trans a,fun g T => E g
    ⟨T.down,T.mono,T.one,T.two,?_⟩⟩
  exact fun y k u => rows1_between hQ ((T.down _ k).trans (B _ k)) a (T.far _ k u)

theorem pin_zero (d : Ord) : Pin d 0 :=
  ⟨{0},by simp,by simp,fun _ T => le_antisymm (T.down 0 (by simp)) zero_le⟩

theorem pin_core : Pin coreBound coreBound := by
  refine ⟨{coreBound},by simp,by simp,?_⟩
  intro g T
  rcases (T.down coreBound (by simp)).eq_or_lt with e|e
  · exact e
  exact (coreBound_min1_of hQ _ e (T.far coreBound (by simp)
    (fun _ s => coreBound_rowOne_all hQ s))).elim

/-- A pinned point occurs in an actual signed minimal tuple. The two extra coordinates
are fixed in any downward move by minimality of the first third-row pair. -/
theorem Pin.mem (P : Pin a x) (H : presents (· ≤ 3) false R)
    (A : FirstStrictPair R 3 a b) : x ∈ sourceCore 3 false R := by
  obtain ⟨F,p,B,E⟩ := P
  let V := insert a (insert b F)
  have inc : F ⊆ V := fun y w => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem w)
  have va : a ∈ V := by simp [V]
  have vb : b ∈ V := by simp [V]
  let e : Fin V.card ≃o V := V.orderIsoOfFin rfl
  let f : Fin V.card → Ord := fun i => (e i).val
  have K : StrictMono f := fun _ _ l => e.strictMono l
  obtain ⟨w,W,L⟩ := exists_signed_minimal_below
    (R := R) (n := 3) (additive := false) (d := signedDiagram R 3 false f)
    (f := f) ⟨K,by simp,rfl⟩
  let j (y : Ord) (h : y ∈ V) := e.symm ⟨y,h⟩
  let g : Ord → Ord := fun y => if h : y ∈ V then w (j y h) else y
  have X (y : Ord) (h : y ∈ V) : f (j y h) = y := by simp [f,j]
  have Y (y : Ord) (h : y ∈ V) : g y = w (j y h) := dif_pos h
  have D (y : Ord) (h : y ∈ V) : g y ≤ y :=
    (Y _ h).trans_le ((L _).trans_eq (X _ h))
  have M (u : Ord) (l : u ∈ V) (v : Ord) (r : v ∈ V) (i : u < v) : g u < g v := by
    rw [Y _ l,Y _ r]
    exact W.1.1 (K.lt_iff_lt.mp (by rwa [X,X]))
  have Z (k : ℕ) (t : k ≤ 3) (u : Ord) (l : u ∈ V) (v : Ord) (r : v ∈ V) :
      R k (g u) (g v) ↔ R k u v := by
    rw [Y _ l,Y _ r]
    simpa only [X] using (signedDiagram_exact.mp W.1.2.2).1
      ⟨k,Nat.lt_succ_of_le t⟩ (j _ l) (j _ r)
  have ga := le_antisymm (D a va) (A.2.2 _ _ (M a va b vb A.1)
    ((Z 3 le_rfl a va b vb).mpr A.2.1)).1
  have J (k : ℕ) (t : k ≤ 2) (u : Ord) (l : u ∈ V) (v : Ord) (r : v ∈ V)
      (s : v ≤ a) : Q k u v → Q k (g u) (g v) := by
    have H' := signed_lower_agree_through_first H hQ A k t
    exact fun z => (H' _ _ ((D v r).trans (s.trans A.1.le))).mp
      ((Z k (by omega) u l v r).mpr ((H' _ _ (s.trans A.1.le)).mpr z))
  have gx := E g ⟨fun _ h => D _ (inc h),fun _ l _ r => M _ (inc l) _ (inc r),
    fun _ l _ r => J 1 (by decide) _ (inc l) _ (inc r) (B _ r),
    fun _ l _ r => J 2 le_rfl _ (inc l) _ (inc r) (B _ r),
    fun _ h r => by simpa only [ga] using J 1 (by decide) _ (inc h) a va le_rfl (r _ (B _ h))⟩
  exact ⟨_,_,w,W,⟨j x (inc p),(Y _ (inc p)).symm.trans gx⟩⟩

#print axioms pin_core
#print axioms Pin.mem

end
end LogicUnity.CrossRepo.Lineages

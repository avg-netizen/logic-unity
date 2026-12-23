import LogicUnity.CrossRepo.DotWitnessReverseSlackBarrier
import LogicUnity.CrossRepo.DotWitnessReverseThinBarrier

namespace LogicUnity.CrossRepo.DotWitnessReverseWideSeam

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawStableCopy RealizeTapeRecognition RealizeTapePointwise
open RealizeRowSolver (witness)
open DotWitnessReverseBlock (chart_dyadic_steps)

private theorem list_gap {zs : List ℕ} (L : zs.length = 3 ∨ zs.length = 4)
    (S : zs.Pairwise (·<·)) (W : (witness zs 1).isSome = true) :
    2*fromEnd zs 2 ≤ zs.headD 0 + fromEnd zs 1 := by
  rcases L with L|L
  · obtain ⟨a,b,c,rfl⟩ : ∃ a b c, zs=[a,b,c] := by
      rcases zs with _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩ <;> simp_all
    change 2*b ≤ a+c
    exact RealizeTapeGaps.triple (show a<b from (List.pairwise_cons.mp S).1 b (by simp)) W
  · obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, zs=[a,b,c,d] := by
      rcases zs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,t⟩⟩⟩⟩ <;> simp_all
    change 2*c ≤ a+d
    exact (RealizeTapeGaps.four
      (show a<b from (List.pairwise_cons.mp S).1 b (by simp))
      (show b<c from (List.pairwise_cons.mp (List.pairwise_cons.mp S).2).1 c (by simp)) W).2

/-- A producing row of stride one cannot contract the last chart gap. -/
theorem thin_gap {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j : ℕ} (J : 0 < j) (Top : j+1 < xs.length)
    (Thin : (P.getD (j-1) ([],0)).2=1) :
    2*read xs j ≤ read xs (j-1)+read xs (j+1) := by
  let k := j-1
  have K : k<P.length := by have := X.length; dsimp [k]; omega
  let r := P[k]'K
  have A : RowAt j r := by
    have := X.valid.rows k K
    rwa [show k+1=j by dsimp [k];omega] at this
  have Step : r.2=1 := by
    simpa only [List.getD_eq_getElem _ _ K,r,k] using Thin
  have Len : r.1.length=3 ∨ r.1.length=4 := by have := A.step; rcases A.step with h|h|h <;> omega
  let zs := r.1.map (read xs)
  have ZS : zs.Pairwise (·<·) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro a b AP BP AB
    exact read_lt X.sorted ((List.pairwise_iff_getElem.mp A.increasing) _ _ AP BP AB)
      ((A.entry_le (List.getElem_mem BP)).trans_lt Top)
  have W : (witness zs 1).isSome = true := by rw [←Step]; exact X.rows r (List.getElem_mem K)
  have G := list_gap (zs:=zs) (by simpa [zs] using Len) ZS W
  have B : fromEnd zs 2=read xs j := by
    unfold zs
    rw [fromEnd_map _ _ (by decide) (by have := A.nontrivial;omega),A.own]
  have C : fromEnd zs 1=read xs (j+1) := by
    unfold zs
    rw [fromEnd_map _ _ (by decide) (by have := A.nontrivial;omega),A.next]
  have HP : 0<r.1.length := by have := A.nontrivial;omega
  let a := r.1[0]'HP
  have P : a<j := by
    have U := (List.pairwise_iff_getElem.mp A.increasing) 0 (r.1.length-2) HP
      (by have := A.nontrivial;omega) (by have := A.nontrivial;omega)
    have E := A.own
    unfold fromEnd at E
    rw [List.getD_eq_getElem _ _ (by have := A.nontrivial;omega)] at E
    exact U.trans_eq E
  have E : zs.headD 0 = read xs a := by
    have Z : 0<zs.length := by simpa [zs] using HP
    have Head (L : List ℕ) (B : 0<L.length) : L.headD 0 = L[0] := by
      cases L with
      | nil => simp at B
      | cons => rfl
    rw [Head zs Z]
    change (r.1.map (read xs))[0] = _
    rw [List.getElem_map]
  have LE : read xs a≤read xs (j-1) :=
    (show a≤j-1 by omega).eq_or_lt.elim (fun h => by rw [h])
      (fun h => (read_lt X.sorted h (by omega)).le)
  rw [B,C,E] at G
  omega

/-- The additive counterexample geometry forces a contracted gap
at some step from the request-pin region up to the owner. The first
three gaps cannot all be at most the later additive gap because the
admitted chart doubles across the successive returned blocks. -/
theorem forced_gap_contracts {H : Leveled} {P : Pat} {xs : List ℕ}
    (X : Admitted P xs) {i b v n : ℕ}
    (I : 0 < i) (L : i+2≤b) (B : b<v) (V : v<xs.length)
    (Start : read xs 0 < 2^n) (Low : 2^n ≤ read xs i) (High : read xs i < 2^(n+1))
    (Short : read xs v ≤ read xs b+read xs i) :
    ∃ j, i<j ∧ j≤b ∧ read xs (j-1)+read xs (j+1)<2*read xs j := by
  classical
  by_contra! No
  let G (j : ℕ) := read xs (j+1)-read xs j
  have Mono : ∀ j, i<j → j≤b → G (j-1)≤G j := by
    intro j A J
    have D := No j A J
    have Q : j-1+1=j := by omega
    dsimp [G]
    rw [Q]
    omega
  have All (j m : ℕ) (J : i≤j) (F : j≤m) (M : m≤b) : G j ≤ G m := by
    induction m,F using Nat.le_induction with
    | base => exact le_rfl
    | succ m K IH =>
      have A : G m ≤ G (m+1) := by simpa using Mono (m+1) (by omega) (by omega)
      exact (IH (by omega)).trans A
  have Each (j : ℕ) (J : i≤j) (F : j≤b) := All j b J F le_rfl
  have T : read xs (b+1) ≤ read xs v :=
    (show b+1≤v by omega).eq_or_lt.elim (fun h => by rw [h]) (fun h => (read_lt X.sorted h V).le)
  have Gb : G b ≤ read xs i := by dsimp [G];omega
  have a := (Each i le_rfl (by omega)).trans Gb
  have c := (Each (i+1) (by omega) (by omega)).trans Gb
  have d := (Each (i+2) (by omega) (by omega)).trans Gb
  have Dyadic := chart_dyadic_steps H X I Start Low 3 (by omega)
  rw [show (2:ℕ)^(n+3)=8*2^n by rw [pow_add];norm_num;ring] at Dyadic
  rw [show (2:ℕ)^(n+1)=2*2^n by rw [pow_succ,Nat.mul_comm]] at High
  dsimp [G] at a c d
  rw [show i+1+1=i+2 by omega] at c
  rw [show i+2+1=i+3 by omega] at d
  omega

/-- In particular the contraction must come from a separate wide
producer; a stride-one producer cannot contract the incoming gap. -/
theorem forced_extra_wide {H : Leveled} {P : Pat} {xs : List ℕ}
    (X : Admitted P xs) {i b v n : ℕ}
    (I : 0 < i) (L : i+2≤b) (B : b<v) (V : v<xs.length)
    (Start : read xs 0 < 2^n) (Low : 2^n ≤ read xs i) (High : read xs i < 2^(n+1))
    (Short : read xs v ≤ read xs b+read xs i) :
    ∃ j, i<j ∧ j≤b ∧ 1<(P.getD (j-1) ([],0)).2 := by
  obtain ⟨j,J,Lj,Gap⟩ := forced_gap_contracts (H:=H) X I L B V Start Low High Short
  refine ⟨j,J,Lj,?_⟩
  by_contra! Small
  have K : j-1<P.length := by have := X.length; omega
  have Pos := (X.valid.rows (j-1) K).step_pos
  have Thin : (P.getD (j-1) ([],0)).2 = 1 := by
    rw [List.getD_eq_getElem _ _ K] at Small ⊢
    omega
  exact Gap.not_ge (thin_gap X (by omega) (by omega) Thin)

#print axioms forced_gap_contracts

#print axioms thin_gap
#print axioms forced_extra_wide

end LogicUnity.CrossRepo.DotWitnessReverseWideSeam


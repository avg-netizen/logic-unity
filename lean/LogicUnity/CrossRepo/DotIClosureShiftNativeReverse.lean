
import LogicUnity.CrossRepo.DotIClosureShiftNativeAnchored

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a t b c u v : Ω} {f : Ω→Ω} {xs : List Ω} {l : ℕ}

/-- Full native reverse transfer under *one-sided* preservation. The
lower Answer is not Suitable, so its genuine native Basic pulls back
directly at its own roof, including the extra pointer reflection.
At the main roof the entire negative completion induction is used. -/
theorem anchored_pull (s : IntervalShift a t b f)
    (P : LowerPositive f c) (L : ∀ v≤c, Local a v (f v))
    (A : Anchored a xs l) (len : xs.length≤2*l)
    (T : Fact (xs.map f++[f c]) l) :
    Fact (xs++[c]) l := by
  classical
  by_contra N
  have Bad := BadOne.complete N
  clear N
  induction Bad with
  | basic no =>
    exact no (A.basic_pull s P (L c le_rfl) len (fact_unfold (by simp) T).1)
  | @ask xs l u S R no ih =>
    have size : xs.length=2*l := by have := S.1;simp at this;omega
    have size' : (xs.map f).length=2*l := by simpa
    obtain ⟨w,ans,F⟩:=image_fact_steps s.strict T S R
    have Q := (answer_one_iff size').mp ans
    obtain ⟨z,hz,az⟩:=A.newRight
    have tw : t≤w := (s.first.symm.trans_le (s.strict.monotone az)).trans
      (Q.1 _ (List.mem_map_of_mem (List.mem_of_mem_drop hz))).le
    obtain ⟨v,rfl⟩: w∈Set.range f := (shift_range s).mpr (.inr tw)
    have vc : v<c := s.strict.lt_iff_lt.mp Q.2.1
    have q : Fact ((truncPair xs l u).map f++[f v]) (l+1) := by
      rw [←List.map_singleton,←List.map_append,←truncPair_append,extendPair_map]
      exact Q.2.2
    have qsize : (truncPair xs l u).length=2*l+1 := truncPair_len size
    have PB : LowerPositive f v := fun ys n low=>P ys n (fun _ j=>(low _ j).trans vc)
    have B := (A.trunc size R).basic_pull s PB (L v vc.le) (by omega)
      (fact_unfold (by simp) q).1
    have factLower : Fact (truncPair xs l u++[v]) (l+1) :=
      fact_of_basic (by simp) B (fun H=>by have := H.1; simp [qsize] at this;omega)
    have lo : ∀ z∈xs,z<v := fun z hz=>s.strict.lt_iff_lt.mp (Q.1 _ (List.mem_map_of_mem hz))
    have ans' : Answer (BelowR Fact c) (xs++[c]) l [u] [v] :=
      (answer_one_iff size).mpr ⟨lo,vc,by rw [truncPair_append];exact factLower⟩
    have F' : Fact ((extendPair xs l u v).map f++[f c]) (l+1) := by rw [extendPair_map]; exact F
    exact ih v ans' (A.next size S.2 R) (extendPair_len size).le F'

/-- A single native reach to the end of the shift supplies all the
local contractions; no independent family of certificates is needed. -/
theorem shift_local_of_reach (s : IntervalShift a t b f)
    (R : Reach a b) (v : Ω) : Local a v (f v) := by
  rcases lt_or_ge v a with va|av
  · rw [s.fixed _ (.inl va)]
    exact Local.of_le le_rfl
  rcases lt_or_ge v b with vb|bv
  · exact R.2.mono le_rfl av ((s.strict vb).trans_eq (s.fixed _ (.inr le_rfl))).le
  rw [s.fixed _ (.inr bv)]
  exact Local.of_le le_rfl

theorem anchored_pull_of_reach (s : IntervalShift a t b f)
    (R : Reach a b) (P : LowerPositive f c)
    (A : Anchored a xs l) (len : xs.length≤2*l)
    (T : Fact (xs.map f++[f c]) l) :
    Fact (xs++[c]) l :=
  anchored_pull s P (fun v _=>shift_local_of_reach s R v) A len T

/-- At a least defect, the straddling gain case cannot be explained
by an output hole if the interval has native reach to its end. -/
theorem anchored_gain_forces_nonreach (s : IntervalShift a t b f)
    (E : LowerExact f c) (A : Anchored a xs l) (len : xs.length≤2*l)
    (N : ¬Fact (xs++[c]) l) (T : Fact (xs.map f++[f c]) l) :
    ¬Reach a b := fun R=>N (anchored_pull_of_reach s R
      (fun ys n low=>(E ys n low).mp) A len T)

#print axioms anchored_pull
#print axioms shift_local_of_reach
#print axioms anchored_pull_of_reach
#print axioms anchored_gain_forces_nonreach
end LogicUnity.CrossRepo.DotIClosureShiftNative

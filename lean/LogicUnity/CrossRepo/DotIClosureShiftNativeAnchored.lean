
import LogicUnity.CrossRepo.DotIClosureShiftNativeLocal

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a t b c u v : Ω} {f : Ω→Ω} {xs : List Ω} {l : ℕ}

/-- All left targets are fixed, including the additional stride-three
reflection on the two right-side proper labels. The latter's target
is the first right pin, so is fixed by the same geometry. -/
theorem Anchored.basic_pull (s : IntervalShift a t b f)
    (P : LowerPositive f c) (L : Local a c (f c))
    (A : Anchored a xs l) (len : xs.length≤2*l)
    (B : Basic (BelowR Fact (f c)) (f c) (xs.map f++[f c]) l) :
    Basic (BelowR Fact c) c (xs++[c]) l := by
  have sh : ShapedFacts.Shape (xs++[c]) l := (shape_iff_map s.strict).mp (by simpa using B.1)
  have pw := (List.pairwise_append.mp sh.1).1
  have Z : ∀ z∈xs,z<c := fun z hz=>(List.pairwise_append.mp sh.1).2.2 _ hz _ (by simp)
  have R : Refl (BelowR Fact (f c)) (xs.map f) (f c) l := by
    simpa only [List.dropLast_concat] using B.2.1
  refine ⟨sh,?_,?_⟩
  · rw [List.dropLast_concat]
    exact refl_pull_local s P L Z (A.pin_lt len) A.param_lt R
  intro hl size
  have len' : xs.length=5 := by simp at size;omega
  have B' := B.2.2 hl (by simp [len'])
  have D : (xs++[c]).drop 3=xs.drop 3++[c] := by
    rw [List.drop_append_of_le_length (by omega)]
  have D' : (xs.map f++[f c]).drop 3=(xs.drop 3).map f++[f c] := by
    rw [←List.map_singleton,←List.map_append,←List.map_drop,D,List.map_append,List.map_singleton]
  rw [D,List.dropLast_concat]
  refine ⟨(shape_iff_map s.strict).mp (by simpa only [D',List.map_append,List.map_singleton] using B'.1),?_⟩
  have R' : Refl (BelowR Fact (f c)) ((xs.drop 3).map f) (f c) 1 := by
    simpa only [D',List.dropLast_concat] using B'.2
  obtain ⟨z,hz,za⟩:=A.oldRight
  rw [hl] at hz
  have pd : (xs.drop 3).Pairwise (· < ·) := pw.sublist (List.drop_sublist ..)
  have ld : (xs.drop 3).length=2 := by simp [len']
  apply refl_pull_local s P L (fun _ j=>Z _ (List.mem_of_mem_drop j)) _ _ R'
  · intro i x y X Y
    have ix : i<(xs.drop 3).length := (List.getElem?_eq_some_iff.mp X).choose
    have iy : i+1<(xs.drop 3).length := (List.getElem?_eq_some_iff.mp Y).choose
    have eq : (xs.drop 3)[i]'ix=x := (List.getElem?_eq_some_iff.mp X).choose_spec
    have iz : i=0 := by omega
    obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hz
    rw [←eq]
    exact (low_of_at pd hj (by omega) le_rfl).trans_lt za
  · intro y Y
    exact (Y _ hz).trans za

def truncPair (xs : List Ω) (l : ℕ) (u : Ω) :=
  (xs.take l++[u])++xs.drop l

theorem truncPair_append :
    extendPair xs l u v=truncPair xs l u++[v] := by
  simp [truncPair,extendPair,expand,List.append_assoc]

theorem truncPair_len (len : xs.length=2*l) :
    (truncPair xs l u).length=2*l+1 := by
  simp [truncPair,len];omega

theorem Anchored.trunc (A : Anchored a xs l) (len : xs.length=2*l)
    (R : ReqAt (xs++[c]) l [u]) :
    Anchored a (truncPair xs l u) (l+1) := by
  obtain ⟨r,hr,ra⟩:=A.oldRight
  have ru := (R.2.2 u (by simp)).2 r (by
    rw [List.drop_append_of_le_length (by omega)]
    exact List.mem_append_left _ hr)
  have L : (xs.take l++[u]).length=l+1 := by simp [len];omega
  have M : (truncPair xs l u).take (l+1)=xs.take l++[u] := by
    rw [truncPair,←L,List.take_left]
  have N : (truncPair xs l u).drop (l+1)=xs.drop l := by
    rw [truncPair,←L,List.drop_left]
  refine ⟨?_,?_,?_⟩
  · rw [M]
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact A.left _ h
    exact (List.mem_singleton.mp h).trans_lt (ru.trans ra)
  · rw [N]
    exact ⟨r,hr,ra⟩
  · rw [N]
    exact A.newRight

theorem Anchored.next (A : Anchored a xs l) (len : xs.length=2*l)
    (wide : 2≤l) (R : ReqAt (xs++[c]) l [u]) :
    Anchored a (extendPair xs l u v) (l+1) := by
  have S : StraddlesRight a xs l := ⟨len,wide,A.left,A.oldRight,A.newRight⟩
  have N := S.next (v:=v) R
  exact ⟨N.left,N.oldRight,N.newRight⟩

#print axioms Anchored.basic_pull
#print axioms Anchored.trunc
#print axioms Anchored.next
end LogicUnity.CrossRepo.DotIClosureShiftNative

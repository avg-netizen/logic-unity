import LogicUnity.CrossRepo.DotIClosurePositiveRepairTerminalTargets
import LogicUnity.CrossRepo.DotIClosurePositiveRepairCap

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {a b c d p q r z x y t u:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs Z:List Ω} {l n:ℕ}

/-- Least parameter whose positive stage reaches the specified
height D. The witness b makes the definition meaningful even
for D not the first signed stage. -/
noncomputable def parameterJump (b D:Ω) (w:D≤posNext b) :=
  wellFounded_lt.min {t:Ω | D≤posNext t} ⟨b,w⟩

theorem parameterJump_spec {D:Ω} (w:D≤posNext b) :
    D≤posNext (parameterJump b D w) ∧ parameterJump b D w≤b ∧
    ∀ t<parameterJump b D w,posNext t<D := by
  refine ⟨wellFounded_lt.min_mem {t:Ω | D≤posNext t} ⟨b,w⟩,
    wellFounded_lt.min_le (s:={t:Ω | D≤posNext t}) w,?_⟩
  intro t h
  exact lt_of_not_ge fun C=>h.not_ge (wellFounded_lt.min_le (s:={t:Ω | D≤posNext t}) C)

include reg in
/-- General fact with no completion: any stronger positive cover
protecting all actual pin targets immediately excludes a
cofinal gain. The special pointer target is protected too. -/
theorem nonsuitable_gain_targets (s:¬Suitable (xs++[q]) l)
    (T:Fact (xs++[q]) l) (lo:∀ z∈xs,z<d) (dq:d≤q)
    (A:TargetsBelow a xs l) (pointer:l=3→xs.length=5→TargetsBelow a (xs.drop 3) 1)
    (small:(Set.Iio a).Countable)
    (loss:∀ t<d,∃ y,t<y∧y<d∧¬Fact (xs++[y]) l) :
    d≤posNext a := by
  classical
  by_contra! aD
  let G:=insert (posNext a) xs.toFinset
  have ne:G.Nonempty:=Finset.insert_nonempty _ _
  have gd:G.max' ne<d:=(Finset.mem_insert.mp (G.max'_mem ne)).elim
    (fun E=>E.symm ▸ aD) (fun J=>lo _ (List.mem_toFinset.mp J))
  obtain ⟨y,gy,yd,N⟩:=loss _ gd
  have ly:∀ z∈xs,z<y:=fun z hz=>(G.le_max' _ (by simp [G,hz])).trans_lt gy
  have ay:posNext a≤y:=(G.le_max' _ (by simp [G])).trans gy.le
  have ns:¬Suitable (xs++[y]) l:=by simpa [Suitable] using s
  exact N (fact_of_basic (by simp) (basic_lower_targets
    (fact_unfold (by simp) T).1 A pointer
    (posCovers_mono_right ay (posNext_spec reg small).2.1) (yd.le.trans dq) ly) ns)

/-- For a suitable row, protecting its LEFT block protects
all main reflection targets. -/
theorem targets_from_left (size:xs.length=2*l) (pos:0<l)
    (left:∀ z∈xs.take l,z<a) : TargetsBelow a xs l := by
  have take0:0<(xs.take l).length:=by simp [size];omega
  have in0:xs[0]'(by omega)∈xs.take l:=by
    have H:=List.getElem_mem (l:=xs.take l) (n:=0) take0
    simpa only [List.getElem_take] using H
  refine ⟨⟨_,List.mem_of_mem_take in0,left _ in0⟩,?_⟩
  intro i x y X Y
  rw [List.getElem?_eq_some_iff] at X Y
  obtain ⟨hx,rfl⟩:=X
  obtain ⟨hy,rfl⟩:=Y
  have iL:i<l:=by omega
  have it:i<(xs.take l).length:=by simp [size];omega
  apply left
  have H:=List.getElem_mem (l:=xs.take l) (n:=i) it
  simpa only [List.getElem_take] using H

/-- All genuine singleton paths preserve suitability and the
first right pivot. This holds even if the negative certificate
selects its critical request differently at each roof. -/
theorem live_path_pivot {B:Ω} {u v:RowState Ω}
    (P:Relation.ReflTransGen (LiveEdge p B q) u v)
    (S:Suitable (u.1++[q]) u.2) (K:u.1[u.2]?=some a) :
    Suitable (v.1++[q]) v.2∧v.1[v.2]?=some a := by
  induction P with
  | refl=>exact ⟨S,K⟩
  | @tail v w P E ih=>
    obtain ⟨x,y,s,R,A,eq⟩:=E.1
    have size:v.1.length=2*v.2:=by simpa using s.1
    have len':(extendPair v.1 v.2 x y).length=2*(v.2+1):=by
      have H:=extendPair_len (a:=x) (b:=y) size
      omega
    rw [eq]
    exact ⟨⟨by simp [len'],by have := s.2;omega⟩,
      extendPair_first_right size (by have := s.2;omega) ih.2⟩

include reg in
/-- Strong native threshold escape. At arbitrarily late failed
terminal roofs, a SOURCE-TRUE actual completion path must
have a Basic-failing row whose LEFT BLOCK contains an entry
at least t, for ANY earlier parameter t with positive stage
strictly below D. This identifies escape in the request
coordinates, not just in proof height or the number of tests. -/
theorem cofinal_gain_left_escape (N:¬PosCoreI p)
    (BD:reachBound reg p<d) (dq:d≤q) (hd:xs.head?=some p)
    (s:Suitable (xs++[q]) l) (T:Fact (xs++[q]) l) (pivot:xs[l]?=some a)
    (small:(Set.Iio t).Countable) (tD:posNext t<d)
    (uD:u<d)
    (loss:∀ t<d,∃ y,t<y∧y<d∧¬Fact (xs++[y]) l) :
    ∃ (y:Ω) (e:RowState Ω),u<y∧y<d∧
      Relation.ReflTransGen (LiveEdge p (reachBound reg p) q) (xs,l) e∧
      BoundedRow p (reachBound reg p) e.1 e.2∧
      Suitable (e.1++[q]) e.2∧e.1[e.2]?=some a∧
      Fact (e.1++[q]) e.2∧¬Basic (BelowR Fact y) y (e.1++[y]) e.2∧
      ∃ x∈e.1.take e.2,t≤x := by
  classical
  obtain ⟨y,ty,yd,L⟩:=loss _ (max_lt uD (max_lt BD tD))
  have By:reachBound reg p≤y:=(le_max_left _ _).trans
    ((le_max_right _ _).trans ty.le)
  have ty':posNext t≤y:=(le_max_right _ _).trans ((le_max_right _ _).trans ty.le)
  have len:l+1≤xs.length:=by have := s.1;have := s.2;simp at *;omega
  obtain ⟨e,path,H,Q,J⟩:=terminal_basic_path reg N (BD.le.trans dq) By
    (true_bounded reg N hd len T) T L
  obtain ⟨s',a'⟩:=live_path_pivot path s pivot
  refine ⟨y,e,(le_max_left _ _).trans_lt ty,yd,path,H,s',a',Q,J,?_⟩
  by_contra! K
  have size:e.1.length=2*e.2:=by simpa using s'.1
  have tar:=targets_from_left size (by have := s'.2;omega) K
  have low:∀ z∈e.1,z<y:=fun z hz=>(H.2.2 z hz).trans_le By
  apply J
  refine basic_lower_targets (fact_unfold (by simp) Q).1 tar ?_
    (posCovers_mono_right ty' (posNext_spec reg small).2.1) (yd.le.trans dq) low
  intro e' len'
  omega

#print axioms parameterJump_spec
#print axioms nonsuitable_gain_targets
#print axioms targets_from_left
#print axioms live_path_pivot
#print axioms cofinal_gain_left_escape
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

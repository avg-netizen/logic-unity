import LogicUnity.CrossRepo.DotIClosurePositiveRepairStageRoots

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
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs Z:List Ω} {l n:ℕ}

/-- Only the actual LEFT targets and the fixed prefix of the
reflecting maps need protection. Right pins and arbitrary
test inputs need not be fixed by the second positive copy. -/
def TargetsBelow (a:Ω) (W:List Ω) (l:ℕ) : Prop :=
    (∃ z∈W,z<a) ∧
    ∀ i x y,W[i]?=some x→W[i+l]?=some y→x<a

/-- Strong one-sided lowering of the native reflection clause:
a positive parameter cover at the target bound suffices,
even if that parameter is strictly below the reach boundary
and all right pins. -/
theorem refl_lower_targets (T:Refl (BelowR Fact q) xs q l)
    (A:TargetsBelow a xs l) (C:PosCovers a r) (rq:r≤q) :
    Refl (BelowR Fact r) xs r l := by
  classical
  intro F FL
  obtain ⟨f,M,fix,pin,RF⟩:=T F (fun z hz=>(FL _ hz).trans_le rq)
  obtain ⟨g,P,L⟩:=C (F.image f)
  have sub (z) (hz:z∈F):f z∈F.image f:=Finset.mem_image_of_mem _ hz
  refine ⟨g∘f,fun x hx y hy xy=>P.1 _ (sub _ hx) _ (sub _ hy) (M _ hx _ hy xy),?_,?_,?_⟩
  · intro z hz low
    obtain ⟨w,hw,wa⟩:=A.1
    have zA:z<a:=(low _ hw).trans wa
    have e:f z=z:=fix _ hz low
    change g (f z)=z
    rw [e]
    exact P.2.1 _ (e ▸ sub _ hz) zA
  · intro i x y X Y hy
    have eq:f y=x:=pin _ _ _ X Y hy
    change g (f y)=x
    rw [eq]
    exact P.2.1 _ (eq ▸ sub _ hy) (A.2 _ _ _ X Y)
  · intro zs k T onF
    have V:BelowR Fact q zs k:=⟨T.1,fun _ hz=>(T.2 _ hz).trans_le rq⟩
    have FF:=RF _ _ V onF
    have K:=P.2.2 _ _ (by
      intro z hz;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz;exact sub _ (onF _ hw)) FF.1
    refine ⟨?_,?_⟩
    · simpa only [List.map_map] using K
    · intro z hz
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
      exact L _ (sub _ (onF _ hw))

/-- Includes the special pointer reflection; that extra target
is protected explicitly, not silently omitted. -/
theorem basic_lower_targets (T:Basic (BelowR Fact q) q (xs++[q]) l)
    (A:TargetsBelow a xs l)
    (pointer:l=3→xs.length=5→TargetsBelow a (xs.drop 3) 1)
    (C:PosCovers a r) (rq:r≤q) (lo:∀ z∈xs,z<r) :
    Basic (BelowR Fact r) r (xs++[r]) l := by
  refine ⟨shape_smaller T.1 lo,?_,?_⟩
  · rw [List.dropLast_concat]
    apply refl_lower_targets (q:=q) _ A C rq
    simpa using T.2.1
  intro e L
  have len:xs.length=5:=by simp at L;omega
  have Q:=T.2.2 e (by simp [len])
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at Q
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat]
  exact ⟨shape_smaller Q.1 (fun z hz=>lo _ (List.mem_of_mem_drop hz)),
    refl_lower_targets Q.2 (pointer e len) C rq⟩

/-- Every left target of a suitable row is strictly below its
FIRST right coordinate. This remains true at every width. -/
theorem suitable_targets (T:Fact (xs++[q]) l) (s:Suitable (xs++[q]) l)
    (pivot:xs[l]?=some a) : TargetsBelow a xs l := by
  have size:xs.length=2*l:=by simpa using s.1
  have lpos:=s.2
  have pw:xs.Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape T).1).1
  rw [List.getElem?_eq_some_iff] at pivot
  obtain ⟨i,eq⟩:=pivot
  refine ⟨⟨xs[0]'(by omega),List.getElem_mem _,?_⟩,?_⟩
  · rw [←eq]
    exact List.pairwise_iff_getElem.mp pw 0 l _ _ (by omega)
  intro j x y X Y
  rw [List.getElem?_eq_some_iff] at X Y
  obtain ⟨jx,rfl⟩:=X
  obtain ⟨jy,rfl⟩:=Y
  rw [←eq]
  exact List.pairwise_iff_getElem.mp pw j l _ _ (by omega)

theorem extendPair_first_right (size:xs.length=2*l) (pos:0<l) {a x y:Ω}
    (P:xs[l]?=some a) : (extendPair xs l x y)[l+1]?=some a := by
  unfold extendPair expand
  rw [List.getElem?_append_left (by simp [size] <;> omega)]
  rw [List.getElem?_append_right (by simp [size] <;> omega)]
  simp only [List.length_append,List.length_take,List.length_singleton,Nat.min_eq_left (by omega : l≤xs.length)]
  have eq:l+1-(l+1)=0:=by omega
  rw [eq,List.getElem?_drop,Nat.add_zero]
  exact P

include reg in
/-- NEW uniform terminal lowering at the first right pivot.
Every continuation keeps that pivot, so its positive parameter
cover serves the entire completion game simultaneously. The
only remaining roof bound is that all live proper labels are
below the new roof, guaranteed by the exact noncore reach
boundary. No finite-depth truncation or choice of a single
reply at the new roof is assumed. -/
theorem terminal_lower_first_pivot (N:¬PosCoreI p)
    (Bq:reachBound reg p≤q) (Br:reachBound reg p≤r) (rq:r≤q)
    (hd:xs.head?=some p) (s:Suitable (xs++[q]) l)
    (T:Fact (xs++[q]) l) (pivot:xs[l]?=some a)
    (C:PosCovers a r) : Fact (xs++[r]) l := by
  let B:=reachBound reg p
  let P : List Ω→ℕ→Prop:=fun V n=>BoundedRow p B V n∧Suitable (V++[q]) n∧
    V[n]?=some a∧Fact (V++[q]) n
  have len:l+1≤xs.length:=by have := s.1;have := s.2;simp at *;omega
  apply (terminal_game_iff reg N Br hd len).mpr
  refine ⟨P,⟨true_bounded reg N hd len T,s,pivot,T⟩,fun V n J=>J.1,?_,?_⟩
  · intro V n J
    have basic:Basic (BelowR Fact q) q (V++[q]) n:=(fact_unfold (by simp) J.2.2.2).1
    refine basic_lower_targets basic (suitable_targets J.2.2.2 J.2.1 J.2.2.1) ?_ C rq
      (fun z hz=>(J.1.2.2 z hz).trans_le Br)
    intro e size
    have h:=J.2.1.1
    simp at h
    omega
  · intro V n J sB x R
    have size:V.length=2*n:=by simpa using sB.1
    have Rq:=req_change size (by have := sB.2;omega)
      (fun z hz=>(J.1.2.2 z hz).trans_le Bq) R
    obtain ⟨y,A,Q⟩:=fact_steps q V n J.2.2.2 J.2.1 x Rq
    have K:BoundedRow p B (extendPair V n x y) (n+1):=
      true_bounded reg N (extended_head J.1 J.2.1) (child_nontrivial (x:=x) (y:=y) J.2.1) Q
    have yB:y<B:=K.2.2 y (by simp [extendPair,expand])
    have AB:Answer (BelowR Fact B) (V++[B]) n [x] [y]:=
      (answer_one_iff size).mpr ⟨((answer_one_iff size).mp A).1,yB,
        ((answer_one_iff size).mp A).2.2⟩
    have size':(extendPair V n x y).length=2*(n+1):=by
      have H:=extendPair_len (a:=x) (b:=y) size
      omega
    have s':Suitable (extendPair V n x y++[q]) (n+1):=⟨by simp [size'] <;> omega,by have := sB.2;omega⟩
    exact ⟨y,AB,K,s',extendPair_first_right size (by have := sB.2;omega) J.2.2.1,Q⟩

/-- Consequently a cofinal terminal gain at D for a suitable
bounded row requires its FIRST right pivot's positive stage
to reach D. The much coarser earlier bound used the entire
component end. -/
theorem cofinal_gain_first_pivot (N:¬PosCoreI p)
    (BD:reachBound reg p<d) (dq:d≤q) (hd:xs.head?=some p)
    (s:Suitable (xs++[q]) l) (T:Fact (xs++[q]) l)
    (pivot:xs[l]?=some a) (small:(Set.Iio a).Countable)
    (loss:∀ t<d,∃ y,t<y∧y<d∧¬Fact (xs++[y]) l) : d≤posNext a := by
  by_contra! lt
  obtain ⟨y,ty,yd,L⟩:=loss _ (max_lt BD lt)
  exact L (terminal_lower_first_pivot reg N (BD.le.trans dq)
    ((le_max_left _ _).trans ty.le) (yd.le.trans dq) hd s T pivot
    (posCovers_mono_right ((le_max_right _ _).trans ty.le) (posNext_spec reg small).2.1))

#print axioms refl_lower_targets
#print axioms basic_lower_targets
#print axioms suitable_targets
#print axioms extendPair_first_right
#print axioms terminal_lower_first_pivot
#print axioms cofinal_gain_first_pivot
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

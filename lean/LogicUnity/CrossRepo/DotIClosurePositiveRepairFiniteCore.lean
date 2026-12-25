import LogicUnity.CrossRepo.DotIClosurePositiveRepairUnpaired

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
variable {p q r a b x y z d c:Ω}
variable {l n k j:ℕ} {W V:List Ω} {F:Finset Ω} {f g:Ω→Ω}

theorem run_run_local (x:Ω) (m n:ℕ):
    run reg (run reg x m) n=run reg x (m+n) := by
  unfold run
  rw [Nat.add_comm,Function.iterate_add_apply]

/-- Finite global native width bounds every actual row's
roof by a finite successor of its first pivot. If a proper
point crosses a base beyond the head's first crest, the
pivot itself is beyond that crest. Every paired left point
is then already fixed below the base. -/
theorem finite_core_crossing_data (T:Fact (W++[q]) l)
    (len:l+1≤W.length) (hd:W.head?=some p)
    (cap:Cap reg n p) (cb:crest reg p≤b)
    (Z:z∈W) (bz:b≤z) :
    ∃ k≤n,let y:=W[l]'(by omega)
      q=run reg y (k+1)∧crest reg p≤y∧
      ¬Suitable (W++[q]) l∧
      (∀ i (hi:i+l<W.length),W[i]'(by omega)<b)∧
      (∀ i (hi:i+l<W.length),∃ j≤k,W[i+l]'hi=run reg y j) := by
  let y:=W[l]'(by omega)
  have hp:(W++[q])[0]'(by simp <;> omega)=p:=by
    have h:(W++[q]).head?=some p:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
      rw [e];simp
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at h
    exact h
  have hy:(W++[q])[l]'(by simp <;> omega)=y:=by
    apply List.getElem_append_left
  have Tr:Fact [p,y,q] 1:=by
    have K:=pivot_triple (c:=q) T (by simp <;> omega) (by simp)
    rw [hp,hy] at K
    exact K
  have Y:=triple_shape Tr
  obtain ⟨k,kn,eq⟩:=run_index Y.2 (cap.bound Tr)
  have cy:crest reg p≤y:=le_of_not_gt fun L=>by
    obtain ⟨m,M⟩:=before_crest L
    obtain ⟨i,_,e⟩:=run_index Y.1 M
    have qc:q<crest reg p:=by
      rw [←eq,←e,run_run_local]
      exact run_lt_crest reg _ _
    exact (bz.trans_lt ((before_last T _ Z).trans qc)).not_ge cb
  have L:(W++[q]).getLast?=some (run reg y (k+1)):=by simp [eq]
  have last:(W++[q]).getLast?=some (run reg ((W++[q])[l]'(by simp <;> omega)) (k+1)):=by
    rw [hy];exact L
  have ns:¬Suitable (W++[q]) l:=by
    intro H
    have E:=finite_completion_adjacent (reg:=reg) T H last
    rw [hp,hy] at E
    exact (run_lt_crest reg p (k+1)).not_ge (E.symm ▸ cy)
  have al:=aligned (reg:=reg) T (show (W++[q]).getLast?=some q by simp) (by simp <;> omega) (by rw [hy,←eq])
  rw [hp,hy] at al
  refine ⟨k,by omega,eq.symm,cy,ns,?_,?_⟩
  · intro i hi
    have X:(W++[q]).dropLast[i]?=some W[i]:=by
      rw [List.dropLast_concat,List.getElem?_eq_getElem (by omega)]
    have Y:(W++[q]).dropLast[i+l]?=some W[i+l]:=by
      rw [List.dropLast_concat,List.getElem?_eq_getElem hi]
    obtain ⟨j,jk,E,_⟩:=al _ _ _ X Y
    exact (E ▸ run_lt_crest reg p j).trans_le cb
  · intro i hi
    have X:(W++[q]).dropLast[i]?=some W[i]:=by
      rw [List.dropLast_concat,List.getElem?_eq_getElem (by omega)]
    have Y:(W++[q]).dropLast[i+l]?=some W[i+l]:=by
      rw [List.dropLast_concat,List.getElem?_eq_getElem hi]
    obtain ⟨j,jk,_,E⟩:=al _ _ _ X Y
    exact ⟨j,jk,E⟩

/-- Make an actual auxiliary nonsuitable stride-four row
with two aligned pins and two unused left labels. The
first-crest gap leaves room for both extras, avoiding
the exceptional stride-three pointer. -/
theorem finite_offset_guard (w:Width reg k p y) (cy:crest reg p≤y)
    (jp:0<j) (jk:j≤k) :
    Fact [p,run reg p j,run reg p (j+1),run reg p (j+2),y,run reg y j,run reg y (k+1)] 4 := by
  let V:List Ω:=[p,run reg p j,run reg p (j+1),run reg p (j+2),y,run reg y j,run reg y (k+1)]
  have h1:p<run reg p j:=by simpa [run] using run_strict reg p jp
  have h2:run reg p j<run reg p (j+1):=run_strict reg p (by omega)
  have h3:run reg p (j+1)<run reg p (j+2):=run_strict reg p (by omega)
  have h4:run reg p (j+2)<y:=(run_lt_crest reg p _).trans_le cy
  have h5:y<run reg y j:=by simpa [run] using run_strict reg y jp
  have h6:run reg y j<run reg y (k+1):=run_strict reg y (by omega)
  have pw:V.Pairwise (·<·):=by
    simp [V,List.pairwise_cons,h1,h2,h3,h4,h5,h6,
      h1.trans h2,h1.trans (h2.trans h3),h1.trans (h2.trans (h3.trans h4)),
      h1.trans (h2.trans (h3.trans (h4.trans h5))),h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))),
      h2.trans h3,h2.trans (h3.trans h4),h2.trans (h3.trans (h4.trans h5)),h2.trans (h3.trans (h4.trans (h5.trans h6))),
      h3.trans h4,h3.trans (h4.trans h5),h3.trans (h4.trans (h5.trans h6)),
      h4.trans h5,h4.trans (h5.trans h6),h5.trans h6]
  have shape:ShapedFacts.Shape V 4:=⟨pw,by decide,by simp [V]⟩
  have last:V.getLast?=some (run reg (V[4]'(by simp [V])) (k+1)):=by simp [V]
  refine (finite_row_iff (reg:=reg) shape (by simp [V]) last (by simp [Suitable,V])).mpr ⟨w,?_,by simp [V]⟩
  intro i u v U Y
  have hi:i+4<(V.dropLast).length:=(List.getElem?_eq_some_iff.mp Y).1
  simp [V] at hi
  have eq:i=0∨i=1:=by omega
  rcases eq with rfl|rfl
  · simp [V] at U Y
    exact ⟨0,by omega,by simpa [run,V] using U.symm,by simpa [run,V] using Y.symm⟩
  · simp [V] at U Y
    exact ⟨j,jk,U.symm,Y.symm⟩

/-- The guard forces EXACT translation of any finite right
offset under a positive copy fixing below b, provided the
head has finite global cap and its crest is below b. -/
theorem finite_offset_guard_forces (cap:Cap reg n p) (cb:crest reg p≤b)
    (w:Width reg k p y) (cy:crest reg p≤y) (jp:0<j) (jk:j≤k)
    (Q:PosCopy b F f)
    (sub:∀ t∈[p,run reg p j,run reg p (j+1),run reg p (j+2),y,run reg y j,run reg y (k+1)],t∈F) :
    f (run reg y j)=run reg (f y) j := by
  let V:List Ω:=[p,run reg p j,run reg p (j+1),run reg p (j+2),y,run reg y j,run reg y (k+1)]
  have T:Fact V 4:=finite_offset_guard reg w cy jp jk
  have M:Fact (V.map f) 4:=Q.2.2 _ _ sub T
  have fp:f p=p:=Q.2.1 _ (sub _ (by simp)) ((lt_crest reg _).trans_le cb)
  have fq:f (run reg p j)=run reg p j:=Q.2.1 _ (sub _ (by simp)) ((run_lt_crest reg _ _).trans_le cb)
  have tr:Fact [p,f y,f (run reg y (k+1))] 1:=by
    have K:=pivot_triple (c:=f (run reg y (k+1))) M (by simp [V]) (by simp [V])
    simpa [V,fp] using K
  have bound:=cap.bound tr
  have L:(V.map f).getLast?=some (f (run reg y (k+1))):=by simp [V]
  have low:∀ t∈(V.map f).dropLast,t≤run reg ((V.map f)[4]'(by simp [V])) n:=by
    intro t ht
    have tlt:=before_last (xs:=(V.map f).dropLast) (l:=4) (by
      rw [List.dropLast_append_getLast (by simp [V])]
      exact M) _ ht
    have H:t<f (run reg y (k+1)):=by simpa [V] using tlt
    have K:t<run reg (f y) (n+1):=H.trans_le bound
    have E:t≤run reg (f y) n:=le_of_not_gt ((run_cov reg _ _).2 · K)
    simpa [V] using E
  have A:=bounded_aligned (reg:=reg) M L (by simp [V]) low
  have X:(V.map f).dropLast[1]?=some (run reg p j):=by simp [V,fq]
  have Y:(V.map f).dropLast[1+4]?=some (f (run reg y j)):=by simp [V]
  obtain ⟨i,_,E,J⟩:=A 1 _ _ X Y
  simp [V,fp] at E J
  have e:j=i:=(run_strict reg p).injective E
  exact e.symm ▸ J

#print axioms finite_core_crossing_data
#print axioms finite_offset_guard
#print axioms finite_offset_guard_forces
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
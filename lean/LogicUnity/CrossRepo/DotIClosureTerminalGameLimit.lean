import LogicUnity.CrossRepo.DotIClosureTerminalGameBase

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q B : Ω} {W : List Ω} {l : ℕ}

/-- The native reflection clause is closed under a cofinal limit
of roofs, with the proper list fixed. No closure of the completion
operator is used here. -/
theorem refl_cofinal (Bq:B<q)
    (C:∀ t<q,∃ y,t<y ∧ y<q ∧ Refl (BelowR Fact y) W y l) :
    Refl (BelowR Fact q) W q l := by
  classical
  intro F small
  let G:=insert B F
  have ne:G.Nonempty:=Finset.insert_nonempty _ _
  have Gq:G.max' ne<q:=
    (Finset.mem_insert.mp (G.max'_mem ne)).elim (fun e=>e.symm ▸ Bq) (small _)
  obtain ⟨y,hy,yq,R⟩:=C _ Gq
  have Fy (z) (hz:z∈F):z<y:=(Finset.le_max' G z (Finset.mem_insert_of_mem hz)).trans_lt hy
  obtain ⟨f,M,fix,pin,RF⟩:=R F Fy
  refine ⟨f,M,fix,pin,?_⟩
  intro zs k V incl
  have V':BelowR Fact y zs k:=
    ⟨V.1,fun z hz=>Fy _ (incl _ (List.mem_of_getLast? hz))⟩
  have T:=RF zs k V' incl
  exact ⟨T.1,fun z hz=>(T.2 _ hz).trans yq⟩

/-- Basic truth at cofinally many smaller roofs implies Basic
truth at their supremum. This also includes the native pointer
clause, not just the ordinary reflection test. -/
theorem basic_cofinal (Bq:B<q) (lo:∀ z∈W,z<B)
    (C:∀ t<q,∃ y,t<y ∧ y<q ∧ Basic (BelowR Fact y) y (W++[y]) l) :
    Basic (BelowR Fact q) q (W++[q]) l := by
  obtain ⟨y,By,yq,J⟩:=C _ Bq
  refine ⟨shape_smaller J.1 (fun z hz=>(lo _ hz).trans Bq),?_,?_⟩
  · rw [List.dropLast_concat]
    apply refl_cofinal Bq
    intro t tq
    obtain ⟨z,tz,zq,K⟩:=C _ tq
    exact ⟨z,tz,zq,by simpa using K.2.1⟩
  intro eql len
  have wl:W.length=5:=by simp at len;omega
  have Q:(W++[y]).drop 3=W.drop 3++[y]:=by
    rw [List.drop_append_of_le_length (by omega)]
  have source:=J.2.2 eql (by simp [wl])
  rw [Q] at source
  rw [List.drop_append_of_le_length (by omega)]
  refine ⟨shape_smaller source.1 (fun z hz=>(lo _ (List.mem_of_mem_drop hz)).trans Bq),?_⟩
  rw [List.dropLast_concat]
  apply refl_cofinal Bq
  intro t tq
  obtain ⟨z,tz,zq,K⟩:=C _ tq
  have T:=K.2.2 eql (by simp [wl])
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at T
  exact ⟨z,tz,zq,T.2⟩

/-- Equivalently every failed Basic clause at q has a whole final
interval below q of failed Basic clauses. The threshold may
depend on the full fixed row. -/
theorem basic_false_tail (Bq:B<q) (lo:∀ z∈W,z<B)
    (N:¬Basic (BelowR Fact q) q (W++[q]) l) :
    ∃ t<q,∀ y,t<y→y<q→¬Basic (BelowR Fact y) y (W++[y]) l := by
  classical
  by_contra! H
  exact N (basic_cofinal Bq lo H)

#print axioms refl_cofinal
#print axioms basic_cofinal
#print axioms basic_false_tail
end LogicUnity.CrossRepo.DotIClosureTerminalGame

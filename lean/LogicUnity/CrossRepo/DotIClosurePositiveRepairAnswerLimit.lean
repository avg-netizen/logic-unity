import LogicUnity.CrossRepo.DotIClosurePositiveRepairEscapeLimit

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
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

/-- Changing the UNPAIRED request in an intermediate even row
does not change the prescribed pin pairs. This is exact for
all widths >=2, including the pointer clause at stride three:
its right triple is unchanged. -/
theorem even_request_independent (wide:2≤P.length)
    (T:Fact (pairedProper P [a]++[y]) (P.length+1))
    (L:∀ v∈P,v.1<x) (R:∀ v∈P,x<v.2) :
    Fact (pairedProper P [x]++[y]) (P.length+1) := by
  have ne:P≠[]:=by intro e;simp [e] at wide
  let h:=P.head ne
  have hp:P.head?=some h:=List.head?_eq_some_head ne
  have Ha:=paired_head (M:=[a]) hp
  have Hx:=paired_head (M:=[x]) hp
  have pw:(pairedProper P [a]++[y]).Pairwise (·<·):=(fact_shape T).1
  have left:(P.map Prod.fst).Pairwise (·<·):=by
    exact (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp pw).1).1).1
  have right:(P.map Prod.snd++[y]).Pairwise (·<·):=by
    have K: (P.map Prod.fst++[a]++(P.map Prod.snd++[y])).Pairwise (·<·):=by
      simpa only [pairedProper,List.append_assoc] using pw
    exact (List.pairwise_append.mp K).2.1
  have yw:∀ v∈P,v.2<y:=fun v hv=>before_last T _ (by simp [pairedProper,List.mem_map_of_mem hv])
  have hy:h∈P:=List.head_mem ne
  have xy:x<y:=(R _ hy).trans (yw _ hy)
  have pwX:(pairedProper P [x]++[y]).Pairwise (·<·):=by
    have X:(P.map Prod.fst++[x]).Pairwise (·<·):=
      List.pairwise_append.mpr ⟨left,by simp,by
        intro z hz w hw
        obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
        exact (List.mem_singleton.mp hw).symm ▸ L _ hv⟩
    have Y:(P.map Prod.fst++[x]++(P.map Prod.snd++[y])).Pairwise (·<·):=
      List.pairwise_append.mpr ⟨X,right,by
        intro z hz w hw
        rcases List.mem_append.mp hz with J|J
        · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp J
          rcases List.mem_append.mp hw with K|K
          · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp K
            exact (L _ hv).trans (R _ hu)
          exact (List.mem_singleton.mp K).symm ▸ (L _ hv).trans xy
        · obtain rfl:=List.mem_singleton.mp J
          rcases List.mem_append.mp hw with K|K
          · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp K
            exact R _ hv
          exact (List.mem_singleton.mp K).symm ▸ xy⟩
    simpa only [pairedProper,List.append_assoc] using Y
  have B:=(fact_unfold (c:=y) (by simp) T).1
  have PR:PRefl h.1 y P:=(prefl_iff Ha (List.pairwise_append.mp pw).1).mpr
    (by simpa using B.2.1)
  have F:Refl (BelowR Fact y) (pairedProper P [x]) y (P.length+1):=
    (prefl_iff Hx (List.pairwise_append.mp pwX).1).mp PR
  apply fact_of_basic (c:=y) (by simp)
  · refine ⟨⟨pwX,by omega,by simp [paired_length];omega⟩,by simpa using F,?_⟩
    intro e len
    have e':P.length=2:=by omega
    have len':(pairedProper P [a]++[y]).length=6:=by simp [paired_length,e']
    have E: (pairedProper P [x]++[y]).drop 3=(pairedProper P [a]++[y]).drop 3:=by
      have Lx:(P.map Prod.fst++[x]).length=3:=by simp [e']
      have La:(P.map Prod.fst++[a]).length=3:=by simp [e']
      change ((P.map Prod.fst++[x])++P.map Prod.snd++[y]).drop 3=
        ((P.map Prod.fst++[a])++P.map Prod.snd++[y]).drop 3
      rw [List.append_assoc (P.map Prod.fst++[x]),List.append_assoc (P.map Prod.fst++[a])]
      have X:(List.map Prod.fst P++[x]++(List.map Prod.snd P++[y])).drop 3=List.map Prod.snd P++[y]:=by
        rw [←Lx,List.drop_left]
      have Y:(List.map Prod.fst P++[a]++(List.map Prod.snd P++[y])).drop 3=List.map Prod.snd P++[y]:=by
        rw [←La,List.drop_left]
      exact X.trans Y.symm
    rw [E]
    exact B.2.2 e len'
  intro S
  have L:=S.1
  simp [paired_length] at L
  omega

theorem answer_request_independent (wide:2≤P.length)
    (A:Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [a] [y])
    (R:ReqAt (pairedProper P []++[d]) P.length [x]) :
    Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [x] [y] := by
  have H:=(answer_one_iff (paired_empty_length (P:=P))).mp A
  obtain ⟨L,R,D⟩:=paired_req_iff.mp R
  have T:Fact (pairedProper P [a]++[y]) (P.length+1):=by
    rw [←paired_intermediate]
    exact H.2.2
  refine (answer_one_iff (paired_empty_length (P:=P))).mpr
    ⟨H.1,H.2.1,?_⟩
  rw [paired_intermediate]
  exact even_request_independent wide T L R

/-- A cofinal increasing ladder of genuine singleton answers,
with their request labels varying in the same gap, has an
actual LOWER answer at the limit reply. The last added left
request is unpaired in the even intermediate row; that is
why simultaneous variation of the requests costs nothing
at this lower stage. The completed odd row is NOT asserted. -/
theorem limit_reply_from_cofinal_answers (wide:2≤P.length)
    (X:ReqAt (pairedProper P []++[d]) P.length [x]) (yd:y<d)
    {A B:ℕ→Ω} (below:∀ n,B n<y) (cof:∀ z<y,∃ n,z<B n)
    (R:∀ n,Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [A n] [B n]) :
    Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [x] [y] := by
  classical
  have facts:∀ n,Fact (pairedProper P [x]++[B n]) (P.length+1):=by
    intro n
    have E:=(answer_one_iff (paired_empty_length (P:=P))).mp
      (answer_request_independent wide (R n) X)
    rw [paired_intermediate] at E
    exact E.2.2
  have Rec:Recurs y (pairedProper P [x]) (P.length+1):=by
    intro F low
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨B 0,below 0,by simp,facts 0⟩
    obtain ⟨n,H⟩:=cof _ (low _ (F.max'_mem ne))
    exact ⟨B n,below n,fun z hz=>(F.le_max' _ hz).trans_lt H,facts n⟩
  have ns:¬Suitable (pairedProper P [x]++[y]) (P.length+1):=by
    intro J
    have E:=J.1
    simp [paired_length] at E
    omega
  have T:Fact (pairedProper P [x]++[y]) (P.length+1):=Rec.nonsuitable ns
  have lo:∀ z∈pairedProper P [],z<y:=fun z hz=>
    (((answer_one_iff (paired_empty_length (P:=P))).mp (R 0)).1 z hz).trans (below 0)
  exact (answer_one_iff (paired_empty_length (P:=P))).mpr
    ⟨lo,yd,by rwa [paired_intermediate]⟩

#print axioms even_request_independent
#print axioms answer_request_independent
#print axioms limit_reply_from_cofinal_answers
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

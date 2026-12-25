import LogicUnity.CrossRepo.DotIClosurePositiveRepairTargetEscape

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p q r a b x y:Ω} {P Q:List (Ω×Ω)} {M:List Ω}
variable {l n:ℕ} {W:List Ω}

def pairedProper (P:List (Ω×Ω)) (M:List Ω) : List Ω :=
  P.map Prod.fst++M++P.map Prod.snd

/-- All genuinely prescribed pin pairs, with fixed prefix p.
The unpaired middle labels impose no additional reflection. -/
def PRefl (p q:Ω) (P:List (Ω×Ω)) : Prop :=
  ∀ F:Finset Ω,(∀ z∈F,z<q)→∃ f:Ω→Ω,
    (∀ x∈F,∀ y∈F,x<y→f x<f y)∧
    (∀ z∈F,z<p→f z=z)∧
    (∀ v∈P,v.2∈F→f v.2=v.1)∧
    (∀ zs l,BelowR Fact q zs l→(∀ z∈zs,z∈F)→BelowR Fact q (zs.map f) l)

theorem paired_length : (pairedProper P M).length=2*P.length+M.length := by
  simp [pairedProper]
  omega

theorem paired_left_at {i:ℕ} (H:i<P.length) :
    (pairedProper P M)[i]?=some (P[i].1) := by
  unfold pairedProper
  rw [List.getElem?_append_left (by simp <;> omega),List.getElem?_append_left (by simpa)]
  simp [List.getElem?_map,List.getElem?_eq_getElem H]

theorem paired_right_at {i:ℕ} (H:i<P.length) :
    (pairedProper P M)[i+(P.length+M.length)]?=some (P[i].2) := by
  unfold pairedProper
  rw [List.getElem?_append_right (by simp <;> omega)]
  have E:i+(P.length+M.length)-(P.map Prod.fst++M).length=i:=by simp <;> omega
  rw [E]
  simp [List.getElem?_map,List.getElem?_eq_getElem H]

theorem paired_head {v:Ω×Ω} (h:P.head?=some v) :
    (pairedProper P M).head?=some v.1 := by
  obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp h
  simp [pairedProper,e]

theorem prefl_iff (h:(pairedProper P M).head?=some p)
    (pw:(pairedProper P M).Pairwise (· < ·)) :
    PRefl p q P ↔ Refl (BelowR Fact q) (pairedProper P M) q (P.length+M.length) := by
  constructor
  · intro R F low
    obtain ⟨f,mono,fix,pin,keep⟩:=R F low
    refine ⟨f,mono,fun z hz L=>fix _ hz (L _ (List.mem_of_head? h)),?_,keep⟩
    intro i x y X Y hy
    have iy:i+(P.length+M.length)<(pairedProper P M).length:=
      (List.getElem?_eq_some_iff.mp Y).1
    rw [paired_length] at iy
    have ip:i<P.length:=by omega
    have X':x=P[i].1:=Option.some.inj (X.symm.trans (paired_left_at (M:=M) ip))
    have Y':y=P[i].2:=Option.some.inj (Y.symm.trans (paired_right_at (M:=M) ip))
    rw [X',Y']
    exact pin _ (List.getElem_mem ip) (Y' ▸ hy)
  · intro R F low
    obtain ⟨f,mono,fix,pin,keep⟩:=R F low
    refine ⟨f,mono,?_,?_,keep⟩
    · intro z hz zp
      apply fix _ hz
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp h
      rw [e] at pw
      intro w hw
      rw [e] at hw
      rcases List.mem_cons.mp hw with eq|mem
      · exact eq ▸ zp
      exact zp.trans ((List.pairwise_cons.mp pw).1 _ mem)
    · intro v hv hy
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hv
      exact pin i _ _ (paired_left_at (M:=M) hi) (paired_right_at (M:=M) hi) hy

theorem PRefl.sublist (R:PRefl p q P) (S:Q.Sublist P) : PRefl p q Q := by
  intro F low
  obtain ⟨f,M,fix,pin,keep⟩:=R F low
  exact ⟨f,M,fix,fun v hv h=>pin _ (S.subset hv) h,keep⟩

theorem paired_sublist (S:Q.Sublist P) : (pairedProper Q M).Sublist (pairedProper P M) := by
  unfold pairedProper
  exact ((S.map Prod.fst).append (List.Sublist.refl M)).append (S.map Prod.snd)

/-- Deleting any matched pairs from an EVEN intermediate row
at stride at least four preserves the actual Fact, provided
the original head remains. The width-three pointer case is
not silently ignored. -/
theorem even_matched_projection (S:Q.Sublist P) (L:3≤Q.length)
    (h:Q.head?=P.head?)
    (T:Fact (pairedProper P [x]++[y]) (P.length+1)) :
    Fact (pairedProper Q [x]++[y]) (Q.length+1) := by
  have ne:Q≠[]:=by intro E;simp [E] at L
  let v:=Q.head ne
  have vh:Q.head?=some v:=List.head?_eq_some_head ne
  have ph:P.head?=some v:=h.symm.trans vh
  have hP:=paired_head (M:=[x]) ph
  have hQ:=paired_head (M:=[x]) vh
  have pwP:(pairedProper P [x]).Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape T).1).1
  have pwQ:(pairedProper Q [x]).Pairwise (· < ·):=
    pwP.sublist (paired_sublist S)
  have B:= (fact_unfold (c:=y) (by simp) T).1
  have reflP:Refl (BelowR Fact y) (pairedProper P [x]) y (P.length+[x].length):=by
    simpa using B.2.1
  have PR: PRefl v.1 y P:=(prefl_iff hP pwP).mpr reflP
  have QR:=PR.sublist S
  have reflQ:= (prefl_iff hQ pwQ).mp QR
  apply fact_of_basic (c:=y) (by simp)
  · refine ⟨⟨(fact_shape T).1.sublist ((paired_sublist S).append (List.Sublist.refl [y])),
      by omega,?_⟩,?_,?_⟩
    · have E: (pairedProper Q [x]).length=2*Q.length+1:=by simpa using paired_length (P:=Q) (M:=[x])
      simp [E]
      omega
    · simpa using reflQ
    · omega
  intro suit
  have size:=suit.1
  have E:(pairedProper Q [x]).length=2*Q.length+1:=by simpa using paired_length (P:=Q) (M:=[x])
  simp [E] at size
  omega

#print axioms prefl_iff
#print axioms PRefl.sublist
#print axioms even_matched_projection
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

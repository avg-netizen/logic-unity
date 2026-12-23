import LogicUnity.CrossRepo.RawCompletionConfluence
import LogicUnity.CrossRepo.RawCompletionPrefix
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LogicUnity.CrossRepo.DotCrossRootLowBridge
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawStableSweep
open RawCompletionConfluence RawOrderedCopy RawCompletionNormal
open scoped Ordinal

def bridgeRow (i : ℕ) : Row×ℕ := ([0,1,3,i,i+1],2)
def grow (a i : ℕ) : Row×ℕ := ([a,i,i+1],1)
def relay (i : ℕ) : Row×ℕ := ([3,i,i+1,i+2],1)
def bridge (U : Pat) : Pat := U++[bridgeRow (U.length+1)]
def grow3 (U : Pat) : Pat := U++[grow 3 (U.length+1)]
def first (U : Pat) : Pat := grow3 U++[relay (U.length+1)]
def second (U : Pat) : Pat := grow3 U++[grow (U.length+1) (U.length+2)]
def third (U : Pat) : Pat := grow3 (grow3 U)

def bridgeAtRow (a i : ℕ) : Row×ℕ :=
  if a=3 then bridgeRow i else ([0,1,3,a,i,i+1],3)
def growAt (a : ℕ) (U : Pat) : Pat := U++[grow a (U.length+1)]
def relayAt (a i : ℕ) : Row×ℕ := ([a,i,i+1,i+2],1)
def bridgeAt (a : ℕ) (U : Pat) : Pat := U++[bridgeAtRow a (U.length+1)]
def firstAt (a : ℕ) (U : Pat) : Pat := growAt a U++[relayAt a (U.length+1)]
def secondAt (a : ℕ) (U : Pat) : Pat := growAt a U++[grow (U.length+1) (U.length+2)]
def thirdAt (a : ℕ) (U : Pat) : Pat := growAt a (growAt a U)

theorem stable_unsuitable_append {U D : Pat} (s : Stable U)
    (h : ∀ r∈D,suitable r.1=false) : Stable (U++D) := by
  intro tail r hm su
  rcases List.mem_append.mp hm with hu|hd
  · simpa only [List.append_assoc] using s (D++tail) r hu su
  · rw [h r hd] at su
    contradiction

theorem stable_grow {U : Pat} (s : Stable U) : Stable (grow3 U) :=
  stable_unsuitable_append s (by intro r m;obtain rfl:=List.mem_singleton.mp m;simp [relay,relayAt,grow,suitable])
theorem stable_first {U : Pat} (s : Stable U) : Stable (first U) :=
  stable_unsuitable_append (stable_grow s) (by intro r m;obtain rfl:=List.mem_singleton.mp m;simp [relay,relayAt,grow,suitable])
theorem stable_second {U : Pat} (s : Stable U) : Stable (second U) :=
  stable_unsuitable_append (stable_grow s) (by intro r m;obtain rfl:=List.mem_singleton.mp m;simp [relay,relayAt,grow,suitable])
theorem stable_third {U : Pat} (s : Stable U) : Stable (third U) := stable_grow (stable_grow s)

theorem raw_grow_at {a i : ℕ} (lo : a < i) : RowAt i (grow a i) := by
  refine ⟨?_,by simp [grow,bridgeRow],rfl,rfl,by simp [grow,bridgeRow,StepAllowed]⟩
  simp [grow,Increasing,List.pairwise_cons,lo,lo.le]

theorem bridge_at {i : ℕ} (lo : 3 < i) : RowAt i (bridgeRow i) := by
  refine ⟨?_,by simp [grow,bridgeRow],rfl,rfl,by simp [grow,bridgeRow,StepAllowed]⟩
  simp [bridgeRow,Increasing,List.pairwise_cons,lo,show 0 < i by omega,show 1 < i by omega,show 3 ≤ i by omega]

theorem bridge_valid {U : Pat} (u : Valid U) (p : 2 < U.length) : Valid (bridge U) :=
  valid_snoc u (bridge_at (i:=U.length+1) (by omega))

theorem grow_valid {U : Pat} (u : Valid U) (p : 2 < U.length) : Valid (grow3 U) :=
  valid_snoc u (raw_grow_at (a:=3) (i:=U.length+1) (by omega))

theorem copied_bridge {U : Pat} (u : Valid U) (p : 2 < U.length) :
    copied (bridge U)=some (first U) := by
  let i := U.length+1
  have hi : 3 < i := by dsimp [i];omega
  obtain ⟨D,eq⟩ := u.starts
  have take : (U++[bridgeRow i]).take 2=base := by rw [←eq];simp [base]
  change copied (U++[bridgeRow i])=some (U++[grow 3 i]++[relay i])
  rw [bridgeRow,copied_concat (by omega)]
  unfold copiedWith
  change (if 5 < 2+2 ∨ 1 < 1 then none else (optMap _ (((U++[bridgeRow i]).drop (1-1)).take (3-1))).map ((U++[bridgeRow i]).dropLast++·))=_
  simp only [Nat.reduceAdd,Nat.reduceLT,false_or,if_false,Nat.sub_self,List.drop_zero,Nat.reduceSub,take,List.dropLast_concat]
  have img : optMap (fun r : Row×ℕ=>(ap r.1 [0,1,3,i,i+1] 2).map (fun s=>(s,r.2))) base =
      some [grow 3 i,relay i] := by
    simp [base,optMap,ap,apEntry,fromEnd,grow,relay,show 0 < i by omega,
      show 1 < i by omega,show 2 < i by omega,show i+2=i+1+1 by omega]
    all_goals omega
  rw [img]
  simp [List.append_assoc]

theorem M_of_stable_copy {P Q : Pat} (c : copied P=some Q) (s : Stable Q) : M P=some Q := by
  change (copied P).map canonical=some Q
  rw [c,Option.map_some,←stable_fixed s (canonical_path Q)]

theorem stable_growAt {U : Pat} (s : Stable U) (a : ℕ) : Stable (growAt a U) :=
  stable_unsuitable_append s (by intro r m;obtain rfl:=List.mem_singleton.mp m;simp [relay,relayAt,grow,suitable])
theorem stable_firstAt {U : Pat} (s : Stable U) (a : ℕ) : Stable (firstAt a U) :=
  stable_unsuitable_append (stable_growAt s a) (by intro r m;obtain rfl:=List.mem_singleton.mp m;simp [relay,relayAt,grow,suitable])
theorem stable_secondAt {U : Pat} (s : Stable U) (a : ℕ) : Stable (secondAt a U) :=
  stable_unsuitable_append (stable_growAt s a) (by intro r m;obtain rfl:=List.mem_singleton.mp m;simp [relay,relayAt,grow,suitable])
theorem stable_thirdAt {U : Pat} (s : Stable U) (a : ℕ) : Stable (thirdAt a U) :=
  stable_growAt (stable_growAt s a) a

theorem bridgeAt_at {a i : ℕ} (lo : 3 ≤ a) (fit : a < i) : RowAt i (bridgeAtRow a i) := by
  by_cases e : a=3
  · rw [bridgeAtRow,if_pos e];exact bridge_at (by omega)
  · rw [bridgeAtRow,if_neg e]
    refine ⟨?_,by simp [grow,bridgeRow],rfl,rfl,by simp [grow,bridgeRow,StepAllowed]⟩
    simp [Increasing,List.pairwise_cons,show 3 < a by omega,fit,
      show 0 < i by omega,show 1 < i by omega,show 3 < i by omega,
      show 0 < a by omega,show 1 < a by omega]
    omega

theorem bridgeAt_valid {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    Valid (bridgeAt a U) := valid_snoc u (bridgeAt_at (i:=U.length+1) lo (by omega))

theorem growAt_valid {U : Pat} {a : ℕ} (u : Valid U) (fit : a ≤ U.length) :
    Valid (growAt a U) := valid_snoc u (raw_grow_at (a:=a) (i:=U.length+1) (by omega))

theorem copied_bridgeAt {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    copied (bridgeAt a U)=some (firstAt a U) := by
  by_cases e : a=3
  · subst a
    exact copied_bridge u (by omega)
  let i := U.length+1
  have hi : a < i := by dsimp [i];omega
  obtain ⟨D,eq⟩ := u.starts
  have take : (U++[bridgeAtRow a i]).take 2=base := by rw [←eq];simp [base]
  change copied (U++[bridgeAtRow a i])=some (U++[grow a i]++[relayAt a i])
  rw [bridgeAtRow,if_neg e] at take
  rw [bridgeAtRow,if_neg e,copied_concat (by omega)]
  unfold copiedWith
  change (if 6 < 3+2 ∨ 1 < 1 then none else (optMap _ (((U++[([0,1,3,a,i,i+1],3)]).drop (1-1)).take (3-1))).map ((U++[([0,1,3,a,i,i+1],3)]).dropLast++·))=_
  simp only [Nat.reduceAdd,Nat.reduceLT,false_or,if_false,Nat.sub_self,List.drop_zero,Nat.reduceSub,take,List.dropLast_concat]
  have img : optMap (fun r : Row×ℕ=>(ap r.1 [0,1,3,a,i,i+1] 3).map (fun s=>(s,r.2))) base =
      some [grow a i,relayAt a i] := by
    simp [base,optMap,ap,apEntry,fromEnd,grow,relayAt,show 0 < i by omega,
      show 1 < i by omega,show 2 < i by omega,show i+2=i+1+1 by omega]
    all_goals omega
  rw [img]
  simp [List.append_assoc]

theorem copied_firstAt {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    copied (firstAt a U)=some (secondAt a U) := by
  let i := U.length+1
  have hi : a < i := by dsimp [i];omega
  have span : (((U++[grow a i])++[relayAt a i]).drop (i-1)).take (i+1-i)=[grow a i] := by
    rw [show i-1=U.length by simp [i],show i+1-i=1 by omega,List.append_assoc,List.drop_left]
    rfl
  change copied ((U++[grow a i])++[relayAt a i])=some ((U++[grow a i])++[grow i (i+1)])
  rw [relayAt,copied_concat (q:=U++[grow a i]) (by simp only [List.length_append,List.length_singleton];omega)]
  unfold copiedWith
  change (if 4 < 1+2∨i < 1 then none else (optMap _ ((((U++[grow a i])++[relayAt a i]).drop (i-1)).take (i+1-i))).map (((U++[grow a i])++[relayAt a i]).dropLast++·))=_
  rw [if_neg (by omega),span,List.dropLast_concat]
  simp [optMap,grow,ap,apEntry,fromEnd,show ¬ (i < a) by omega,show ¬i=0 by omega,
    show a < i by omega,show a ≤ i by omega,show ¬ (i+1 < i) by omega,show ¬ (i+1 < a) by omega,show i+1+(i+1)-i=i+2 by omega]
  all_goals omega

theorem copied_secondAt {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    copied (secondAt a U)=some (thirdAt a U) := by
  let i := U.length+1
  have hi : a < i := by dsimp [i];omega
  have span : (((U++[grow a i])++[grow i (i+1)]).drop (i-1)).take (i+1-i)=[grow a i] := by
    rw [show i-1=U.length by simp [i],show i+1-i=1 by omega,List.append_assoc,List.drop_left]
    rfl
  have out : thirdAt a U=(U++[grow a i])++[grow a (i+1)] := by
    unfold thirdAt growAt
    rw [show (U++[grow a (U.length+1)]).length+1=i+1 by simp [i]]
  rw [out]
  change copied ((U++[grow a i])++[grow i (i+1)])=some ((U++[grow a i])++[grow a (i+1)])
  rw [show grow i (i+1)=([i,i+1,i+2],1) by simp [grow],
    copied_concat (q:=U++[grow a i]) (by simp only [List.length_append,List.length_singleton];omega)]
  unfold copiedWith
  change (if 3 < 1+2∨i < 1 then none else (optMap _ ((((U++[grow a i])++[grow i (i+1)]).drop (i-1)).take (i+1-i))).map (((U++[grow a i])++[grow i (i+1)]).dropLast++·))=_
  rw [if_neg (by omega),span,List.dropLast_concat]
  simp [optMap,grow,ap,apEntry,fromEnd,show ¬i=0 by omega,show a < i by omega,show a ≤ i by omega,show ¬ (i+1 < a) by omega,show i+1+(i+1)-i=i+2 by omega]
  all_goals omega

#print axioms copied_bridge
theorem firstAt_move {U : Pat} {a : ℕ} (u : Valid U) (s : Stable U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    M (bridgeAt a U)=some (firstAt a U) := M_of_stable_copy (copied_bridgeAt u lo fit) (stable_firstAt s a)
theorem secondAt_move {U : Pat} {a : ℕ} (u : Valid U) (s : Stable U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    M (firstAt a U)=some (secondAt a U) := M_of_stable_copy (copied_firstAt u lo fit) (stable_secondAt s a)
theorem thirdAt_move {U : Pat} {a : ℕ} (u : Valid U) (s : Stable U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    M (secondAt a U)=some (thirdAt a U) := M_of_stable_copy (copied_secondAt u lo fit) (stable_thirdAt s a)
theorem copied_nonNative_M {U : Pat} {t : Row×ℕ} {Q : Pat} (len : 2 ≤ U.length)
    (h : t.1.take 3≠[0,1,2]) (c : copied (U++[t])=some Q) :
    Raw.case (U++[t])=.M := by
  obtain ⟨r,l⟩ := t
  rw [Raw.case,if_neg (by simp;omega),c,if_neg (Option.some_ne_none _),
    kind_concat (by omega),if_neg (fun p=>h p.1),if_neg (fun p=>h p.1)]

theorem bridgeAt_case {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    Raw.case (bridgeAt a U)=.M := by
  apply copied_nonNative_M u.base_len _ (copied_bridgeAt u lo fit)
  unfold bridgeAtRow
  split <;> simp [bridgeRow]

theorem firstAt_case {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    Raw.case (firstAt a U)=.M := by
  apply copied_nonNative_M _ _ (copied_firstAt u lo fit)
  · simp [growAt];have := u.base_len;omega
  · intro h
    have hz := congrArg (fun xs : Row=>xs.headD 0) h
    simp [relayAt] at hz
    omega

theorem secondAt_case {U : Pat} {a : ℕ} (u : Valid U) (lo : 3 ≤ a) (fit : a ≤ U.length) :
    Raw.case (secondAt a U)=.M := by
  apply copied_nonNative_M _ _ (copied_secondAt u lo fit)
  · simp [growAt];have := u.base_len;omega
  · intro h
    have hz := congrArg (fun xs : Row=>xs.headD 0) h
    simp [grow] at hz

#print axioms bridgeAt_case
#print axioms firstAt_case
#print axioms secondAt_case
#print axioms firstAt_move
#print axioms secondAt_move
#print axioms thirdAt_move
end LogicUnity.CrossRepo.DotCrossRootLowBridge

import LogicUnity.CrossRepo.RawFrozenSuffixMoves

/-! All literal cases, including del on a failed copy,
agree above the stopped cut. Nonempty active suffixes
stay in the separated grammar on every successful call. -/
namespace LogicUnity.CrossRepo.RawFrozenSuffixCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawTransientClosure

private theorem classify_shell {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (s : Shell t) :
    Active t ∨ t=nodeRow 0 i ∨ ∃ a,3 ≤ a ∧ a < i ∧ t=nodeRow a i := by
  cases s with
  | high h=>exact .inl (.inl h)
  | mixed step fit h=>exact .inl (.inr ⟨_,step,fit,h,rfl⟩)
  | @root z len hi =>
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    have x : a=i := u.own
    have y : b=i+1 := u.next
    exact .inr (.inl (by simp [x,y,nodeRow]))
  | @node z len hi =>
    obtain ⟨p,a,b,rfl⟩ := List.length_eq_three.mp len
    have ph : 3 ≤ p := hi _ (by simp)
    have x : a=i := u.own
    have y : b=i+1 := u.next
    have inc := u.increasing
    have lt : p < i := by simp [Increasing,List.pairwise_cons,x,y] at inc;omega
    exact .inr (.inr ⟨p,ph,lt,by simp [x,y,nodeRow,show p≠0 by omega]⟩)

private theorem node_inflate_root (i d : ℕ) (h : 3 ≤ i) :
    mapRow (sh 3 d) (nodeRow 0 i)=nodeRow 0 (i+d) := by
  simp [nodeRow,sh,mapRow,show ¬i < 3 by omega,show ¬i+1 < 3 by omega,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem node_inflate (a i d : ℕ) (ha : 3 ≤ a) (h : 3 ≤ i) :
    mapRow (sh 3 d) (nodeRow a i)=nodeRow (a+d) (i+d) := by
  simp [nodeRow,sh,mapRow,show a≠0 by omega,
    show ¬a < 3 by omega,show ¬i < 3 by omega,show ¬i+1 < 3 by omega,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem high_kind {P : Pat} {t : Row×ℕ} (len : 2 ≤ P.length) (ht : High t.1) :
    Raw.kind (P++[t])=.M := by
  obtain ⟨s,l⟩ := t
  rw [kind_concat (by omega)]
  have e : s.take 3 ≠ [0,1,2] := by
    intro eq
    have z : 0∈s.take 3 := by simp [eq]
    have := ht 0 (List.mem_of_mem_take z)
    omega
  simp [e]

private theorem active_kind {P : Pat} {t : Row×ℕ} (len : 2 ≤ P.length) (ht : Active t) :
    Raw.kind (P++[t])=.M := by
  rcases ht with hi|⟨z,step,fit,_,eq⟩
  · exact high_kind len hi
  obtain ⟨s,l⟩ := t
  change s=[0,1,2]++z at eq
  subst s
  rw [kind_concat (by omega)]
  change l+2 ≤ z.length at fit
  change 3 ≤ l at step
  simp [show z.length ≠ 2 by omega,show z.length ≠ 3 by omega]

private theorem active_tags {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (v : Valid (base++D++[t])) (hi : Active t) :
    Raw.case (base++D++[t])=(if (copiedBody D t).isNone then .del else .M) ∧
      Raw.case (inflate U (D++[t]))=(if (copiedBody D t).isNone then .del else .M) := by
  have lu := u.base_len
  have nd : 2 ≤ (base++D).length := by simp [base]
  have nd' : 2 ≤ (inflate U D).length := by simp [inflate];omega
  have lo := active_cut (rowAt_last v) hi
  have c1 := copy_at_base v lo
  have c2 := copy_at_inflation u v lo
  have kd := active_kind nd hi
  have kv : Raw.kind (inflate U D++[mapRow (sh 3 (U.length-2)) t])=.M :=
    (kind_transport (Q:=inflate U D) (Q':=base++D) (by decide) t (by omega) (by omega)).trans kd
  have le1 : (base++D++[t]).length≠2 := by
    rw [List.length_append,List.length_singleton]
    omega
  have le2 : (inflate U D++[mapRow (sh 3 (U.length-2)) t]).length≠2 := by
    rw [List.length_append,List.length_singleton]
    omega
  constructor
  · rw [Raw.case,if_neg le1,c1]
    cases copiedBody D t<;> simp only [Option.map_none,Option.map_some,Option.isNone,
      reduceCtorEq,if_true,if_false,kd]
  · rw [inflate_snoc,Raw.case,if_neg le2,c2]
    cases copiedBody D t<;> simp only [Option.map_none,Option.map_some,Option.isNone,
      reduceCtorEq,if_true,if_false,kv]

private theorem root_tags {U D : Pat} (u : Valid U) {i : ℕ} (big : 3 ≤ i) :
    Raw.case (base++D++[nodeRow 0 i])=.successor ∧
      Raw.case (inflate U (D++[nodeRow 0 i]))=.successor := by
  obtain ⟨A,e⟩ := u.starts
  refine ⟨by simpa using case_node D 0 i,?_⟩
  have eq : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←e,List.append_assoc]
  rw [inflate_snoc,node_inflate_root i _ big,eq]
  simpa using case_node (A++Lift (U.length-2) D) 0 (i+(U.length-2))

private theorem node_tags {U D : Pat} (u : Valid U) {a i : ℕ} (ha : 3 ≤ a) (big : 3 ≤ i) :
    Raw.case (base++D++[nodeRow a i])=.limit ∧
      Raw.case (inflate U (D++[nodeRow a i]))=.limit := by
  obtain ⟨A,e⟩ := u.starts
  refine ⟨by simpa [show a≠0 by omega] using case_node D a i,?_⟩
  have eq : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←e,List.append_assoc]
  rw [inflate_snoc,node_inflate a i _ ha big,eq]
  simpa only [if_neg (show a+(U.length-2)≠0 by omega)] using
    (case_node (A++Lift (U.length-2) D) (a+(U.length-2)) (i+(U.length-2)))

theorem same_case_above {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (iso : Isolated D) (ne : D≠[]) : Raw.case (inflate U D)=Raw.case (base++D) := by
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have r := rowAt_last vv
  have big : 3 ≤ (base++D).length+1 := by simp [base]
  rcases classify_shell r (iso t (by simp)) with h|e|⟨a,lo,fit,e⟩
  · have k := active_tags u vv h
    rw [←List.append_assoc,k.1,k.2]
  · rw [e]
    have k := root_tags (D:=D) u big
    rw [←List.append_assoc,k.1,k.2]
  · rw [e]
    have k := node_tags (D:=D) u lo big
    rw [←List.append_assoc,k.1,k.2]

/-- Common successor data for every index. The option is absent
in both tapes on a failed or unused call. -/
theorem raw_step_at_cut {U D : Pat} (u : Valid U) (st : Stable U)
    (v : Valid (base++D)) (iso : Isolated D) (ne : D≠[]) (m : ℕ) :
    ∃ out : Option Pat,rawStep (base++D) m=out.map (base++·) ∧
      rawStep (inflate U D) m=out.map (inflate U) ∧ ∀ Y,out=some Y→Isolated Y := by
  classical
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have r := rowAt_last vv
  have big : 3 ≤ (base++D).length+1 := by simp [base]
  have pref : Isolated D := fun t e=>iso t (List.mem_append_left _ e)
  have old : Valid (base++D) := by
    have e := vv.dropLast (by simp [base])
    rwa [List.dropLast_concat] at e
  rw [←List.append_assoc]
  rcases classify_shell r (iso t (by simp)) with h|e|⟨a,lo,fit,e⟩
  · obtain ⟨c1,c2⟩ := active_tags u vv h
    cases cp : copiedBody D t with
    | none =>
      refine ⟨if m=0 then some D else none,?_,?_,?_⟩
      · rw [rawStep,c1,cp]
        by_cases z : m=0<;> simp [z]
      · rw [rawStep,c2,cp,inflate_snoc]
        by_cases z : m=0<;> simp [z]
      · intro Y eq
        split at eq
        · exact Option.some.inj eq ▸ pref
        · contradiction
    | some W =>
      obtain ⟨out,l1,l2,done⟩ := active_moves_at_cut u st vv pref h
      refine ⟨if m=0 then out else none,?_,?_,?_⟩
      · rw [rawStep,c1,cp]
        by_cases z : m=0
        · simpa [z,List.append_assoc] using l1
        · simp [z]
      · rw [rawStep,c2,cp]
        by_cases z : m=0<;> simp [z,l2]
      · intro Y eq
        split at eq
        · exact done _ eq
        · contradiction
  · rw [e]
    obtain ⟨c1,c2⟩ := root_tags (D:=D) u big
    refine ⟨if m=0 then some D else none,?_,?_,?_⟩
    · rw [rawStep,c1]
      by_cases z : m=0<;> simp [z]
    · rw [rawStep,c2,inflate_snoc]
      by_cases z : m=0<;> simp [z]
    · intro Y eq
      split at eq
      · exact Option.some.inj eq ▸ pref
      · contradiction
  · rw [e]
    obtain ⟨c1,c2⟩ := node_tags (D:=D) u lo big
    rw [rawStep,c1,rawStep,c2]
    obtain ⟨out,k1,k2,done⟩ := iterate_at_cut u old pref lo fit (m+1)
    have f : mapRow (sh 3 (U.length-2)) (nodeRow a ((base++D).length+1))=
        nodeRow (a+(U.length-2)) ((base++D).length+1+(U.length-2)) :=
      node_inflate _ _ _ lo big
    refine ⟨out,?_,?_,done⟩
    · simpa only [E,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (show a≠0 by omega),fromEnd,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,List.length_cons,List.length_nil,
        show 6-3=3 by decide] using k1
    · rw [inflate_snoc,f]
      simpa only [E,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (show a+(U.length-2)≠0 by omega),fromEnd,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,List.length_cons,List.length_nil,
        show 6-3=3 by decide] using k2

#print axioms raw_step_at_cut
end LogicUnity.CrossRepo.RawFrozenSuffixCopy

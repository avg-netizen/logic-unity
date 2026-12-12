import LogicUnity.Lanes.AstraA7.Floor

/-! Project a six-entry /2 row to its last four entries at step 1.
This preserves all predecessor reads. Successful M calls at other
terminals commute with projection, including the whole completion sweep. -/
namespace LogicUnity.Lanes.AstraA7.Erase
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawCompletionLocality Band

def mark (r : R) : Prop := r.1.length=6 ∧ r.2=2
instance (r : R) : Decidable (mark r) := by unfold mark; infer_instance
def shrink (r : R) : R := if mark r then (r.1.drop 2,1) else r
def project (P : Pat) := P.map shrink

theorem unchanged {r : R} (h : ¬mark r) : shrink r=r := if_neg h

theorem same (r : R) :
    suitable (shrink r).1=suitable r.1 ∧ fromEnd (shrink r).1 3=fromEnd r.1 3 := by
  by_cases h : mark r
  · rw [shrink,if_pos h]
    simp [suitable,fromEnd,h.1,List.getD_eq_getElem?_getD]
  rw [unchanged h]; exact ⟨rfl,rfl⟩

theorem atD (P : Pat) (i : ℕ) : (project P).getD i ([],0)=shrink (P.getD i ([],0)) := by
  simp only [project,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases P[i]? <;> rfl

theorem chains (P : Pat) (lo fuel x : ℕ) :
    chainXs (project P) lo fuel x=chainXs P lo fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ n ih => simp only [chainXs,atD,(same _).2,ih]

theorem faces_high (r : R) (i : ℕ) {S : Row} (ne : S≠[]) (hi : 2≤r.2) :
    ∀ w∈compBlock r i S, 2<w.2 := by
  intro w hw
  simp only [compBlock,List.mem_append,List.mem_map,List.mem_singleton] at hw
  have := List.length_pos_of_ne_nil ne
  rcases hw with ⟨m,_,rfl⟩|rfl <;> simp only <;> omega

theorem comm_later (i u : ℕ) (r : R) :
    shrink (laterRow i u r)=laterRow i u (shrink r) := by
  have e : mark (laterRow i u r) ↔ mark r := by simp [mark,laterRow]
  simp only [shrink,e]
  split <;> simp [laterRow,List.map_drop]

theorem one {P : Pat} (v : Valid P) {i : ℕ} (hi : i<P.length)
    (su : suitable P[i].1=true) :
    fullcomp (project P) (i+1)=project (fullcomp P (i+1)) := by
  obtain ⟨sz,big⟩ := suitable_size (v.rows i hi) su
  have keep : shrink P[i]=P[i] := unchanged (by unfold mark; omega)
  have atP := List.getElem?_eq_getElem hi
  have atQ : (project P)[i]?=some P[i] := by rw [project,List.getElem?_map,atP,Option.map_some,keep]
  let T := inserted P (gapLo P[i]) (gapHi P[i])
  rw [fullcomp,fullcomp,Nat.add_sub_cancel,atP,atQ]
  change comp _ _ ((chainXs (project P) _ _ _).drop 1).dropLast=_
  rw [chains]
  change comp (project P) (i+1) T=project (comp P (i+1) T)
  by_cases z : T=[]
  · simp [z,comp]
  rw [splice_relation i atP z,splice_relation i atQ z]
  let S := T.insertionSort (·≤·)
  have ne : S≠[] := by
    have len : S.length=T.length := (List.perm_insertionSort ..).length_eq
    exact List.ne_nil_of_length_pos (len.symm ▸ List.length_pos_of_ne_nil z)
  have face : (compBlock P[i] (i+1) S).map shrink=compBlock P[i] (i+1) S := by
    conv_rhs => rw [←List.map_id (l:=compBlock P[i] (i+1) S)]
    apply List.map_congr_left
    intro w hw
    exact unchanged (by have := faces_high _ _ ne big w hw; unfold mark; omega)
  unfold S at face
  simp only [splice,project,List.map_append,List.map_take,List.map_drop,List.map_map,
    Function.comp_def,comm_later,face]

def finish (Q : Pat) :=
  ((List.range Q.length).reverse.filter (fun k=>suitable (Q.getD k ([],0)).1)).foldl
    (fun X k=>fullcomp X (k+1)) Q

theorem fold {P : Pat} (v : Valid P) (ks : List ℕ)
    (ord : List.Pairwise (· > ·) ks)
    (live : ∀ k∈ks,∃ h : k<P.length,suitable P[k].1=true) :
    ks.foldl (fun X k=>fullcomp X (k+1)) (project P)=
      project (ks.foldl (fun X k=>fullcomp X (k+1)) P) := by
  induction ks generalizing P with
  | nil => rfl
  | cons i ks ih =>
    obtain ⟨hi,su⟩ := live i (by simp)
    obtain ⟨vv,pre,len⟩ := fullcomp_post v hi su
    rw [List.foldl_cons,List.foldl_cons,one v hi su]
    apply ih vv (List.pairwise_cons.mp ord).2
    intro j hj
    obtain ⟨hj',sj⟩ := live j (by simp [hj])
    have ji := (List.pairwise_cons.mp ord).1 j hj
    have e := pre.getElem (show j<(P.take i).length by simp; omega)
    rw [List.getElem_take] at e
    rw [e] at sj
    exact ⟨hj'.trans_le len,sj⟩

theorem completion {Q : Pat} (v : Valid Q) :
    finish (project Q)=project (finish Q) := by
  have len : (project Q).length=Q.length := by simp [project]
  simp only [finish,len,atD,(same _).1]
  apply fold v
  · exact List.pairwise_lt_range.reverse.sublist (List.filter_sublist ..)
  · intro i hi
    obtain ⟨a,s⟩ := List.mem_filter.mp hi
    have h := List.mem_range.mp (List.mem_reverse.mp a)
    exact ⟨h,by rwa [List.getD_eq_getElem _ _ h] at s⟩

#print axioms chains
#print axioms completion

private theorem rel_opt {α β : Type} (f : α→Option β) {A : List α} {B : List β}
    (h : List.Forall₂ (fun a b=>f a=some b) A B) : optMap f A=some B := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [optMap,h,ih]

theorem mapped {t r u : R} (e : remap t r=some u) :
    remap t (shrink r)=some (shrink u) := by
  unfold remap at e
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp e
  have eq := ap_length hs
  simp only [shrink,mark,←eq]
  split
  · unfold ap at hs
    split at hs
    · contradiction
    rename_i guard
    have m := rel_opt _ (List.forall₂_drop 2 (optMap_rel _ hs))
    simp only [remap,ap,if_neg guard,m,Option.map_some]
  · simp [remap,hs]

private theorem mapped_all (t : R) {B D : Pat} (e : optMap (remap t) B=some D) :
    optMap (remap t) (project B)=some (project D) := by
  have rel := optMap_rel _ e
  clear e
  induction rel with
  | nil => rfl
  | cons h _ ih =>
    simp only [project,List.map_cons,optMap,mapped h]
    exact (by unfold project at ih; rw [ih])

theorem ordinary {Z Q : Pat} {t : R} (nt : ¬mark t) (cp : copied (Z++[t])=some Q) :
    copied (project Z++[t])=some (project Q) := by
  have nz : Z.length≠1 := by
    intro z
    rw [copied,if_pos (by simp [z])] at cp
    contradiction
  obtain ⟨s,l⟩ := t
  rw [copied_concat nz] at cp
  rw [copied_concat (by simp [project,nz])]
  unfold copiedWith at cp ⊢
  split at cp
  · contradiction
  rename_i ok
  rw [if_neg ok]
  obtain ⟨D,e,rfl⟩ := Option.map_eq_some_iff.mp cp
  have a := mapped_all (s,l) e
  rw [List.dropLast_concat,List.dropLast_concat]
  simp only [project,List.map_take,List.map_drop,List.map_append,List.map_cons,List.map_nil] at a ⊢
  rw [unchanged nt] at a
  unfold remap at a
  rw [a,Option.map_some]

theorem project_M {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (nt : ¬mark t)
    (go : M (Z++[t])=some Q) : M (project Z++[t])=some (project Q) := by
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp go
  rw [M,ordinary nt cp,Option.map_some]
  exact congrArg some (completion (copied_valid v cp))

theorem project_E {Z Q : Pat} {t : R} {m : ℕ}
    (go : E (Z++[t]) m=some Q) : E (project Z++[t]) m=some (project Q) := by
  obtain ⟨s,l⟩ := t
  rw [E_concat] at go ⊢
  induction m generalizing Z with
  | zero => exact congrArg (fun a=>some (project a)) (Option.some.inj go)
  | succ m ih =>
    obtain ⟨D,e,f⟩ := Option.bind_eq_some_iff.mp go
    have cp : Estep (fromEnd s 3) (project Z)=some (project D) := by
      rw [Estep,show (project Z).length=Z.length by simp [project]]
      exact ordinary (by simp [mark]) e
    rw [Eiter,cp,Option.bind_some]
    exact ih f

def special (a b c : ℕ) : R := ([a,b,c,c+1,c+2,c+3],2)
def triple (a b c : ℕ) : Pat :=
  [([a,b,c,c+1],1),([a,b,c,c+1,c+2],2),special a b c]

theorem contract {H : Pat} {a b c : ℕ} (ab : a<b) (bc : b<c) (len : H.length+1=c)
    (st : Stable H) :
    let Z := H++[([a,b,c,c+1],1),([a,b,c,c+1,c+2],2)]
    let t := special a b c
    case (Z++[t])=.M ∧ M (Z++[t])=some (Z++[shrink t]) := by
  intro Z t
  have ca : a<c := by omega
  have eq : shrink t=([c,c+1,c+2,c+3],1) := by
    rw [shrink,if_pos (by simp [t,mark,special])]
    rfl
  have m : ap [a,b,c,c+1] [a,b,c,c+1,c+2,c+3] 2=some [c,c+1,c+2,c+3] := by
    simp (disch:=omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
      List.getElem?_cons_zero,show (a==b)=false from beq_eq_false_iff_ne.mpr (by omega),
      show c+2+(c+1)-c=c+3 by omega,ca,bc,show c≠0 by omega, show ¬c+1<a by omega,
      show ¬c+1<b by omega,show ¬b<a by omega,show ¬c<a by omega]
  have cp : copied (Z++[t])=some (Z++[shrink t]) := by
    rw [eq]
    have e := copied_block (pre:=H) (blk:=[([a,b,c,c+1],1)]) (mid:=[([a,b,c,c+1,c+2],2)])
      (blk':=[([c,c+1,c+2,c+3],1)]) (t:=[a,b,c,c+1,c+2,c+3]) (l:=2)
      (by simp) len (by simp [fromEnd]) (by simp)
      (by simp [optMap,m])
    simpa only [Z,t,special,List.append_assoc,List.singleton_append] using e
  constructor
  · rw [case,if_neg (by simp [Z]),cp,if_neg (by simp)]
    unfold t special
    rw [kind_concat (by simp [Z])]; simp
  · apply M_of_triv cp
    intro r hr su
    have pre : r∈Z := by
      rcases List.mem_append.mp hr with h|h
      · exact h
      rw [List.mem_singleton.mp h,eq] at su
      simp [suitable] at su
    rcases List.mem_append.mp pre with old|last
    · unfold Z
      rw [List.append_assoc]
      exact st _ r old su
    · simp at last
      rcases last with rfl|rfl
      · simp [suitable] at su
      · apply RawStableCopy.triv_of_predecessor
        · exact bc
        change fromEnd ((Z++_).getD (c-1) ([],0)).1 3≤b
        rw [show c-1=H.length by omega,show Z=H++_ from rfl,List.append_assoc,
          List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
        exact le_rfl
#print axioms project_M
#print axioms project_E
#print axioms contract
end LogicUnity.Lanes.AstraA7.Erase

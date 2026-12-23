import LogicUnity.CrossRepo.DotCrossRootMJunkRank
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

/-- Arbitrary-width high transient rows and ordinary native nodes;
exclude the low-header M part of Shell. -/
inductive NodeHigh : Row×ℕ → Prop
  | high {r : Row×ℕ} : High r.1 → NodeHigh r
  | root {z : Row} : z.length=2 → High z → NodeHigh ([0,1,2]++z,2)
  | node {z : Row} : z.length=3 → High z → NodeHigh ([0,1,2]++z,3)

def NodeHighBody (D : Pat) : Prop := ∀ r ∈ D,NodeHigh r
def NodeHighPat (P : Pat) : Prop := ∃ D,P=base++D ∧ NodeHighBody D

theorem NodeHigh.shell {r : Row×ℕ} (h : NodeHigh r) : Shell r := by
  cases h with
  | high h=>exact .high h
  | root l h=>exact .root l h
  | node l h=>exact .node l h

theorem nodeHigh_append {D E : Pat} (d : NodeHighBody D) (e : NodeHighBody E) :
    NodeHighBody (D++E) := fun r m=>(List.mem_append.mp m).elim (d r) (e r)

theorem nodeHigh_Mtag {U : Pat} {t : Row×ℕ} (v : Valid U) (h : NodeHigh t) (cl : Raw.case (U++[t])=.M) :
    High t.1 := by
  cases h with
  | high h=>exact h
  | @root z len hh=>
    rw [Raw.case,if_neg (by have:=v.base_len;simp;omega)] at cl
    split at cl
    · contradiction
    · rw [kind_concat (by have:=v.base_len;omega)] at cl
      simp [len] at cl
  | @node z len hh=>
    rw [Raw.case,if_neg (by have:=v.base_len;simp;omega)] at cl
    split at cl
    · contradiction
    · rw [kind_concat (by have:=v.base_len;omega)] at cl
      simp [len] at cl

theorem remap_NodeHigh {i : ℕ} {t s r : Row×ℕ} (v : RowAt i t) (ht : High t.1)
    (hs : NodeHigh s) (run : remap t s=some r) : NodeHigh r := by
  obtain ⟨L,rr,e⟩ := Option.map_eq_some_iff.mp run
  subst r
  have len : L.length=s.1.length := (ap_rel rr).length_eq.symm
  have shell := remap_shell v (.inl ht) hs.shell run
  cases hs with
  | high hi=>exact .high (high_rel v ht (ap_rel rr) hi)
  | @root z nl hz=>
    have ln : L.length=5 := by simp [len,nl]
    cases shell with
    | high hh=>exact .high hh
    | root n h=>exact .root n h
    | mixed step fit h=>simp at ln;omega
  | @node z nl hz=>
    have ln : L.length=6 := by simp [len,nl]
    cases shell with
    | high hh=>exact .high hh
    | node n h=>exact .node n h
    | mixed step fit h=>simp at ln;omega

theorem nodeHigh_copied {D Q : Pat} {t : Row×ℕ} (v : Valid (base++D++[t]))
    (s : NodeHighBody D) (ht : High t.1) (cp : copied (base++D++[t])=some Q) :
    NodeHighPat Q := by
  have rv := rowAt_last v
  have lo := active_cut rv (.inl ht)
  have a := copy_span v (by omega : 0 < cutLo t) (by simp [base])
  rw [cp] at a
  obtain ⟨C,runC,e⟩ := Option.map_eq_some_iff.mp a.symm
  have src : ∀ r ∈ spanRows (base++D) t,NodeHigh r := by
    intro r m
    unfold spanRows at m
    rw [List.drop_append,List.drop_of_length_le (by change 2 ≤ cutLo t-1;omega),List.nil_append] at m
    exact s _ (List.mem_of_mem_drop (List.mem_of_mem_take m))
  have rs := optMap_rel _ runC
  have out : NodeHighBody C := by
    intro r m
    obtain ⟨q,mq,qr⟩ := rel_preimage rs m
    exact remap_NodeHigh rv ht (src q mq) qr
  exact ⟨D++C,by simpa [List.append_assoc] using e.symm,nodeHigh_append s out⟩

theorem later_NodeHigh {r : Row×ℕ} (h : NodeHigh r) (i n : ℕ) (lo : 3 ≤ i) :
    NodeHigh (laterRow i n r) := by
  have high {S : Row} (hs : High S) : High (S.map (bump i n)) := by
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have hy := hs y my
    unfold bump;split <;> omega
  have e : ([0,1,2]:Row).map (bump i n)=[0,1,2] := by
    simp [bump,show ¬i < 0 by omega,show ¬i < 1 by omega,show ¬i < 2 by omega]
  cases h with
  | high h=>exact .high (high h)
  | @root z l hz=>
    have q : NodeHigh ([0,1,2]++z.map (bump i n),2) := .root (by simpa only [List.length_map] using l) (high hz)
    simpa only [laterRow,List.map_append,e] using q
  | @node z l hz=>
    have q : NodeHigh ([0,1,2]++z.map (bump i n),3) := .node (by simpa only [List.length_map] using l) (high hz)
    simpa only [laterRow,List.map_append,e] using q

theorem nodeHigh_active_complete {P : Pat} {r : Row×ℕ} (hr : NodeHigh r) (aw : suitable r.1=true)
    (pred : predecessor P 2=1) (z : inserted P (gapLo r) (gapHi r)≠[]) : High r.1 := by
  cases hr with
  | high h=>exact h
  | root l h=>exact (LeafHigh.leaf l h).high_of_inserted_ne pred z
  | node l h=>simp [suitable,l] at aw

theorem nodeHigh_completion {D Q : Pat} (v : Valid (base++D)) (hs : NodeHighBody D)
    (st : CompleteStep (base++D) Q) : NodeHighPat Q := by
  cases st with
  | atRow i fit awake =>
    have lo := suitable_after_base v fit awake
    let j := i-2
    have jd : j < D.length := by simp [base] at fit;dsimp [j];omega
    let r := (base++D)[i]
    have atD : r=D[j]'jd := by
      unfold r
      rw [List.getElem_append_right (by change 2 ≤ i;omega)]
      rfl
    have hr := hs r (atD.symm ▸ List.getElem_mem _)
    have rv : RowAt (i+1) r := v.rows i fit
    let T := inserted (base++D) (gapLo r) (gapHi r)
    have full : fullcomp (base++D) (i+1)=comp (base++D) (i+1) T := by
      unfold fullcomp
      rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
      rfl
    by_cases z : T=[]
    · refine ⟨D,?_,hs⟩
      rw [full,z];simp [comp]
    have aw : suitable r.1=true := awake
    have high : High r.1 := nodeHigh_active_complete hr aw (by rfl) z
    let S := T.insertionSort (· ≤ ·)
    have hh : High S := by
      have hLo : 3 ≤ gapLo r := high_getD high (by have:=rv.step_fits;omega)
      have g := (gap_bounds rv awake).2.1
      have bins := (inserted_sort v (lo:=gapLo r) (hi:=gapHi r) (by omega)).2
      intro x m
      exact hLo.trans (bins x m).1.le
    let E := D.take j++compBlock r (i+1) S++(D.drop (j+1)).map (laterRow (i+1) S.length)
    refine ⟨E,?_,?_⟩
    · rw [full,splice_relation i (List.getElem?_eq_getElem fit) z]
      have pre : (base++D).take i=base++D.take j := by
        rw [List.take_append,List.take_of_length_le (show base.length ≤ i from lo)]
        rfl
      have post : (base++D).drop (i+1)=D.drop (j+1) := by
        rw [List.drop_append,List.drop_of_length_le (show base.length ≤ i+1 by change 2 ≤ i+1;omega),List.nil_append]
        congr 1
        dsimp [j]
        change i+1-2=i-2+1
        omega
      unfold splice E
      rw [pre,post]
      simp only [List.append_assoc,S,r,T]
    · intro t m
      rcases List.mem_append.mp m with front|tail
      · rcases List.mem_append.mp front with first|middle
        · exact hs t (List.mem_of_mem_take first)
        · exact .high (compBlock_high high _ (by omega) S hh t middle)
      · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp tail
        exact later_NodeHigh (hs q (List.mem_of_mem_drop mq)) _ _ (by omega)

theorem nodeHigh_normalizes {P Q : Pat} (v : Valid P) (s : NodeHighPat P) (p : Normalizes P Q) :
    NodeHighPat Q := by
  induction p with
  | refl=>exact s
  | @tail X Y pre step ih=>
    obtain ⟨D,e,ss⟩ := ih
    have vx := completes_valid pre v
    rw [e] at vx step
    exact nodeHigh_completion vx ss step

theorem nodeHigh_Eiter {P Q : Pat} (v : Valid P) (s : NodeHighPat P) {a : ℕ}
    (lo : 3 ≤ a) (hi : a ≤ P.length) (n : ℕ) (run : Eiter a n P=some Q) : NodeHighPat Q := by
  induction n generalizing P Q with
  | zero=>simp [Eiter] at run;subst Q;exact s
  | succ n ih=>
    rw [Eiter] at run
    cases e : Estep a P with
    | none=>simp [e] at run
    | some C=>
      have rest : Eiter a n C=some Q := by simpa [e] using run
      obtain ⟨cv,hc⟩ := Estep_preserves v (by omega) hi e
      obtain ⟨D,ep,sd⟩ := s
      subst P
      have vt := valid_snoc v (grow_row_valid (a:=a) (i:=(base++D).length+1) (by omega))
      have ht : High (grow a ((base++D).length+1)).1 := by
        intro x m
        change x ∈ [a,(base++D).length+1,(base++D).length+1+1] at m
        have h3 : 3≤(base++D).length+1 := by omega
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl <;> omega
      exact ih cv (nodeHigh_copied vt sd ht e) hc rest

theorem nodeHigh_step {P Q : Pat} (v : Valid P) (s : NodeHighPat P) (n : ℕ)
    (run : rawStep P n=some Q) : NodeHighPat Q := by
  obtain ⟨D,e,sd⟩ := s
  subst P
  have ne : D≠[] := by intro z;subst D;simp [show Raw.case base=.zero by decide,rawStep] at run
  obtain ⟨U,t,rfl⟩ := (nil_or_last D).resolve_left ne
  have vt : Valid (base++U++[t]) := by simpa [List.append_assoc] using v
  have vu : Valid (base++U) := vt.prefix (List.prefix_append ..) (List.prefix_append ..)
  have st := sd t (by simp)
  have su : NodeHighBody U := fun r m=>sd r (List.mem_append_left _ m)
  change rawStep (base++U++[t]) n=some Q at run
  cases cl : Raw.case (base++U++[t]) with
  | zero=>rw [rawStep,cl] at run;contradiction
  | del=>
    have eq := step_del cl run
    have q : Q=base++U := by simpa using eq
    exact ⟨U,q,su⟩
  | successor=>
    have eq := step_succ cl run
    have q : Q=base++U := by simpa using eq
    exact ⟨U,q,su⟩
  | M=>
    have hh := nodeHigh_Mtag vu st cl
    have e : M (base++U++[t])=some Q := by
      rw [rawStep,cl] at run
      change (if n=0 then M (base++U++[t]) else none)=some Q at run
      by_cases z : n=0
      · rwa [if_pos z] at run
      · rw [if_neg z] at run;contradiction
    change (copied (base++U++[t])).map canonical=some Q at e
    obtain ⟨C,cp,eq⟩ := Option.map_eq_some_iff.mp e
    exact eq ▸ nodeHigh_normalizes (copied_valid vt cp) (nodeHigh_copied vt su hh cp) (canonical_path C)
  | limit=>
    have ev : E (base++U++[t]) (n+1)=some Q := by rw [rawStep,cl] at run;exact run
    obtain ⟨Y,a,ep,lo,hi⟩ := limit_node vt cl
    have ed : Y=base++U := by
      have q := congrArg List.dropLast ep
      simpa [List.dropLast_concat] using q.symm
    subst Y
    have et : t=nodeRow a ((base++U).length+1) := by
      simpa using List.append_cancel_left ep
    subst t
    rw [E_append_tag] at ev
    change Eiter (fromEnd (nodeRow a ((base++U).length+1)).1 3) (n+1) (base++U)=some Q at ev
    have ap : fromEnd (nodeRow a ((base++U).length+1)).1 3=a := by simp [nodeRow,show a≠0 by omega,fromEnd]
    rw [ap] at ev
    exact nodeHigh_Eiter vu ⟨U,rfl,su⟩ lo hi _ ev

theorem nodeHigh_reaches {P Q : Pat} (v : Valid P) (s : NodeHighPat P) (r : Reaches P Q) :
    Valid Q ∧ NodeHighPat Q := by
  -- ReflTransGen is oriented from descendant to ancestor. Use its
  -- head induction so the recursive proof goes from the ancestor.
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl=>exact ⟨v,s⟩
  | @head X Y step rest ih=>
    obtain ⟨vy,sy⟩ := ih
    obtain ⟨n,e⟩ := step
    exact ⟨raw_call_valid vy e,nodeHigh_step vy sy n e⟩

theorem nodeHigh_cone {P : Pat} (v : Valid P) (s : NodeHighPat P) : PositiveCone P := by
  intro U t r cl
  obtain ⟨vu,⟨D,e,sd⟩⟩ := nodeHigh_reaches v s r
  have ne : D≠[] := by intro q;rw [q,List.append_nil] at e;rw [e] at cl;exact (by decide : Raw.case base≠.M) cl
  obtain ⟨R,q,rfl⟩ := (nil_or_last D).resolve_left ne
  have ve : U=base++R := by
    have x := congrArg List.dropLast e
    simpa [←List.append_assoc,List.dropLast_concat] using x
  have et : t=q := by
    subst U
    rw [←List.append_assoc] at e
    simpa using List.append_cancel_left e
  have st := sd q (by simp)
  subst q
  have vU : Valid U := by rw [ve] at vu ⊢;exact vu.prefix (List.prefix_append ..) (by rw [List.append_assoc];exact List.prefix_append ..)
  exact lt_of_lt_of_le (by decide : 0 < 3) (high_head (nodeHigh_Mtag vU st cl) (by have:=(rowAt_last vu).nontrivial;omega))

#print axioms nodeHigh_step
#print axioms nodeHigh_cone
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

/-- Recognizer for inert dummy rows, excluding the two compulsory base
rows by the own-address test. On valid rows, the test is exact. -/
def isJunk (r : Row×ℕ) : Bool :=
  decide (r.1.length=3 ∧ r.2=1 ∧ r.1.headD 0=0 ∧ 3 ≤ fromEnd r.1 2)
def keepRow (r : Row×ℕ) : Bool := !isJunk r
def NoJunk (P : Pat) : Prop := ∀r ∈ P,isJunk r=false

def eraseAddr (P : Pat) (x : ℕ) : ℕ :=
  if x=0 then 0 else ((P.take (x-1)).filter keepRow).length+1
def eraseJunk (P : Pat) : Pat :=
  (P.filter keepRow).map (mapRow (eraseAddr P))

theorem nodeHigh_noJunk {P : Pat} (s : NodeHighPat P) : NoJunk P := by
  obtain ⟨D,e,sd⟩ := s
  subst P
  intro r m
  rcases List.mem_append.mp m with b|d
  · simp [base] at b
    rcases b with rfl|rfl <;> decide
  · cases sd r d with
    | high hi=>
      by_cases ln : r.1.length=3
      · have pos : r.1.headD 0≠0 := by have q:=high_head hi (by omega);omega
        unfold isJunk
        rw [decide_eq_false_iff_not]
        intro ⟨_,_,ne,_⟩
        exact pos ne
      · simp [isJunk,ln]
    | root ln hi=>simp [isJunk,ln]
    | node ln hi=>simp [isJunk,ln]

theorem junkRow_test {j : ℕ} (lo : 3 ≤ j) : isJunk (junkRow j)=true := by
  simp [isJunk,junkRow,fromEnd,lo]

theorem isJunk_pad {f : ℕ → ℕ} (h : PadMap f) {j : ℕ} {r : Row×ℕ} (v : RowAt j r) :
    isJunk (padRow f j r)=isJunk r := by
  have nt := v.nontrivial
  have ln := pad_len (s:=r.1) (by omega) f j
  unfold isJunk
  simp only [padRow,ln]
  rw [pad_head (by omega),pad_fromEnd (by decide) (by omega),v.own]
  have e0 : f (r.1.headD 0)=0 ↔ r.1.headD 0=0 := by
    simpa only [padMap_zero h] using (h.1.injective.eq_iff (a:=r.1.headD 0) (b:=0))
  have e3 : 3 ≤ f j ↔ 3 ≤ j := by simpa only [padMap_three h] using (h.1.le_iff_le (a:=3) (b:=j))
  simp only [e0,e3]

theorem junkChunk_filter_empty {f : ℕ → ℕ} (h : PadMap f) {j : ℕ} (lo : 0 < j) :
    (junkChunk f j).filter keepRow=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro r m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  have bd := List.mem_range'.mp mx
  by_cases q : j ≤ 2
  · have e : j=1 ∨ j=2 := by omega
    rcases e with rfl|rfl
    · simp [padMap_one h,padMap_two h] at bd
    · simp [padMap_two h,padMap_three h] at bd
  · have q := h.1.monotone (show 3 ≤ j by omega)
    rw [padMap_three h] at q
    simp [keepRow,junkRow_test (by omega : 3 ≤ x)]

theorem liveChunk_filter {f : ℕ → ℕ} (h : PadMap f) {j : ℕ} (lo : 0 < j)
    {r : Row×ℕ} (v : RowAt j r) (nj : isJunk r=false) :
    (liveChunk f j r).filter keepRow=[padRow f j r] := by
  unfold liveChunk
  simp [keepRow,isJunk_pad h v,nj,junkChunk_filter_empty h lo]

theorem padFrom_filter_len {f : ℕ → ℕ} (h : PadMap f) {j : ℕ} (lo : 0 < j)
    {P : Pat} (v : RowsFrom j P) (nj : NoJunk P) :
    ((padFrom f j P).filter keepRow).length=P.length := by
  induction P generalizing j with
  | nil=>rfl
  | cons r R ih=>
    rw [padFrom,List.filter_append,List.length_append,liveChunk_filter h lo (rowsFrom_head v) (nj _ (by simp)),
      ih (by omega) (rowsFrom_tail v) (fun q m=>nj q (by simp [m]))]
    simp;omega

theorem eraseAddr_live {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) (nj : NoJunk P)
    {x : ℕ} (fit : x ≤ P.length+1) : eraseAddr (padFrom f 1 P) (f x)=x := by
  rcases Nat.eq_zero_or_pos x with rfl|pos
  · simp [eraseAddr,padMap_zero h]
  · have nz : f x≠0 := by have q:=h.1 pos;rw [padMap_zero h] at q;omega
    have d : (padFrom f 1 P).take (f x-1)=padFrom f 1 (P.take (x-1)) := by
      have e := padFrom_take h.1 1 P (show x-1 ≤ P.length by omega)
      simpa [padMap_one h,show 1+(x-1)=x by omega] using e
    have rows : RowsFrom 1 (P.take (x-1)) := by
      intro k kf
      rw [List.getElem_take]
      have q : k < P.length := by simp [List.length_take] at kf;omega
      simpa [Nat.add_comm] using v.rows k q
    unfold eraseAddr
    rw [if_neg nz,d,padFrom_filter_len h (by decide) rows (fun r m=>nj r (List.mem_of_mem_take m))]
    simp [List.length_take,show x-1 ≤ P.length by omega]
    omega

theorem padFrom_take_through {f : ℕ → ℕ} (h : PadMap f) {P : Pat} {j : ℕ}
    (fit : j < P.length) :
    (padFrom f 1 P).take (f (j+1))=padFrom f 1 (P.take j)++[padRow f (j+1) P[j]] := by
  have e := padFrom_append f 1 (P.take j) (P.drop j)
  rw [List.take_append_drop] at e
  have len : (padFrom f 1 (P.take j)).length=f (j+1)-1 := by
    rw [padFrom_len h.1,padMap_one h]
    simp [List.length_take,fit.le,Nat.add_comm]
  have pos : 0 < f (j+1) := by have q:=h.1.monotone (show 1 ≤ j+1 by omega);rw [padMap_one h] at q;omega
  rw [e,List.take_append,List.take_of_length_le (by omega : (padFrom f 1 (P.take j)).length ≤ f (j+1)),len,
    show f (j+1)-(f (j+1)-1)=1 by omega,show 1+(P.take j).length=j+1 by simp [List.length_take,fit.le,Nat.add_comm],
    drop_split_live fit]
  simp [padFrom,liveChunk]

theorem eraseAddr_next {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) (nj : NoJunk P)
    {j : ℕ} (fit : j < P.length) :
    eraseAddr (padFrom f 1 P) (f (j+1)+1)=j+2 := by
  have rows : RowsFrom 1 (P.take j) := by
    intro k kf
    rw [List.getElem_take]
    have q : k < P.length := by simp [List.length_take] at kf;omega
    simpa [Nat.add_comm] using v.rows k q
  unfold eraseAddr
  rw [if_neg (by omega),Nat.add_sub_cancel,padFrom_take_through h fit,List.filter_append,
    List.length_append,padFrom_filter_len h (by decide) rows (fun r m=>nj r (List.mem_of_mem_take m))]
  simp [List.length_take,fit.le,keepRow,isJunk_pad h (v.rows j fit),nj _ (List.getElem_mem fit)]

theorem erase_padRow {f d : ℕ → ℕ} {i : ℕ} {r : Row×ℕ} (v : RowAt i r)
    (a : ∀ x ≤ i,d (f x)=x) (b : d (f i+1)=i+1) :
    mapRow d (padRow f i r)=r := by
  have ne : r.1≠[] := by intro e;have:=v.nontrivial;simp [e] at this
  have e := v.next
  unfold fromEnd at e
  rw [←lastD_getD] at e
  have c : (r.1.dropLast.map f).map d=r.1.dropLast := by
    rw [List.map_map]
    calc
      _ = r.1.dropLast.map id := by
        apply List.map_congr_left
        intro x m
        exact a x (dropLast_le_own v m)
      _ = _ := List.map_id _
  change ((r.1.dropLast.map f++[f i+1]).map d,r.2)=r
  rw [List.map_append,c,List.map_cons,List.map_nil,b,←e,row_split ne]

theorem erase_padFrom_part {f d : ℕ → ℕ} (h : PadMap f) {j : ℕ} (lo : 0 < j)
    {P : Pat} (v : RowsFrom j P) (nj : NoJunk P)
    (a : ∀ x < j+P.length,d (f x)=x)
    (b : ∀ k < P.length,d (f (j+k)+1)=j+k+1) :
    ((padFrom f j P).filter keepRow).map (mapRow d)=P := by
  induction P generalizing j with
  | nil=>rfl
  | cons r R ih=>
    have rv := rowsFrom_head v
    rw [padFrom,List.filter_append,liveChunk_filter h lo rv (nj _ (by simp)),List.map_append,List.map_singleton,
      erase_padRow rv (fun x hx=>a x (by simp;omega)) (by simpa using b 0 (by simp))]
    rw [ih (by omega) (rowsFrom_tail v) (fun q m=>nj q (by simp [m]))
      (fun x hx=>a x (by simp at hx ⊢;omega)) (fun k kf=>by simpa [Nat.add_assoc,Nat.add_comm 1 k] using b (k+1) (by simp;omega))]
    rfl

/-- A raw, intrinsic eraser, with exact inversion on the whole padded
image of a valid compact tape containing no pre-existing junk. -/
theorem eraseJunk_padFrom {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) (nj : NoJunk P) :
    eraseJunk (padFrom f 1 P)=P := by
  unfold eraseJunk
  apply erase_padFrom_part h (by decide) (by intro k fit;simpa [Nat.add_comm] using v.rows k fit) nj
  · intro x hx
    exact eraseAddr_live h v nj (by omega)
  · intro k fit
    simpa [Nat.add_comm 1 k] using eraseAddr_next h v nj fit

theorem erase_padded_rank {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P)
    (nj : NoJunk P) (pc : PositiveCone P) (x : Ordinal.{0}) :
    HasRankRaw (padFrom f 1 P) x↔HasRankRaw (eraseJunk (padFrom f 1 P)) x := by
  rw [eraseJunk_padFrom h v nj,pad_rank_iff h v pc]

#print axioms eraseJunk_padFrom
#print axioms erase_padded_rank
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

/-- Exact obstruction to removing the positive-head hypothesis from
this copy simulation: any copied dummy row under a zero-headed tag
with positive cut is reactivated as a positive-headed row. This is
not a claim that its eventual rank must differ. -/
theorem zero_head_junk_reactivates {i j : ℕ} {t : Row×ℕ} (v : RowAt i t)
    (head : t.1.headD 0=0) (pos : 0 < cutLo t) (lo : cutLo t ≤ j) (hi : j < cutHi t) :
    ∃ a,0 < a ∧ remap t (junkRow j)=some ([a,i+j-cutLo t,i+j-cutLo t+1],1) := by
  have mem : 0 ∈ t.1 := by
    cases e : t.1 with
    | nil=>have q:=v.nontrivial;simp [e] at q
    | cons x L=>simp [e] at head;simp [e,head]
  let a := t.1.getD (t.1.idxOf 0+t.2) 0
  have ⟨fit,dst⟩ := middle_dst v mem pos
  have aa : 0 < a := by
    have nt := v.nontrivial
    have lpos : 0 < t.1.idxOf 0+t.2 := by have:=v.step_pos;omega
    have bound : t.1.idxOf 0+t.2 < t.1.length := by omega
    have first : t.1[0]'(by omega)=0 := by rw [head_getD,List.getD_eq_getElem _ _ (by omega)] at head;exact head
    have z := List.pairwise_iff_getElem.mp v.increasing 0 (t.1.idxOf 0+t.2) (by omega) bound lpos
    rw [first] at z
    rwa [show a=t.1[t.1.idxOf 0+t.2]'bound from List.getD_eq_getElem _ _ bound]
  have e : apEntry t.1 t.2 0=some a := by
    unfold apEntry
    rw [if_neg (by omega),if_neg (by rw [head];omega),if_pos (show 0 < fromEnd t.1 (t.2+2) from pos),if_pos mem]
  have c := ap_affine_at v lo (by omega : j ≤ cutHi t)
  have d := ap_affine_at v (by omega : cutLo t ≤ j+1) (by omega : j+1 ≤ cutHi t)
  refine ⟨a,aa,?_⟩
  unfold remap ap junkRow
  rw [if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);have:=v.step_fits;omega)]
  simp [optMap,e,c,d] <;> omega

#print axioms zero_head_junk_reactivates
end LogicUnity.CrossRepo.DotCrossRootMJunk

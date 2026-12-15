import LogicUnity.CrossRepo.AppNamedMove
import LogicUnity.CrossRepo.QiEvaluatorTotality

/-! Literal successor chunks. Rebase each copied suffix on the first
two stationary pins; the endpoint of the preceding chunk is exactly
the third pin of the next one. -/
namespace LogicUnity.CrossRepo.AppSuccessorChunks

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RawBLPWellFormed RawStableCopy RawTransientClosure AppMixedSuffix AppNamedMove

open QiEvaluator

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

def head : Pat := [([0,1,2],1)]

theorem copies_middle (a : ℕ) (B : Pat) (j N : ℕ) (hj : j<N) :
    copies a B N =
      copies a B j ++ B.map (mapRow (sh a (B.length*j))) ++
      (copies a B (N-j-1)).map (mapRow (sh a (B.length*(j+1)))) := by
  nth_rw 1 [show N = (j+1)+(N-j-1) by omega, copies_add]
  rw [copies_add a B j 1,copies_one]

theorem rows_unshift {θ : ℕ → α} {B : Pat} {w : List E.A} {a d : ℕ}
    (r : Rows E θ (B.map (mapRow (sh a d))) w) :
    Rows E (θ ∘ sh a d) B w := by
  induction B generalizing w with
  | nil => cases r; exact .nil
  | cons b bs ih =>
    cases r with
    | cons hr rest =>
      refine .cons ?_ (ih rest)
      simpa only [mapRow,List.map_map] using hr

/-- Extract the exact j-th prefix call from the unfolded successor.
The supplied word is distinguished by being the last word of this
actual suffix block, not a newly chosen representation of that row. -/
theorem chunk {B : Pat} {N j : ℕ} {θ : ℕ → α} {w : List E.A}
    (b : 0 < B.length) (hj : j<N)
    (valid : Valid (head++copies 2 B N)) (R : Rows E θ (head++copies 2 B N) w)
    (mono : StrictMono θ) :
    ∃ r t l : List E.A, ∃ g q : E.A,
      w = r++t++l ∧ r.length = 1+B.length*j ∧ t.length = B.length ∧
      t.getLast? = some q ∧
      (j+1=N → w.getLast? = some q) ∧
      StrictMono (θ ∘ sh 2 (B.length*j)) ∧
      Rows E (θ ∘ sh 2 (B.length*j)) (head++B) (g::t) ∧
      (θ ∘ sh 2 (B.length*j)) 0 = θ 0 ∧
      (θ ∘ sh 2 (B.length*j)) 1 = θ 1 ∧
      (θ ∘ sh 2 (B.length*j)) 2 = θ (2+B.length*j) ∧
      (θ ∘ sh 2 (B.length*j)) ((head++B).length+1) = θ (2+B.length*(j+1)) := by
  let A := head++copies 2 B j
  let D := B.map (mapRow (sh 2 (B.length*j)))
  let C := (copies 2 B (N-j-1)).map (mapRow (sh 2 (B.length*(j+1))))
  have form : head++copies 2 B N = (A++D)++C := by
    rw [copies_middle 2 B j N hj]
    simp [A,D,C,List.append_assoc]
  have W : Rows E θ ((A++D)++C) w := form ▸ R
  let u := w.take (A++D).length
  let r := u.take A.length
  let t := u.drop A.length
  let l := w.drop (A++D).length
  have S : Rows E θ (A++D) u := W.split.1
  have V : Rows E θ D t := S.split.2
  have split : w = r++t++l := by
    simp [u,r,t,l,List.take_append_drop]
  have hr : r.length = 1+B.length*j := by
    have k : A.length = r.length := S.split.1.length_eq
    rw [←k]; simp [A,head,copies_len,Nat.add_comm]
  have ht : t.length = B.length := by
    rw [←V.length_eq]; simp [D]
  obtain ⟨q,hq⟩ : ∃ q, t.getLast? = some q := by
    cases alt : t.getLast? with
    | none =>
      have z := List.getLast?_eq_none_iff.mp alt
      simp [z] at ht
      omega
    | some q => exact ⟨q,rfl⟩
  have ej : 2+B.length*j ≤ (head++copies 2 B N).length+1 := by
    have k := Nat.mul_le_mul_left B.length (Nat.le_of_lt hj)
    simp [head,copies_len]; omega
  obtain ⟨g,hg⟩ := rebase_first_row valid R mono (by omega) ej
  have endq : j+1=N → w.getLast? = some q := by
    intro endj
    have e : C = [] := by simp [C,← endj,copies]
    have h : C.length = l.length := W.split.2.length_eq
    have z : l=[] := List.length_eq_zero_iff.mp (by simpa [e] using h.symm)
    rw [split,z,List.append_nil,List.getLast?_append_of_ne_nil _ (by intro zz; simp [zz] at hq),hq]
  refine ⟨r,t,l,g,q,split,hr,ht,hq,endq,mono.comp (shift_mono ..),?_,?_,?_,?_,?_⟩
  · apply List.Forall₂.cons _ (rows_unshift V)
    simpa [head,Function.comp_def,sh] using hg
  · simp [sh]
  · simp [sh]
  · simp [sh]
  · change θ (sh 2 (B.length*j) ((head++B).length+1)) = _
    have e : (head++B).length+1 = 2+B.length := by simp [head]; omega
    rw [e,sh,if_neg (by omega),Nat.mul_succ]
    congr 1
    omega


private theorem capped_eq {x y : Capped E} (ht : x.top=y.top) (hw : x.word=y.word) :
    x=y := by
  cases x
  cases y
  simp_all

/-- Every block gives the original deleted pattern. Earlier blocks
drop the cap; the final block reuses the exact last word. -/
theorem capped_chunk {B : Pat} {N j : ℕ} {θ : ℕ → α} {w : List E.A} {Q : Capped E}
    (vB : Valid (head++B)) (b : 0 < B.length) (hj : j<N)
    (valid : Valid (head++copies 2 B N)) (R : Rows E θ (head++copies 2 B N) w)
    (mono : StrictMono θ) (top : Q.top = θ ((head++copies 2 B N).length+1))
    (last : w.getLast? = some Q.word) :
    ∃ (ψ : ℕ → α) (wo : List E.A) (child : Capped E),
      StrictMono ψ ∧ Rows E ψ (head++B) wo ∧ wo.getLast? = some child.word ∧
      child.top = ψ ((head++B).length+1) ∧
      ψ 0 = θ 0 ∧ ψ 1 = θ 1 ∧ ψ 2 = θ (2+B.length*j) ∧
      child.top = θ (2+B.length*(j+1)) ∧
      (Capped.Below child Q ∨ child = Q) := by
  obtain ⟨r,t,l,g,q,_,_,_,hq,endq,mp,Rp,eq0,eq1,eq2,eqend⟩ := chunk b hj valid R mono
  let ψ := θ ∘ sh 2 (B.length*j)
  have hl : (g::t).getLast? = some q := by
    change ([g]++t).getLast? = some q
    rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at hq),hq]
  let X : Capped E := ⟨ψ ((head++B).length+1),q,rows_last_crit_lt Rp vB mp hl⟩
  refine ⟨ψ,g::t,X,mp,Rp,hl,rfl,eq0,eq1,eq2,eqend,?_⟩
  have top' : Q.top = θ (2+B.length*N) := by
    rw [top]; congr 1; simp [head,copies_len]; omega
  have eqx : X.top = θ (2+B.length*(j+1)) := eqend
  by_cases e : j+1=N
  · have ew : q=Q.word := Option.some.inj ((endq e).symm.trans last)
    have et : X.top=Q.top := by rw [eqx,e,top']
    have ew' : X.word=Q.word := ew
    exact .inr (capped_eq et ew')
  · have ord : B.length*(j+1) < B.length*N := Nat.mul_lt_mul_of_pos_left (by omega) b
    exact .inl (.inl (by rw [eqx,top']; exact mono (by omega)))

/-- The actual raw successor tag fixes exactly this last row, including
its step parameter, and not only its length or its first three names. -/
theorem successor_shape {P : Pat} (v : Valid P) (tag : Raw.case P = .successor) :
    2 < P.length ∧ P=P.dropLast++[([0,1,2,P.length,P.length+1],2)] := by
  have size : 2<P.length := by
    have k := v.base_len
    by_contra h
    have e : P.length=2 := by omega
    simp [Raw.case,e] at tag
  have idx : P.length-1<P.length := by omega
  let r := P[P.length-1]
  have e : P.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem idx]
  have R : RowAt P.length r := by convert v.rows (P.length-1) idx using 1; omega
  have shape : r.1.take 3=[0,1,2] ∧ r.1.length=5 := by
    unfold Raw.case at tag
    rw [if_neg (by omega)] at tag
    split at tag
    · contradiction
    unfold kind at tag
    rw [if_neg (by omega),e] at tag
    change (if r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 then Case.limit
      else if r.1.take 3=[0,1,2] ∧ r.1.length=5 then Case.successor else Case.M)=Case.successor at tag
    split at tag
    · contradiction
    · split at tag
      · assumption
      · contradiction
  have whole : P=P.dropLast++[r] := (List.dropLast_append_getLast? r (by rw [e]; simp)).symm
  obtain ⟨s,l⟩ := r
  obtain ⟨tk,sl⟩ : s.take 3=[0,1,2] ∧ s.length=5 := shape
  have step : StepAllowed s.length l := R.step
  have el : l=2 := by unfold StepAllowed at step; omega
  have own : fromEnd s 2=P.length := R.own
  have next : fromEnd s 1=P.length+1 := R.next
  rcases s with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨x5,s⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at sl <;> try omega
  simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at tk
  obtain ⟨rfl,rfl,rfl⟩ := tk
  have o : x3=P.length := own
  have nx : x4=P.length+1 := next
  exact ⟨size,by simpa only [o,nx,el] using whole⟩


/-- Realize the complete literal successor unfolding, using the
actual last row of the original tape as the two-application gate. -/
theorem realize_successor_copies {P : Pat} {θ : ℕ → α} {w : List E.A}
    {m : ℕ} (v : Valid P) (tag : Raw.case P = .successor) (R : Rows E θ P w)
    (mono : StrictMono θ) (parent : Capped E)
    (pcap : parent.top = θ (P.length+1)) (pl : w.getLast? = some parent.word)
    (pos : 0<m) (lining : LinedC E (θ 0) m (θ 1) (θ 2)) :
    ∃ (B : Pat) (ψ : ℕ → α) (wo : List E.A) (bridge Q : Capped E),
      P.dropLast=head++B ∧ 0<B.length ∧ Valid (head++B) ∧
      Valid (head++copies 2 B (2^m)) ∧
      StrictMono ψ ∧ Rows E ψ (head++copies 2 B (2^m)) wo ∧
      wo.getLast? = some Q.word ∧ Q.top = ψ ((head++copies 2 B (2^m)).length+1) ∧
      Capped.Below Q bridge ∧ Capped.Below bridge parent ∧
      (∀ j≤2, ψ j = θ j) ∧ Q.top = parent.top := by
  obtain ⟨sz,pEq⟩ := successor_shape v tag
  let Y := P.dropLast
  have len : Y.length+1=P.length := by simp [Y,List.length_dropLast]; omega
  have vy : Valid Y := v.dropLast sz
  obtain ⟨T,tEq⟩ := vy.starts
  let B : Pat := [([0,1,2,3],1)]++T
  have hy : Y = head++B := by simpa [base,head,B] using tEq.symm
  have b : 0<B.length := by simp [B]
  let r : Row × ℕ := ([0,1,2,P.length,P.length+1],2)
  change P=Y++[r] at pEq
  have rr : P.getLast?=some r := by rw [pEq]; simp
  obtain ⟨s,rs,act⟩ := R.last pl
  have se : s=r := Option.some.inj (rs.symm.trans rr)
  subst s
  have act' : RowActs E parent.word (θ 0::θ 1::θ 2::θ P.length::[θ (P.length+1)]) 2 := act
  obtain ⟨⟨_,jcrit⟩,acts⟩ := act'
  have jc : E.act parent.word (θ 0) = θ (head.length+1) := acts 0 (by simp)
  have jx : E.act parent.word (θ 1) = θ ((head++B).length+1) := by
    rw [← hy,len]
    exact acts 1 (by simp)
  have jy : E.act parent.word (θ 2) = parent.top := by
    rw [pcap]; exact acts 2 (by simp)
  have RY : Rows E θ Y (w.take Y.length) := ((pEq ▸ R).split).1
  have RB : Rows E θ (head++B) (w.take Y.length) := hy ▸ RY
  obtain ⟨RH,RT⟩ := RB.split
  let t := (w.take Y.length).drop head.length
  have tne : t ≠ [] := by
    have e : B.length=t.length := RT.length_eq
    intro z; rw [z,List.length_nil] at e; omega
  obtain ⟨q,hq⟩ : ∃ q, t.getLast? = some q := by
    cases h : t.getLast? with
    | some q => exact ⟨q,rfl⟩
    | none => exact (tne (List.getLast?_eq_none_iff.mp h)).elim
  have vB : Valid (head++B) := hy ▸ vy
  obtain ⟨ψ,wo,k,mp,kept,RH',RT',vQ,cap,last,steps⟩ :=
    realize_copies RH RT vB mono hq jc jx lining
  change Rows E ψ (copies 2 B (2^m)) wo at RT'
  change Valid (head++copies 2 B (2^m)) at vQ
  rw [jy] at cap
  obtain ⟨l,pre,app,crit⟩ := steps pos
  let ws := (w.take Y.length).take head.length ++ wo
  have RQ : Rows E ψ (head++copies 2 B (2^m)) ws := RH'.append RT'
  have lk : ws.getLast? = some k := by
    dsimp [ws]
    rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at last),last]
  have cf : E.crit (E.app parent.word l) < parent.top := by
    rw [crit,pcap]
    exact mono (by change 2 < P.length+1; omega)
  have ck : E.crit k < parent.top := cap ▸ rows_last_crit_lt RQ vQ mp lk
  let mid : Capped E := ⟨parent.top,E.app parent.word l,cf⟩
  let Q : Capped E := ⟨parent.top,k,ck⟩
  refine ⟨B,ψ,ws,mid,Q,hy,b,vB,vQ,mp,RQ,lk,cap.symm,
    Or.inr ⟨rfl,pre,app⟩,Or.inr ⟨rfl,l,rfl⟩,?_,rfl⟩
  intro j hj
  apply kept
  rw [← hy,len]
  omega


/-- Chain literal successor blocks with the *previous output* as the
next positive input; a bound on only one input does not suffice. -/
theorem iterate_rel_lined {Run : ℕ → ℕ → Prop}
    (positive : ∀ {i j}, Run i j → 0<j) {N m : ℕ} {c a : α} {e : ℕ → α}
    (initial : LinedC E c m a (e 0))
    (run : ∀ i < N, ∀ x, LinedC E c x a (e i) → 0 < x →
      ∃ y, Run x y ∧ LinedC E c y a (e (i+1)))
    (hm : 0<m) :
    ∃ g : ℕ → ℕ, g 0=m ∧ (∀ i<N, Run (g i) (g (i+1))) ∧
      LinedC E c (g N) a (e N) := by
  have go : ∀ k≤N, ∃ g : ℕ → ℕ, g 0=m ∧
      (∀ i<k, Run (g i) (g (i+1))) ∧
      LinedC E c (g k) a (e k) ∧ 0 < g k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => m,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim,initial,hm⟩
    | succ k ih =>
      intro bd
      obtain ⟨g,h0,gStep,lg,gpos⟩ := ih (by omega)
      obtain ⟨out,co,lo⟩ := run k (by omega) (g k) lg gpos
      let f := fun j : ℕ => if j=k+1 then out else g j
      have untouched : ∀ j≤k, f j=g j := fun j hj => if_neg (by omega)
      have updated : f (k+1)=out := if_pos rfl
      refine ⟨f, (untouched 0 (by omega)).trans h0,?_,?_,?_⟩
      · intro i hi
        by_cases e : i=k
        · subst i
          rwa [untouched k le_rfl,updated]
        · rw [untouched i (by omega),untouched (i+1) (by omega)]
          exact gStep i (by omega)
      · simpa only [updated] using lo
      · simpa only [updated] using positive co
  obtain ⟨g,g0,gs,gl,_⟩ := go N le_rfl
  exact ⟨g,g0,gs,gl⟩

/-- Chain literal successor blocks with the *previous output* as the
next positive input; a bound on only one input does not suffice. -/
theorem iterate_lined {P : Pat} {N m : ℕ} {c a : α} {e : ℕ → α}
    (initial : LinedC E c m a (e 0))
    (run : ∀ i < N, ∀ x, LinedC E c x a (e i) → 0 < x →
      ∃ y, Computes P x y ∧ LinedC E c y a (e (i+1)))
    (hm : 0<m) :
    ∃ g : ℕ → ℕ, g 0=m ∧ (∀ i<N, Computes P (g i) (g (i+1))) ∧
      LinedC E c (g N) a (e N) :=
  iterate_rel_lined (fun hc => hc.positive.2) initial run hm

/-- The full numeric successor recursion follows from the semantic
induction hypothesis. Earlier chunks have smaller caps, and the last
chunk has exactly the twice-applied word of the unfolded tape. -/
theorem successor_trace {P : Pat} {Run : ℕ → ℕ → Prop}
    (positive : ∀ {i j}, Run i j → 0<j) {θ : ℕ → α} {ws : List E.A} {m : ℕ}
    (v : Valid P) (tag : Raw.case P = .successor) (R : Rows E θ P ws)
    (mono : StrictMono θ) (parent : Capped E)
    (pcap : parent.top = θ (P.length+1)) (pl : ws.getLast? = some parent.word)
    (pos : 0<m) (lining : LinedC E (θ 0) m (θ 1) (θ 2))
    (ih : ∀ (child : Capped E), Relation.TransGen Capped.Below child parent →
      ∀ (ψ : ℕ → α) (wo : List E.A), StrictMono ψ →
      Rows E ψ P.dropLast wo → wo.getLast? = some child.word →
      child.top = ψ (P.dropLast.length+1) →
      ∀ n, 0<n → LinedC E (ψ 0) n (ψ 1) (ψ 2) →
      ∃ u, Run n u ∧ LinedC E (ψ 0) u (ψ 1) child.top) :
    ∃ g : ℕ → ℕ, g 0=m ∧ (∀ i<2^m, Run (g i) (g (i+1))) ∧
      LinedC E (θ 0) (g (2^m)) (θ 1) parent.top := by
  obtain ⟨B,ψ,wo,mid,Q,split,b,vB,vQ,mp,RQ,lastQ,capQ,down,up,keep,top⟩ :=
    realize_successor_copies v tag R mono parent pcap pl pos lining
  let e := fun j : ℕ => ψ (2+B.length*j)
  have low0 := keep 0 (by decide)
  have low1 := keep 1 (by decide)
  have low2 := keep 2 (by decide)
  have first : e 0=θ 2 := by simpa [e] using low2
  have endcap : e (2^m)=parent.top := by
    rw [←top,capQ]
    simp [e,head,copies_len,Nat.add_comm]
    congr 1
    omega
  have go : ∀ i < 2^m, ∀ n, LinedC E (θ 0) n (θ 1) (e i) → 0<n →
      ∃ u, Run n u ∧ LinedC E (θ 0) u (θ 1) (e (i+1)) := by
    intro i hi n ln hn
    obtain ⟨χ,w,child,mc,RC,lastC,capC,c0,c1,c2,lastE,rel⟩ :=
      capped_chunk vB b hi vQ RQ mp capQ lastQ
    have baseRel : Relation.TransGen Capped.Below Q parent := (Relation.TransGen.single down).tail up
    have rel' : Relation.TransGen Capped.Below child parent := by
      rcases rel with lt|eq
      · exact (Relation.TransGen.single lt).trans baseRel
      · rwa [eq]
    obtain ⟨u,co,lc⟩ := ih child rel' χ w mc (split.symm ▸ RC) lastC
      (by simpa only [split] using capC) n hn
      (by simpa only [c0,c1,c2,low0,low1] using ln)
    exact ⟨u,co,by simpa only [c0,c1,low0,low1,lastE] using lc⟩
  obtain ⟨g,g0,gs,gl⟩ := iterate_rel_lined positive (N:=2^m) (first.symm ▸ lining) go pos
  exact ⟨g,g0,gs,endcap ▸ gl⟩

/-- The full numeric successor recursion follows from the semantic
induction hypothesis. Earlier chunks have smaller caps, and the last
chunk has exactly the twice-applied word of the unfolded tape. -/
theorem successor_computes {P : Pat} {θ : ℕ → α} {ws : List E.A} {m : ℕ}
    (v : Valid P) (tag : Raw.case P = .successor) (R : Rows E θ P ws)
    (mono : StrictMono θ) (parent : Capped E)
    (pcap : parent.top = θ (P.length+1)) (pl : ws.getLast? = some parent.word)
    (pos : 0<m) (lining : LinedC E (θ 0) m (θ 1) (θ 2))
    (ih : ∀ (child : Capped E), Relation.TransGen Capped.Below child parent →
      ∀ (ψ : ℕ → α) (wo : List E.A), StrictMono ψ →
      Rows E ψ P.dropLast wo → wo.getLast? = some child.word →
      child.top = ψ (P.dropLast.length+1) →
      ∀ n, 0<n → LinedC E (ψ 0) n (ψ 1) (ψ 2) →
      ∃ u, Computes P.dropLast n u ∧ LinedC E (ψ 0) u (ψ 1) child.top) :
    ∃ u, Computes P m u ∧ LinedC E (θ 0) u (θ 1) parent.top := by
  obtain ⟨g,g0,gs,gl⟩ :=
    successor_trace (fun hc => hc.positive.2) v tag R mono parent pcap pl pos lining ih
  exact ⟨g (2^m),.succ tag g g0 gs rfl,gl⟩

end LogicUnity.CrossRepo.AppSuccessorChunks

#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.copies_middle
#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.chunk

#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.capped_chunk
#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.successor_shape

#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.realize_successor_copies

#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.iterate_lined
#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.successor_computes

#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.iterate_rel_lined
#print axioms LogicUnity.CrossRepo.AppSuccessorChunks.successor_trace

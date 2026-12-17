import LogicUnity.CrossRepo.DotConeDonorStep

/-! The terminal request unwinds the stack created by the uniform
donor opening. The first actual E child then copies the last head. -/
namespace LogicUnity.CrossRepo.DotConeDonorRunout

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawStableCopy RawOrderedCopy RawFrozenSuffixCopy
open RawStableFrontier RawAncestrySignatures
open DotConeDonorStep
open scoped Ordinal
set_option maxRecDepth 2400

def reqR (p a i : ℕ) : Row×ℕ := ([p,p+1,p+2,a,i,i+1],3)

inductive Chain (P : Pat) : ℕ → List ℕ → Prop
  | zero : Chain P 0 []
  | next {p t : ℕ} {L : List ℕ} (lt : t+2 < p) (fits : p < P.length)
      (row : P.getD p ([],0)=copyR t (t+1) (t+2) p)
      (prior : Chain P t L) : Chain P p (t::L)

theorem Chain.append {P : Pat} {p : ℕ} {L : List ℕ} (C : Chain P p L) (D : Pat) :
    Chain (P++D) p L := by
  induction C with
  | zero => exact .zero
  | next h f row _ ih =>
    refine .next h (f.trans_le (by simp)) ?_ ih
    rw [List.getD_append _ _ _ _ f,row]

private theorem Chain.pos {P : Pat} {p : ℕ} {L : List ℕ}
    (C : Chain P p L) (H : L≠[]) : 3≤p := by
  cases C with
  | zero => contradiction
  | next h _ _ _ => omega

private theorem applyReq {t p a i : ℕ} (ht : t+2 < p)  :
    ap (copyR t (t+1) (t+2) p).1 (reqR p a i).1 3 = some (reqR t a i).1 := by
  simp [copyR,reqR,ap,apEntry,fromEnd,optMap,List.getD,List.idxOf,List.findIdx,List.findIdx.go,
    show ¬(p+2 < t) by omega, show ¬(p+2 ≤ t) by omega, show ¬(p<t) by omega,
    show t < p by omega,show t+1 < p by omega,ht,
    show p < p+1 by omega,show ¬(p+1 < p) by omega,show ¬(p+2 < p) by omega,
    show ¬(p+2 < p+1) by omega,
    show i+(p+1)-(p+1)=i by omega,
    show i+(p+2)-(p+1)=i+1 by omega]

private theorem applyUnit {t p : ℕ} (ht : t+2 < p) :
    ap (copyR t (t+1) (t+2) p).1 (unitR p (p+1) (p+2)).1 1 =
      some (reqR t (p+1) (p+2)).1 := by
  simp [copyR,reqR,unitR,ap,apEntry,fromEnd,optMap,List.getD,List.idxOf,List.findIdx,List.findIdx.go,
    show ¬(p+2 < t) by omega,show ¬(p+2 < t+1) by omega,show ¬(p+2 < t+2) by omega,
    show t < p by omega,show t+1 < p by omega,ht,
    show ¬(p+2 < p) by omega,show ¬(p+2 < p+1) by omega,
    show p+2+(p+1)-(p+1)=p+2 by omega,show p+2+(p+2)-(p+1)=p+2+1 by omega]

private theorem copiedAt {Q : Pat} {r s out : Row×ℕ} {p : ℕ} (hQ : 2 ≤ Q.length) (hp : p < Q.length)
    (hl : r.2+2≤r.1.length) (hlo : fromEnd r.1 (r.2+2)=p+1)
    (hhi : fromEnd r.1 (r.2+1)=p+2)
    (ha : ap s.1 r.1 r.2=some out.1) (step : out.2=s.2)
    (row : Q.getD p ([],0)=s) :
    copied (Q++[r])=some (Q++[out]) := by
  have st : ((Q++[r]).drop p).take 1=[s] := by
    have l : p<(Q++[r]).length := by simp;omega
    have eq := List.getD_append Q [r] ([],0) p hp
    rw [List.getD_eq_getElem _ _ l,row] at eq
    rw [List.drop_eq_getElem_cons l,eq]
    rfl
  rw [copied_concat (q:=Q) (by omega)]
  unfold copiedWith
  rw [if_neg (show ¬ (r.1.length<r.2+2 ∨ fromEnd r.1 (r.2+2)<1) by rw [hlo];omega),hlo,hhi,show p+1-1=p by omega,show p+2-(p+1)=1 by omega,st]
  simp [optMap,ha,←step]

private theorem m_local {Q : Pat} {r s : Row×ℕ} (S : Stable Q)
    (cp : copied (Q++[r])=some (Q++[s])) (hs : suitable s.1=false) :
    M (Q++[r])=some (Q++[s]) :=
  M_of_triv cp (by simpa only [List.append_nil] using stable_append_unsuitable S hs [])

private theorem tag_local {Q Q' : Pat} {r : Row×ℕ} (h : 2≤Q.length)
    (m : M (Q++[r])=some Q') (p : r.1.take 3≠[0,1,2]) : Raw.case (Q++[r])=.M := by
  have c : copied (Q++[r])≠none := by intro z;rw [M,z] at m;contradiction
  rw [Raw.case,if_neg (by simp;omega),if_neg c,kind_concat (by omega)]
  simp [p]

private theorem req_step {P : Pat} {p t a i : ℕ} {L : List ℕ}
    (C : Chain P p (t::L)) (S : Stable P)
    (h : 2≤P.length) :
    Raw.case (P++[reqR p a i])=.M ∧ M (P++[reqR p a i])=some (P++[reqR t a i]) := by
  cases C with
  | next ht fp H prior =>
    have cp := copiedAt (r:=reqR p a i) (s:=copyR t (t+1) (t+2) p) (out:=reqR t a i)
      h fp (by simp [reqR]) rfl rfl (applyReq ht) rfl H
    have m := m_local S cp (by simp [reqR,suitable])
    exact ⟨tag_local h m (by simp [reqR];omega),m⟩

private theorem unit_step {P : Pat} {p t : ℕ} {L : List ℕ}
    (C : Chain P p (t::L)) (S : Stable P) (h : 2≤P.length) :
    Raw.case (P++[unitR p (p+1) (p+2)])=.M ∧
      M (P++[unitR p (p+1) (p+2)])=some (P++[reqR t (p+1) (p+2)]) := by
  cases C with
  | next ht fp H prior =>
    have cp := copiedAt (r:=unitR p (p+1) (p+2)) (s:=copyR t (t+1) (t+2) p)
      (out:=reqR t (p+1) (p+2)) h fp (by simp [unitR]) rfl rfl (applyUnit ht) rfl H
    have m := m_local S cp (by simp [reqR,suitable])
    exact ⟨tag_local h m (by simp [unitR];omega),m⟩

private theorem req_runout {P : Pat} {p a i : ℕ} {L : List ℕ}
    (C : Chain P p L) (S : Stable P) (h : 2≤P.length) :
    moves L.length (P++[reqR p a i])=some (P++[reqR 0 a i]) := by
  induction C with
  | zero => rfl
  | @next p t L ht fp row prior ih =>
    have top := req_step (a:=a) (i:=i) (.next ht fp row prior) S h
    rw [List.length_cons,moves,if_pos top.1,top.2,Option.bind_some]
    exact ih

theorem opened_chain {P : Pat} {p n : ℕ} {L : List ℕ} (C : Chain P p L)
    (h : P.length+1=p+2) :
    ∃ Q r A, opened P p (p+1) (p+2) n=Q++[unitR r (r+1) (r+2)] ∧
      Chain Q r A ∧ A.length=L.length+n ∧ Q.length+1=r+2 ∧ r=p+n*(n+2) := by
  induction n generalizing P p L with
  | zero => exact ⟨P,p,L,rfl,C,by simp,h,by simp⟩
  | succ n ih =>
    let j := p+2+1+2*n
    let F := head P p (p+1) (p+2) n
    have hl : (closeR P p (p+1) (p+2) n).length=j := by
      simp only [closeR,List.length_append,List.length_singleton,inputLen h,j]
      omega
    have FL : F.length=j+1 := by simp only [F,head,List.length_append,List.length_singleton,hl]
    have ht : p+2 < j := by dsimp [j];omega
    have hpQ : j < F.length := by omega
    have row : F.getD j ([],0)=copyR p (p+1) (p+2) j := by
      dsimp only [F,head]
      rw [←hl]
      simp only [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero]
      rw [hl]
    have HF : Chain F p L := by
      have e := C.append ([unitR p (p+1) (p+2)]++donorPairs p (p+1) (p+2) (p+2+1) n++
          [markR p (p+1) (p+2) j,copyR p (p+1) (p+2) j])
      simpa only [F,head,closeR,input,List.append_assoc,List.cons_append,List.nil_append] using e
    have C' : Chain F j (p::L) := .next ht hpQ row HF
    have hF : F.length+1=j+2 := by omega
    obtain ⟨Q,r,A,eq,D,l,h',rl⟩ := ih C' hF
    refine ⟨Q,r,A,eq,D,by simp only [List.length_cons] at l;omega,h',?_⟩
    rw [rl]
    dsimp [j]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem moves_add (n m : ℕ) (P : Pat) :
    moves (n+m) P=(moves n P).bind (moves m) := by
  induction n generalizing P with
  | zero => simp [moves]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega,moves,moves]
    split_ifs
    · rw [Option.bind_assoc]
      congr 1
      funext x
      exact ih x
    · rfl

private theorem moves_valid_local {k : ℕ} {P Q : Pat}
    (v : Valid P) (m : moves k P=some Q) : Valid Q := by
  induction k generalizing P with
  | zero =>
    have e : P=Q := Option.some.inj m
    exact e ▸ v
  | succ k ih =>
    rw [moves] at m
    split_ifs at m with C
    cases e : M P with
    | none => simp [e] at m
    | some X => exact ih (M_valid v e) (by simpa [e] using m)

/-- The first ordinary limit is reached uniformly at exactly the end
of the copy-head stack, with the complete quadratic archive retained. -/
theorem compact_runout (n : ℕ) :
    ∃ (Q : Pat) (t : ℕ), let r := 3+n*(n+2)
      Q.length=r+1 ∧ Q.getD r ([],0)=copyR t (t+1) (t+2) r ∧ t+2<r ∧
      moves (3*n+1) (BOGainLimit.compact n)=some (Q++[nodeRow (r+1) (r+2)]) ∧
      Valid (Q++[nodeRow (r+1) (r+2)]) ∧
      Raw.case (Q++[nodeRow (r+1) (r+2)])=.limit := by
  have chain : Chain stem 3 [0] := .next (by decide) (by decide) (by decide) .zero
  obtain ⟨Q,r,A,eq,C,l,h,rl⟩ := opened_chain (n:=n) chain (by decide)
  have run := opened_moves (P:=stem) (p:=3) (q:=4) (c:=5) (n:=n)
    (by decide) (by decide) (by decide) (by decide)
  rw [←compact_eq_input] at run
  obtain ⟨m,V,S⟩ := run (BOGainLimit.compact_valid n) (BOGainLimit.compact_stable n)
  rw [eq] at m V S
  have baseQ : base <+: Q := by
    have B : base.length≤Q.length := by simp [base];omega
    apply List.prefix_iff_eq_take.mpr
    rw [←List.take_append_of_le_length (l₂:=[unitR r (r+1) (r+2)]) B]
    exact List.prefix_iff_eq_take.mp V.starts
  have v : Valid Q := V.prefix baseQ (List.prefix_append ..)
  have stable : Stable Q := stable_prefix V S (List.prefix_append ..)
  have nonempty : A≠[] := by intro e; simp [e] at l;omega
  cases C with
  | zero => contradiction
  | @next r t L ht fp row prior =>
    have sl : 2≤Q.length := by omega
    obtain ⟨mode,one⟩ := unit_step (.next ht fp row prior) stable sl
    have final := req_runout (a:=r+1) (i:=r+2) prior stable sl
    have Z : reqR 0 (r+1) (r+2)=nodeRow (r+1) (r+2) := by simp [reqR,nodeRow]
    have lm : L.length=n := by simp only [List.length_cons,List.length_nil] at l;omega
    have rem : moves (n+1) (Q++[unitR r (r+1) (r+2)])=some (Q++[nodeRow (r+1) (r+2)]) := by
      rw [moves,if_pos mode,one,Option.bind_some,←lm,final,Z]
    have mv : moves (3*n+1) (BOGainLimit.compact n)=some (Q++[nodeRow (r+1) (r+2)]) := by
      rw [show 3*n+1=2*n+(n+1) by omega,moves_add,m,Option.bind_some,rem]
    have vv := moves_valid_local (BOGainLimit.compact_valid n) mv
    have limit : Raw.case (Q++[nodeRow (r+1) (r+2)])=.limit := by
      obtain ⟨X,hX⟩ := v.starts
      rw [←hX,case_node]
      simp
    refine ⟨Q,t,?_⟩
    dsimp only
    rw [←rl]
    exact ⟨by omega,row,ht,mv,vv,limit⟩


/-- The first E copies only this consecutive run of heads. Their
lexical addresses are frozen; only the running source and next move. -/
def flat (t r N : ℕ) : Pat :=
  (List.range N).map (fun s => ([t,t+1,t+2,r,r+1+s,r+2+s],3))

@[simp] theorem flat_length (t r N : ℕ) : (flat t r N).length=N := by
  simp [flat]

private theorem flat_double {t r N : ℕ} (tr : t+2<r) :
    flat t r N ++ (flat t r N).map (mapRow (sh (r+1) N)) = flat t r (N+N) := by
  unfold flat
  rw [List.range_add,List.map_append,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  dsimp [Function.comp_def,mapRow]
  simp [sh,show t<r+1 by omega,show t+1<r+1 by omega,
    show t+2<r+1 by omega,show r<r+1 by omega,
    show ¬(r+1+s<r+1) by omega,show ¬(r+2+s<r+1) by omega]
  omega

private theorem estep_flat {P : Pat} {t r N : ℕ} (hP : P.length=r) (tr : t+2<r)
    (hn : 0<N) (v : Valid (P++flat t r N)) :
    Estep (r+1) (P++flat t r N)=some (P++flat t r (N+N)) ∧
    Valid (P++flat t r (N+N)) := by
  have le : r+1≤(P++flat t r N).length := by simp [hP];omega
  have e := affine_Estep v (show 0<r+1 by omega) le
  dsimp only at e
  have drop : (P++flat t r N).drop (r+1-1)=flat t r N := by
    simp [←hP]
  rw [drop,flat_length,List.append_assoc,flat_double tr] at e
  obtain ⟨Q,h,vQ,_⟩ := estep_total v (show 0<r+1 by omega) le
  rw [e] at h
  exact ⟨e,(Option.some.inj h).symm ▸ vQ⟩

private theorem eiter_flat {P : Pat} {t r N : ℕ} (hP : P.length=r) (tr : t+2<r) :
    ∀ m, 0<N → Valid (P++flat t r N) →
      Eiter (r+1) m (P++flat t r N)=some (P++flat t r (N*2^m)) := by
  intro m
  induction m generalizing N with
  | zero => simp [Eiter]
  | succ m ih =>
    intro hn v
    obtain ⟨e,v'⟩ := estep_flat hP tr hn v
    rw [Eiter,e]
    simp only [Option.bind_some]
    rw [ih (by omega) v',pow_succ,Nat.mul_comm (2^m) 2,←Nat.mul_assoc,Nat.mul_two]

/-- Every parameter of the genuine first limit has an exact copy-only
run formula. This is not a claim about the calls from those children. -/
theorem compact_firstE (n : ℕ) :
    ∃ (P : Pat) (t : ℕ), let r := 3+n*(n+2)
      P.length=r ∧ t+2<r ∧
      moves (3*n+1) (BOGainLimit.compact n)=
        some (P++flat t r 1++[nodeRow (r+1) (r+2)]) ∧
      Raw.case (P++flat t r 1++[nodeRow (r+1) (r+2)])=.limit ∧
      ∀ m, E (P++flat t r 1++[nodeRow (r+1) (r+2)]) m =
        some (P++flat t r (2^m)) := by
  obtain ⟨Q,t,hQ,row,tr,mv,v,mode⟩ := compact_runout n
  let r := 3+n*(n+2)
  change Q.length=r+1 at hQ
  have lr : r<Q.length := by omega
  let P := Q.take r
  have hP : P.length=r := by simp [P,Nat.min_eq_left (by omega : r≤Q.length)]
  have row' := row
  rw [List.getD_eq_getElem _ _ lr] at row'
  have split : Q=P++flat t r 1 := by
    rw [←List.take_append_drop r Q,List.drop_eq_getElem_cons lr,row']
    have zero : (Q.drop (r+1)).length=0 := by simp [hQ]
    rw [List.length_eq_zero_iff.mp zero]
    simp [P,flat,copyR,r]
  rw [split] at mv v mode
  refine ⟨P,t,hP,tr,mv,mode,?_⟩
  intro m
  have baseP : base<+:P++flat t r 1 := by
    apply List.prefix_iff_eq_take.mpr
    rw [←List.take_append_of_le_length (l₂:=[nodeRow (r+1) (r+2)])
      (by simp [base,hP,r];omega : base.length≤(P++flat t r 1).length)]
    exact List.prefix_iff_eq_take.mp v.starts
  have VQ := v.prefix baseP (List.prefix_append ..)
  have H := eiter_flat hP tr m (N:=1) (by decide) VQ
  rw [show nodeRow (r+1) (r+2)=(([0,1,2,r+1,r+2,r+3]:Row),3) by simp [nodeRow]]
  rw [E_concat]
  change Eiter (r+1) m (P++flat t r 1) = _
  simpa only [Nat.one_mul] using H

/-- Direct reduction of every compact-floor rank to one dyadic family
on a fixed archive. The first-limit child ranks are not supplied here. -/
theorem compact_gain_of_children {n k : ℕ} {Q : Pat}
    (f : ℕ → Ordinal.{0}) (child : ℕ → Pat)
    (mv : moves k (BOGainLimit.compact (n+1)) = some Q)
    (tag : Raw.case Q=.limit)
    (e : ∀ m, E Q (m+1)=some (child m))
    (ranks : ∀ m, HasRankRaw (child m) (f m)) :
    (⨆ m, f m)=BOCutSeries.gain (n+1) := by
  exact hasRankRaw_unique (rank_of_moves mv (.lim f child tag e ranks))
    (BOGainLimit.compact_rank n)

#print axioms compact_runout
#print axioms compact_firstE
#print axioms compact_gain_of_children
end LogicUnity.CrossRepo.DotConeDonorRunout

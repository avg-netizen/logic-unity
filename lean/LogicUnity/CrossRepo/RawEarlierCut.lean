import LogicUnity.CrossRepo.RawReplicaSweep

/-! On a path between two limit openings with only
terminal drops in between, the new source either lies
strictly before the old cut, or lies in its own replica
and the opened width strictly decreases. -/
namespace LogicUnity.CrossRepo.RawEarlierCut

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawLinearExpansion RawReplicaSweep
open LogicUnity.CrossRepo.RawCallOrder RawNoCycles RawInfiniteDichotomy

def source (P : Pat) : ℕ := fromEnd (P.getLastD ([],0)).1 3

def span (P : Pat) : ℕ := P.length-source P

theorem source_node {A : Pat} {a n : ℕ} (apos : 3≤ a) :
    source (A++[nodeRow a n])=a := by
  simp [source,nodeRow,show a≠0 by omega,fromEnd]

theorem limit_source {P : Pat} (v : Valid P) (lim : case P=.limit) :
    3≤ source P ∧ source P≤ P.dropLast.length ∧
      P=P.dropLast++[nodeRow (source P) P.length] := by
  obtain ⟨a,pos,cap,form⟩ := limit_row_form v lim
  have eq : source P=a := congrArg source form |>.trans (source_node pos)
  rw [eq]
  exact ⟨pos,cap,form⟩

theorem source_entry {P : Pat} (v : Valid P) (lim : case P=.limit) :
    source P∈(P.getLastD ([],0)).1 := by
  obtain ⟨lo,hi,shape⟩ := limit_source v lim
  have last : P.getLastD ([],0)=nodeRow (source P) P.length := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : Pat=>L.getLastD ([],0)) shape
  rw [last]
  simp [nodeRow,show source P≠0 by omega]

theorem suffix_cell {a j : ℕ} (fits : a≤ j) (B : Pat)
    (pos : 0< B.length) (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length)
    {r : Row×ℕ} (row : r∈(suffixLayout a B pos bd).atRow j) {x : ℕ} (mem : x∈r.1) :
    x< a ∨ j≤ x := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp row
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  unfold sh
  split <;> omega

theorem cut_or_shorter {U B R : Pat} {a : ℕ} (atU : U.length+1=a)
    (pos : 0< B.length) (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length)
    (valid : Valid R) (lim : case R=.limit)
    (copies : ℕ) (keep : R<+:U++(suffixLayout a B pos bd).blocks a copies) :
    source R< a ∨ span R< B.length := by
  let A := suffixLayout a B pos bd
  have lenA : ∀ k : ℕ,(A.blocks a k).length=B.length*k :=
    A.blocks_len (show A.floor≤ a from le_rfl)
  obtain ⟨lo,hi,_⟩ := limit_source valid lim
  have RLen := valid.base_len
  induction copies with
  | zero =>
    left
    have small := keep.length_le
    simp only [Layout.blocks,List.append_nil] at small
    have prior : R.dropLast.length=R.length-1 := List.length_dropLast
    omega
  | succ k ih =>
    let V := U++A.blocks a k
    let j := a+B.length*k
    have vLen : V.length+1=j := by simp only [V,j,List.length_append,lenA]; omega
    have rowLen : (A.atRow j).length=B.length := A.len j (by dsimp [j,A,suffixLayout]; omega)
    have shape : U++A.blocks a (k+1)=V++A.atRow j := by
      simp only [V,Layout.blocks,List.append_assoc,j,A,suffixLayout]
    change R<+:U++A.blocks a (k+1) at keep
    rw [shape] at keep
    by_cases before : R.length≤ V.length
    · exact ih (List.prefix_of_prefix_length_le keep (List.prefix_append ..) before)
    · have atEnd : R.length-1< R.length := by omega
      have allLen := keep.length_le
      simp only [List.length_append,rowLen] at allLen
      have wide : R.length-1<(V++A.atRow j).length := atEnd.trans_le keep.length_le
      have tail : R.getLastD ([],0)∈A.atRow j := by
        have eq : R[R.length-1]=(V++A.atRow j)[R.length-1] := keep.getElem atEnd
        have selected : (V++A.atRow j)[R.length-1]∈A.atRow j := by
          rw [List.getElem_append_right (by omega : V.length≤ R.length-1)]
          exact List.getElem_mem _
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem atEnd,
          Option.getD_some,eq]
        exact selected
      obtain h|h := suffix_cell (show a≤ j by dsimp [j]; omega) B pos bd tail (source_entry valid lim)
      · exact .inl h
      · right
        unfold span
        omega

theorem consecutive_limits {P Q R : Pat} {m : ℕ} (v : Valid P) (lim : case P=.limit)
    (moved : E P m=some Q) (keep : R<+:Q) (rv : Valid R) (next : case R=.limit) :
    source R< source P ∨ span R< span P := by
  obtain ⟨lo,hi,form⟩ := limit_source v lim
  let a := source P
  let U := P.dropLast.take (a-1)
  let B := P.dropLast.drop (a-1)
  have split : U++B=P.dropLast := List.take_append_drop ..
  have hU : U.length+1=a := by
    simp only [U,List.length_take,Nat.min_eq_left (show a-1≤ P.dropLast.length by dsimp [a]; omega)]
    have h : 3≤ a := lo
    omega
  have prior : P.dropLast.length=P.length-1 := List.length_dropLast
  have len : B.length=span P := by simp only [B,List.length_drop,span]; dsimp [a]; omega
  have nz : 0< B.length := by simp only [B,List.length_drop]; dsimp [a]; omega
  have vd : Valid P.dropLast := v.dropLast (by omega)
  have bound := valid_suffix_bounds vd split.symm hU
  have ex := E_suffix hU lo nz bound P.length m
  rw [split,←form,moved] at ex
  have eq := Option.some.inj ex
  have h := cut_or_shorter hU nz bound rv next (2^m) (eq ▸ keep)
  simpa only [a,len] using h

def LimitRun (w : ℕ→Pat) : Prop :=
  ∀ n,Valid (w n) ∧ case (w n)=.limit ∧
    ∃ Q m,E (w n) (m+1)=some Q ∧ w (n+1)<+:Q

theorem earlier_cuts_recur {w : ℕ→Pat} (h : LimitRun w) :
    ∀ N,∃ n,N≤ n ∧ source (w (n+1))< source (w n) := by
  intro N
  by_contra no
  push Not at no
  have shrink (n : ℕ) (past : N≤ n) : span (w (n+1))< span (w n) := by
    obtain ⟨v,lim,Q,m,e,keep⟩ := h n
    obtain ⟨v',next,_⟩ := h (n+1)
    exact (consecutive_limits v lim e keep v' next).resolve_left (not_lt.mpr (no n past))
  have down (k : ℕ) : span (w (N+k))+k≤ span (w N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := shrink (N+k) (by omega)
      rw [show N+k+1=N+(k+1) by omega] at a
      omega
  have bad := down (span (w N)+1)
  omega

theorem terminal_drop {P Q : Pat} (go : StepR rawStep Q P) (noM : case P≠.M)
    (noE : case P≠.limit) : Q<+:P := by
  obtain ⟨m,e⟩ := go
  match k : case P with
  | .zero => simp [rawStep,k] at e
  | .M => exact (noM k).elim
  | .limit => exact (noE k).elim
  | .del | .successor =>
    have eq : P.dropLast=Q := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,k] using e).2
    exact eq ▸ List.dropLast_prefix P

theorem drops_between (w : ℕ→Pat) (go : ∀ n,StepR rawStep (w (n+1)) (w n))
    (noM : ∀ n,case (w n)≠.M) {u v : ℕ} (le : u≤ v)
    (noE : ∀ k,u≤ k→k< v→case (w k)≠.limit) :
    w v<+:w u := by
  induction le with
  | refl => exact List.prefix_rfl
  | @step v prev ih =>
    exact (terminal_drop (go v) (noM v) (noE v prev (Nat.lt_succ_self _))).trans
      (ih (fun k lo hi=>noE k lo (hi.trans (Nat.lt_succ_self _))))

theorem limit_openings (w : ℕ→Pat) (valid : ∀ n,Valid (w n))
    (go : ∀ n,StepR rawStep (w (n+1)) (w n)) (noM : ∀ n,case (w n)≠.M) :
    ∃ t : ℕ→ℕ,StrictMono t ∧ LimitRun (w ∘ t) := by
  classical
  have tail (N : ℕ) : ∃ n,N≤ n ∧ case (w n)=.limit := by
    by_contra no
    push Not at no
    obtain ⟨F,wide⟩ := every_infinite_path_grows w valid go (w N).length
    let K := max F N
    have short := (drops_between w go noM (show N≤ K from le_max_right ..)
      (fun k lo _ n=>no k lo n)).length_le
    exact not_lt_of_ge short (wide K (le_max_left ..))
  let pick (N : ℕ) := Nat.find (tail N)
  let t : ℕ→ℕ := Nat.rec (pick 0) (fun _ v=>pick (v+1))
  have open_spec (N : ℕ) : N≤ pick N ∧ case (w (pick N))=.limit := Nat.find_spec (tail N)
  have more (n : ℕ) : t n+1≤ t (n+1) := (open_spec (t n+1)).1
  have limitAt (n : ℕ) : case (w (t n))=.limit := by
    cases n with
    | zero => exact (open_spec 0).2
    | succ n => exact (open_spec (t n+1)).2
  refine ⟨t,strictMono_nat_of_lt_succ more,?_⟩
  intro n
  have noMiddle (k : ℕ) (low : t n+1≤ k) (high : k< t (n+1)) : case (w k)≠.limit := by
    intro lim
    have min := Nat.find_min' (tail (t n+1)) (m:=k) ⟨low,lim⟩
    exact not_lt_of_ge min high
  obtain ⟨m,e⟩ := go (t n)
  exact ⟨valid (t n),limitAt n,w (t n+1),m,
    by simpa [rawStep,limitAt n] using e,
    drops_between w go noM (more n) noMiddle⟩

theorem earlier_source_or_many_M (w : ℕ→Pat) (valid : ∀ n,Valid (w n))
    (go : ∀ n,StepR rawStep (w (n+1)) (w n)) :
    (∀ N,∃ n,N≤ n ∧ case (w n)=.M) ∨
    ∃ t : ℕ→ℕ,StrictMono t ∧ LimitRun (w ∘ t) ∧
      ∀ N,∃ n,N≤ n ∧ source (w (t (n+1)))< source (w (t n)) := by
  classical
  by_cases m : ∀ N,∃ n,N≤ n ∧ case (w n)=.M
  · exact .inl m
  · push Not at m
    obtain ⟨N,no⟩ := m
    let u (n : ℕ) := w (N+n)
    have uv (n : ℕ) : Valid (u n) := valid _
    have us (n : ℕ) : StepR rawStep (u (n+1)) (u n) := by simpa only [u,Nat.add_assoc] using go (N+n)
    obtain ⟨t,inc,run⟩ := limit_openings u uv us (fun n=>no (N+n) (Nat.le_add_right ..))
    let indices (n : ℕ) := N+t n
    exact .inr ⟨indices,(fun i j ij=>by have e := inc ij; dsimp [indices]; omega),run,earlier_cuts_recur run⟩


end LogicUnity.CrossRepo.RawEarlierCut

#print axioms LogicUnity.CrossRepo.RawEarlierCut.consecutive_limits
#print axioms LogicUnity.CrossRepo.RawEarlierCut.earlier_cuts_recur

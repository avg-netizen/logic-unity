import LogicUnity.CrossRepo.RawCompletionRankShift
import LogicUnity.CrossRepo.RawCompletionPrefix

/-! A repeated genuinely awake high row over one fixed context.
The descending sweep has an explicit two-face result per row.
The addresses are native; there are no spacer rows. -/
namespace LogicUnity.CrossRepo.RawCompletionStripFamily

open LogicUnity.TrackA LogicUnity.TrackA.Raw Ordinal
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawCompletionPrefix
open RawCompletionLocality RawAncestrySignatures
open LogicUnity.CrossRepo.RawNormalizationReduction RawStableSweep RawCompletionNormal
open LogicUnity.CrossRepo.RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA2

def context : Pat := RawCompletionRankShift.uncompleted.dropLast

def awake (i : ℕ) : Row × ℕ := ([3,4,9,i,i+1],2)
def evenFace (i : ℕ) : Row × ℕ := ([3,4,6,9,i,i+1],3)
def oddFace (i : ℕ) : Row × ℕ := ([3,4,6,9,i,i+1,i+2],3)

def openStrip (i : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => openStrip i n ++ [awake (i+n)]

def faces (i : ℕ) : Pat := [evenFace i,oddFace i]

def closedStrip (i : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => closedStrip i n ++ faces (i+2*n)

def opened (n : ℕ) : Pat := context ++ openStrip 10 n
def closed (n : ℕ) : Pat := context ++ closedStrip 10 n

private theorem lenOpen (i n : ℕ) : (openStrip i n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [openStrip,ih]

private theorem lenClosed (i n : ℕ) : (closedStrip i n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [closedStrip,faces,ih,Nat.mul_succ]

private theorem faces_get (i : ℕ) : faces i = [evenFace i,oddFace i] := rfl
private theorem ctx_len : context.length=9 := by decide
private theorem ctx_valid : Valid context := valid_iff_syntax.mpr (by decide)
private theorem ctx_prev : predecessor context 9 = 6 := by decide
private theorem ctx_inserted : inserted context 4 9=[6] := by decide

private theorem opened_snoc (n : ℕ) : opened (n+1)=opened n++[awake (10+n)] := by
  simp [opened,openStrip,List.append_assoc]

private theorem opened_len (n : ℕ) : (opened n).length=9+n := by
  simp [opened,ctx_len,lenOpen]

private theorem opened_valid (n : ℕ) : Valid (opened n) := by
  induction n with
  | zero => exact ctx_valid
  | succ n ih =>
    rw [opened_snoc]
    refine ⟨ih.starts.trans (List.prefix_append ..),?_⟩
    intro k hk
    by_cases small : k<(opened n).length
    · rw [List.getElem_append_left small]
      exact ih.rows k small
    · have e : k=(opened n).length := by simp at hk; omega
      subst k
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      rw [opened_len]
      refine ⟨?_,by simp [awake],?_,?_,by simp [awake,StepAllowed]⟩
      · simp [awake,Increasing]; omega
      · simp [awake,fromEnd]; omega
      · simp [awake,fromEnd]; omega

private theorem bump_faces {j i : ℕ} (above : j < i) (small : 9 ≤ j) :
    (faces i).map (laterRow j 1)=faces (i+1) := by
  simp [faces,evenFace,oddFace,laterRow,bump] <;> omega

private theorem bump_closed {j i : ℕ} (above : j < i) (small : 9 ≤ j) (n : ℕ) :
    (closedStrip i n).map (laterRow j 1)=closedStrip (i+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [closedStrip,List.map_append,ih,bump_faces (show j < i+2*n by omega) small,closedStrip]
    rw [show i+2*n+1=i+1+2*n by omega]

private theorem closed_cons (i n : ℕ) :
    closedStrip i (n+1)=faces i++closedStrip (i+2) n := by
  induction n with
  | zero => simp [closedStrip]
  | succ n ih =>
    rw [closedStrip,ih,closedStrip,←List.append_assoc]
    rw [show i+2*(n+1)=i+2+2*n by omega]

private theorem selected (n : ℕ) :
    (opened (n+1))[9+n]'(by rw [opened_len]; omega)=awake (10+n) := by
  have e := opened_snoc n
  have len := opened_len n
  simp only [e,List.getElem_append_right (by omega : (opened n).length≤9+n),len,Nat.sub_self]
  rfl

private theorem complete_last (n : ℕ) :
    fullcomp (opened (n+1)) (10+n)=opened n++faces (10+n) := by
  have idx : 9+n<(opened (n+1)).length := by rw [opened_len]; omega
  have lookup : (opened (n+1))[10+n-1]?=some (awake (10+n)) := by
    have e : 10+n-1=9+n := by omega
    rw [e,List.getElem?_eq_getElem idx,selected]
  have t : inserted (opened (n+1)) 4 9=[6] := by
    rw [← ctx_inserted]
    exact (inserted_prefix ctx_valid (List.prefix_append ..) (by decide)).symm
  unfold fullcomp
  rw [lookup]
  change comp (opened (n+1)) (10+n) (inserted (opened (n+1)) 4 9)=_
  rw [t]
  have i : 10+n=9+n+1 := by omega
  have atI : (opened (n+1))[9+n]?=some (awake (10+n)) := by
    rw [List.getElem?_eq_getElem idx,selected]
  have eq := splice_relation (9+n) atI (T := [6]) (by simp)
  calc
    comp (opened (n+1)) (10+n) [6] =
        splice (opened (n+1)) (9+n) (awake (10+n)) [6] := by
      simpa only [← i,show ([6]:Row).insertionSort (·≤·)=[6] from rfl] using eq
    _ = opened n++faces (10+n) := by
      have take : (opened (n+1)).take (9+n)=opened n := by
        rw [opened_snoc,← opened_len,List.take_left]
      have drop : (opened (n+1)).drop (9+n+1)=[] := by
        rw [show 9+n+1=(opened (n+1)).length by rw [opened_len]; omega,List.drop_length]
      unfold splice
      rw [take,drop,List.map_nil,List.append_nil,← i]
      simp [compBlock,completedCore,awake,faces,evenFace,oddFace,List.range'_succ,Nat.add_assoc]

private def middle (p q : ℕ) : Pat := opened p++closedStrip (10+p) q

theorem finish_one (p q : ℕ) :
    fullcomp (middle (p+1) q) (10+p)=middle p (q+1) := by
  have idx : 9+p<(opened (p+1)).length := by rw [opened_len]; omega
  have awakeP : suitable ((opened (p+1))[9+p]'idx).1=true := by rw [selected]; simp [suitable,awake]
  have action := fullcomp_append (D := closedStrip (10+(p+1)) q)
    (opened_valid (p+1)) idx awakeP
  have t : inserted (opened (p+1)) 4 9=[6] := by
    rw [← ctx_inserted]
    exact (inserted_prefix ctx_valid (List.prefix_append ..) (by decide)).symm
  dsimp only at action
  rw [selected] at action
  change fullcomp (opened (p+1)++closedStrip (10+(p+1)) q) (9+p+1)=
    fullcomp (opened (p+1)) (9+p+1)++
      (closedStrip (10+(p+1)) q).map (laterRow (9+p+1) (inserted (opened (p+1)) 4 9).length)
    at action
  rw [show 9+p+1=10+p by omega,t,complete_last] at action
  unfold middle
  rw [action,show ([6]:List ℕ).length=1 from rfl,bump_closed (by omega : 10+p<10+(p+1)) (by omega : 9≤10+p),
    closed_cons,List.append_assoc]
  congr 3

theorem complete_all (p q : ℕ) :
    ((List.range' 9 p).reverse.foldl (fun X i => fullcomp X (i+1)) (middle p q)) =
      closed (p+q) := by
  induction p generalizing q with
  | zero => simp [middle,opened,openStrip,closed]
  | succ p ih =>
    rw [List.range'_concat,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons,show 9+1*p+1=10+p by omega,finish_one,ih]
    congr 1
    omega

private theorem ctx_idle (D : Pat) {i : ℕ} (hi : i<context.length) :
    fullcomp (context++D) (i+1)=context++D := by
  have bound : i<9 := ctx_len ▸ hi
  interval_cases i <;> simp [context,RawCompletionRankShift.uncompleted,
    fullcomp,comp,chainXs,fromEnd] <;> rfl

private theorem schedule_opened_small (n : ℕ) :
    schedule (opened n) 9=schedule context 9 := by
  unfold schedule
  apply List.filter_congr
  intro i hi
  have h : i<9 := List.mem_range.mp (List.mem_reverse.mp hi)
  unfold opened
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (show i<context.length by rwa [ctx_len]),
    List.getD_eq_getElem?_getD]

private theorem schedule_opened (n : ℕ) :
    schedule (opened n) (9+n) = (List.range' 9 n).reverse++schedule context 9 := by
  induction n with
  | zero => simpa using schedule_opened_small 0
  | succ n ih =>
    rw [show 9+(n+1)=9+n+1 by omega,schedule_succ]
    have f : 9+n<(opened n).length+1 := by rw [opened_len]; omega
    have get : (opened (n+1)).getD (9+n) ([],0)=awake (10+n) := by
      rw [List.getD_eq_getElem _ _ (opened_len (n+1) ▸ (by omega : 9+n<9+(n+1))),selected]
    rw [get]
    have small : schedule (opened (n+1)) (9+n)=schedule (opened n) (9+n) := by
      unfold schedule
      apply List.filter_congr
      intro i hi
      have h : i<9+n := List.mem_range.mp (List.mem_reverse.mp hi)
      rw [opened_snoc,List.getD_eq_getElem?_getD,List.getElem?_append_left (show i<(opened n).length by rwa [opened_len]),
        List.getD_eq_getElem?_getD]
    rw [small,ih,List.range'_concat,List.reverse_append,List.reverse_singleton]
    simp [suitable,awake,List.append_assoc]

private theorem fold_ctx (D : Pat) (L : List ℕ) (h : ∀ i∈L,i<context.length) :
    L.foldl (fun X i => fullcomp X (i+1)) (context++D)=context++D := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons,ctx_idle D (h _ (by simp))]
    exact ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))

theorem sweep_opened (n : ℕ) :
    (schedule (opened n) (opened n).length).foldl (fun X i => fullcomp X (i+1))
      (opened n)=closed n := by
  rw [opened_len,schedule_opened,List.foldl_append]
  have form : opened n=middle n 0 := by simp [middle,closedStrip]
  rw [form,complete_all,Nat.add_zero]
  apply fold_ctx
  intro i hi
  rw [ctx_len]
  unfold schedule at hi
  exact List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hi).1)

def seed (n : ℕ) : Pat := opened (n+1) ++ [([10+n,11+n,12+n],1)]

theorem seed_valid (n : ℕ) : Valid (seed n) := by
  unfold seed
  have v := opened_valid (n+1)
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro i hi
  by_cases b : i<(opened (n+1)).length
  · rw [List.getElem_append_left b]
    exact v.rows i b
  · have ei : i=(opened (n+1)).length := by simp at hi; omega
    subst i
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    rw [opened_len]
    refine ⟨?_,by simp,?_,?_,by simp [StepAllowed]⟩
    · simp [Increasing]
    · simp [fromEnd]; omega
    · simp [fromEnd]; omega

theorem seed_copied (n : ℕ) : copied (seed n)=some (opened (n+2)) := by
  have size : (opened (n+1)).length≠1 := by rw [opened_len]; omega
  rw [seed,copied_concat size,opened_snoc (n+1)]
  change copiedWith _ ([10+n,11+n,12+n]) 1=_
  have seg : (opened (n+1)++[([10+n,11+n,12+n],1)]).drop (9+n)=
      [awake (10+n),([10+n,11+n,12+n],1)] := by
    rw [opened_snoc n,List.append_assoc,← opened_len n,List.drop_left]
    rfl
  have rest : (opened (n+1)++[([10+n,11+n,12+n],1)]).dropLast=opened (n+1) :=
    List.dropLast_concat
  have diff : 11+n-(10+n)=1 := by omega
  change (if 3<3 ∨ 10+n<1 then none else
    Option.map (fun xs => (opened (n+1)++[([10+n,11+n,12+n],1)]).dropLast++xs)
    (optMap (fun r : Row×ℕ => (ap r.1 [10+n,11+n,12+n] 1).map (fun s => (s,r.2)))
      (((opened (n+1)++[([10+n,11+n,12+n],1)]).drop (10+n-1)).take (11+n-(10+n)))))=_
  rw [if_neg (by omega),show 10+n-1=9+n by omega,diff,seg,rest]
  have early (x : ℕ) (e : x<10+n) :
      apEntry [10+n,11+n,12+n] 1 x=some x := by
    unfold apEntry
    change (if 11+n<x then none else if x<10+n then some x else _)=_
    rw [if_neg (by omega),if_pos e]
  have ord : Increasing [10+n,11+n,12+n] := by
    simp [Increasing]
  have lo : apEntry [10+n,11+n,12+n] 1 (10+n)=some (10+(n+1)) := by
    rw [entry_affine ord (by simp) (by change 10+n≤10+n; omega)
      (by change 10+n≤11+n; omega)]
    change some (11+n+(10+n)-(10+n))=_
    congr 1
    omega
  have hi : apEntry [10+n,11+n,12+n] 1 (10+n+1)=some (10+(n+1)+1) := by
    rw [entry_affine ord (by simp) (by change 10+n≤10+n+1; omega)
      (by change 10+n+1≤11+n; omega)]
    change some (11+n+(10+n+1)-(10+n))=_
    congr 1
    omega
  simp [awake,ap,fromEnd,optMap,early 3 (by omega),early 4 (by omega),early 9 (by omega),
    lo,hi]

theorem seed_moves (n : ℕ) : M (seed n)=some (closed (n+2)) := by
  unfold M
  rw [seed_copied]
  exact congrArg some (sweep_opened (n+2))

theorem seed_completion_count (n : ℕ) :
    ∃ C D, copied (seed n)=some C ∧ M (seed n)=some D ∧ D.length=C.length+(n+2) := by
  refine ⟨opened (n+2),closed (n+2),seed_copied n,seed_moves n,?_⟩
  rw [opened_len]
  simp [closed,ctx_len,lenClosed]
  omega

private def root (i : ℕ) : Row × ℕ := ([0,1,2,i,i+1],2)
private def leaf (p i : ℕ) : Row × ℕ := ([0,1,2,p,i,i+1],3)

private theorem closed_len (n : ℕ) : (closed n).length=9+2*n := by
  simp [closed,ctx_len,lenClosed]

private theorem closed_succ (n : ℕ) : closed (n+1)=closed n++faces (10+2*n) := by
  simp [closed,closedStrip,List.append_assoc]

private theorem closed_normalizes (n : ℕ) : Normalizes (opened n) (closed n) := by
  have h := sweep_normalizes (opened n) (opened n).length le_rfl rfl
  simpa only [sweep_opened] using h

private theorem closed_stable (n : ℕ) : Stable (closed n) := by
  apply to_stable (completes_valid (closed_normalizes n) (opened_valid n))
  rw [← sweep_opened]
  exact sweep_ready (opened n) (opened n).length (opened_valid n) le_rfl rfl
    (fun _ le lt => (Nat.not_lt_of_ge le lt).elim)

private theorem even_copied (n : ℕ) :
    copied (closed n++[evenFace (10+2*n)]) =
      some (closed n++[root (10+2*n),root (11+2*n)]) := by
  rw [copied_concat (by rw [closed_len]; omega)]
  change (optMap (fun r : Row × ℕ => (ap r.1 (evenFace (10+2*n)).1 3).map
      (fun s => (s,r.2))) (((closed n++[evenFace (10+2*n)]).drop 3).take 2)).map
      (fun xs => (closed n++[evenFace (10+2*n)]).dropLast++xs)=_
  have seg : ((closed n++[evenFace (10+2*n)]).drop 3).take 2=[root 4,root 5] := by
    have b : 3≤context.length := by decide
    have c : 2≤(context.drop 3).length := by decide
    rw [closed,List.append_assoc,List.drop_append_of_le_length b,List.take_append_of_le_length c]
    decide
  rw [seg,List.dropLast_concat]
  simp (disch := omega) [evenFace,fromEnd,root,optMap,ap,apEntry,List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  omega

private theorem even_case (n : ℕ) :
    case (closed n++[evenFace (10+2*n)])=.M := by
  unfold case kind
  rw [even_copied,List.getLast?_concat]
  have length : (closed n).length≠1 := by rw [closed_len]; omega
  simp [evenFace,length]

private theorem add_root_stable {D : Pat} (st : Stable (context++D)) (i : ℕ) :
    Stable ((context++D)++[root i]) := by
  intro E r mem awake
  rcases List.mem_append.mp mem with old | last
  · simpa only [List.append_assoc] using st ([root i]++E) _ old awake
  · obtain rfl := List.mem_singleton.mp last
    apply triv_of_predecessor (r := root i) (by change (1:ℕ) < 2; decide)
    change predecessor (((context++D)++[root i])++E) 2≤1
    unfold predecessor
    have hp : context<+:(((context++D)++[root i])++E) :=
      ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
    rw [← row_at_prefix hp (by decide : 0<2) (by decide : 2≤context.length)]
    decide

private theorem even_moves (n : ℕ) :
    M (closed n++[evenFace (10+2*n)]) =
      some (closed n++[root (10+2*n),root (11+2*n)]) := by
  apply M_of_triv (even_copied n)
  have st : Stable ((closed n++[root (10+2*n)])++[root (11+2*n)]) := by
    have a := add_root_stable (D := closedStrip 10 n) (closed_stable n) (10+2*n)
    have aa : Stable (context++(closedStrip 10 n++[root (10+2*n)])) := by
      simpa only [← List.append_assoc] using a
    simpa only [closed,← List.append_assoc] using add_root_stable aa (11+2*n)
  simpa only [List.append_assoc,List.singleton_append,List.append_nil] using st ([] : Pat)

private theorem odd_copied (n : ℕ) : copied (closed (n+1))=none := by
  rw [closed_succ,faces_get,show [evenFace (10+2*n),oddFace (10+2*n)] =
    [evenFace (10+2*n)]++[oddFace (10+2*n)] from rfl,← List.append_assoc]
  rw [copied_concat (by simp [closed_len])]
  change (optMap (fun r : Row × ℕ => (ap r.1 (oddFace (10+2*n)).1 3).map
      (fun s => (s,r.2))) ((((closed n++[evenFace (10+2*n)])++[oddFace (10+2*n)]).drop 5).take 3)).map
      (fun xs => ((closed n++[evenFace (10+2*n)])++[oddFace (10+2*n)]).dropLast++xs)=_
  have seg : (((closed n++[evenFace (10+2*n)])++[oddFace (10+2*n)]).drop 5).take 3=
      [root 6,leaf 5 7,root 8] := by
    have b : 5≤context.length := by decide
    have c : 3≤(context.drop 5).length := by decide
    rw [closed,List.append_assoc,List.append_assoc,List.drop_append_of_le_length b,
      List.take_append_of_le_length c]
    decide
  have bad : ap (leaf 5 7).1 (oddFace (10+2*n)).1 3=none := by
    simp (disch := omega) [leaf,oddFace,ap,apEntry,fromEnd,optMap,List.getElem?_cons_zero,
      List.getElem?_cons_succ,show ¬5=10+2*n by omega,show ¬10+2*n=4 by omega,
      show ¬10+2*n=3 by omega]
  rw [seg]
  simp only [optMap,bad,Option.map_none]
  cases ap (root 6).1 (oddFace (10+2*n)).1 3 <;> rfl

private theorem odd_case (n : ℕ) : case (closed (n+1))=.del := by
  unfold case
  rw [odd_copied]
  simp [closed_len] <;> omega

theorem rank_closed {γ : Ordinal.{0}} (baseRank : HasRankRaw context γ) (n : ℕ) :
    HasRankRaw (closed n) (γ+((2*n : ℕ):Ordinal)) := by
  induction n with
  | zero => simpa [closed,closedStrip] using baseRank
  | succ n ih =>
    have baseP : base<+:closed n := ctx_valid.starts.trans (List.prefix_append ..)
    have root1 : case (closed n++[root (10+2*n)])=.successor := by
      obtain ⟨C,h⟩ := baseP
      simpa [← h,root,nodeRow] using case_node C 0 (10+2*n)
    have root2 : case ((closed n++[root (10+2*n)])++[root (11+2*n)])=.successor := by
      obtain ⟨C,h⟩ := baseP
      simpa [← h,root,nodeRow,← List.append_assoc] using case_node (C++[root (10+2*n)]) 0 (11+2*n)
    have r1 : HasRankRaw (closed n++[root (10+2*n)]) ((γ+((2*n : ℕ):Ordinal))+1) := by
      exact .succ root1 ((List.dropLast_concat).symm ▸ ih)
    have r2 : HasRankRaw (closed n++[root (10+2*n),root (11+2*n)])
        (((γ+((2*n : ℕ):Ordinal))+1)+1) := by
      rw [show [root (10+2*n),root (11+2*n)]=[root (10+2*n)]++[root (11+2*n)] from rfl,
        ← List.append_assoc]
      exact .succ root2 ((List.dropLast_concat).symm ▸ r1)
    have ev := HasRankRaw.trans (even_case n) (even_moves n) r2
    have cut : (closed (n+1)).dropLast=closed n++[evenFace (10+2*n)] := by
      rw [closed_succ,faces,show [evenFace (10+2*n),oddFace (10+2*n)] =
        [evenFace (10+2*n)]++[oddFace (10+2*n)] from rfl,← List.append_assoc,List.dropLast_concat]
    have final := HasRankRaw.del (odd_case n) (cut.symm ▸ ev)
    have e : (↑(2*(n+1)):Ordinal)=((2*n:ℕ):Ordinal)+1+1 := by
      exact_mod_cast (show 2*(n+1)=2*n+1+1 by omega)
    rw [e,← add_assoc,← add_assoc]
    exact final

theorem seed_ranked (n : ℕ) :
    ∃ γ : Ordinal.{0}, HasRankRaw context γ ∧ HasRankRaw (seed n) (γ+((2*(n+2):ℕ):Ordinal)) := by
  obtain ⟨γ,r,_,_⟩ := RawCompletionRankShift.exact_fall
  have rk : HasRankRaw context γ := r
  have shape : case (seed n)=.M := by
    unfold case kind
    rw [seed_copied, seed, List.getLast?_concat]
    have length : (opened (n+1)).length≠1 := by rw [opened_len]; omega
    simp [length]
  exact ⟨γ,rk,.trans shape (seed_moves n) (rank_closed rk _)⟩

end LogicUnity.CrossRepo.RawCompletionStripFamily

#print axioms LogicUnity.CrossRepo.RawCompletionStripFamily.complete_all

#print axioms LogicUnity.CrossRepo.RawCompletionStripFamily.seed_completion_count

#print axioms LogicUnity.CrossRepo.RawCompletionStripFamily.seed_ranked

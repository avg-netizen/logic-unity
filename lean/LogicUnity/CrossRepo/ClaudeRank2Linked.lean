import LogicUnity.CrossRepo.RoadRankCSix
import LogicUnity.CrossRepo.RawStablePrefixAccess
import LogicUnity.CrossRepo.RawFrozenSuffixMoves
import LogicUnity.CrossRepo.RawCaseFaithful

/-!
# RANK: only linked tapes count

Copy of the inbox file `OpusRankWidthLinked.lean` (2026-12-21) with the namespace renamed and one
name corrected in the proof of `stableSup_eq` (`RawNumericLeaves.value_eq`); nothing else is
changed, and the whole file now checks.  The linked copy `lam P` of a valid tape `P` is the stem followed by
the rows of `P` with every entry raised by three, except that a row `(x,j,j+1)/1` becomes the link
`(0,1,2,x+3,j+3,j+4)/3`.

* `copied_up`, `M_up`, `Eiter_up`: copying, completion and expansion commute with `lam`.
* `le_lam`: if `P` is stable and `lam P` has rank `c` then `P` has a rank, at most `c`.
* `lam_linked`, `lam_width`: `lam P` is linked, and no wider than `P` from row length six on.
* `ranked_of_linked`, `narrowSup_eq`, `stableSup_eq`: rank existence for stable tapes, and the
  suprema `narrowSup n` (`n ≥ 6`) and `stableSup`, need only be settled for linked tapes.
The first three items use no hypothesis on ranks; the last two suprema assume linked tapes are ranked.
-/

namespace LogicUnity.CrossRepo.ClaudeRank2Linked
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA2 RawOrderedCopy
open RawCallOrder RawLiteralReach RawAncestrySignatures RawStableFrontier RawStableCopy
open RawCompletionLocality RawCompletionTransport RawAffineTransient RawFrozenSuffixCopy
open BOPath.Above BOPath.Above.Product
open RoadRankC
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q D : Pat} {r s : Row×ℕ} {i j : ℕ}

def up (x : ℕ) : ℕ := x+3

theorem up_mono : StrictMono up := fun x y h => by unfold up; omega

/-- The image of one row: every entry moves up by three; a row of length three becomes a link. -/
def la (r : Row×ℕ) : Row×ℕ :=
  if r.1.length=3 then ([0,1,2]++r.1.map up,3) else (r.1.map up,r.2)

/-- The linked copy of a tape. -/
def lam (P : Pat) : Pat := stem++P.map la

theorem la_long (h : r.1.length≠3) : la r=(r.1.map up,r.2) := if_neg h
theorem la_short (h : r.1.length=3) : la r=([0,1,2]++r.1.map up,3) := if_pos h

theorem stem_len : stem.length=3 := rfl
theorem lam_len : (lam P).length=P.length+3 := by
  simp only [lam,List.length_append,List.length_map,stem_len]; omega

theorem lam_snoc : lam (P++[r])=lam P++[la r] := by
  simp [lam,List.append_assoc]

theorem lam_append (Q : Pat) : lam (P++Q)=lam P++Q.map la := by
  simp [lam,List.append_assoc]

theorem lam_get (h : i<P.length) : (lam P)[i+3]?=some (la P[i]) := by
  unfold lam
  rw [List.getElem?_append_right (by rw [stem_len]; omega),stem_len,Nat.add_sub_cancel,
    List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

theorem short_form (h : RowAt i r) (l : r.1.length=3) :
    ∃ x, x < i ∧ r=([x,i,i+1],1) := by
  obtain ⟨t,st⟩ := r
  match t,l with
  | [x,y,z],_ =>
    have o : y=i := h.own
    have n : z=i+1 := h.next
    have inc := h.increasing
    have s1 : st=1 := by
      have := h.step
      simp [StepAllowed] at this
      omega
    subst o n s1
    refine ⟨x,?_,rfl⟩
    have := (List.pairwise_cons.mp inc).1 y (by simp)
    exact this

theorem la_row (h : RowAt i r) : RowAt (i+3) (la r) := by
  by_cases l : r.1.length=3
  · obtain ⟨x,lt,rfl⟩ := short_form h l
    rw [la_short l]
    refine ⟨?_,by simp,by simp [fromEnd,up],by simp [fromEnd,up],?_⟩
    · simp [Increasing,up]; omega
    · simp [StepAllowed]
  · rw [la_long l]
    have n := h.nontrivial
    refine ⟨?_,by simpa using n,?_,?_,by simpa using h.step⟩
    · exact h.increasing.map up (fun a b ab=>up_mono ab)
    · change fromEnd (r.1.map up) 2=_
      rw [fromEnd_map _ _ (by omega) (by omega),h.own]; rfl
    · change fromEnd (r.1.map up) 1=_
      rw [fromEnd_map _ _ (by omega) (by omega),h.next]; unfold up; omega

theorem la_third (h : RowAt i r) : fromEnd (la r).1 3=fromEnd r.1 3+3 := by
  by_cases l : r.1.length=3
  · obtain ⟨x,lt,rfl⟩ := short_form h l
    rw [la_short l]; simp [fromEnd,up]
  · rw [la_long l]
    exact fromEnd_map _ _ (by omega) h.nontrivial

theorem stem_valid : Valid stem := valid_iff_syntax.mpr (by decide)

theorem lam_valid (v : Valid P) : Valid (lam P) := by
  refine ⟨stem_valid.starts.trans (List.prefix_append ..),fun i h=>?_⟩
  by_cases lo : i<3
  · have e : (lam P)[i]=stem[i]'(by rw [stem_len]; exact lo) := by
      unfold lam; exact List.getElem_append_left _
    rw [e]
    exact stem_valid.rows i _
  · obtain ⟨k,rfl⟩ : ∃ k,i=k+3 := ⟨i-3,by omega⟩
    have hk : k<P.length := by rw [lam_len] at h; omega
    have e := lam_get hk
    rw [List.getElem?_eq_getElem h] at e
    rw [Option.some.inj e]
    have := la_row (v.rows k hk)
    rwa [show k+1+3=k+3+1 by omega] at this

theorem lam_pred (v : Valid P) (D : Pat) {x : ℕ} (pos : 0<x) (fit : x≤P.length) :
    predecessor (lam P++D) (up x)=up (predecessor P x) := by
  unfold predecessor up
  have hk : x-1<P.length := by omega
  have e := lam_get hk
  have b : x-1+3<(lam P).length := by rw [lam_len]; omega
  rw [show x+3-1=x-1+3 by omega,List.getD_eq_getElem?_getD,List.getElem?_append_left b,e,
    List.getD_eq_getElem _ _ hk]
  exact la_third (v.rows _ hk)

theorem suit_len (h : suitable s.1=true) : s.1.length≠3 := by
  intro e; simp [suitable,e] at h

theorem la_suit : suitable (la r).1=suitable r.1 := by
  by_cases l : r.1.length=3
  · rw [la_short l]; simp [suitable,l]
  · rw [la_long l]; simp [suitable]

theorem lam_stable (v : Valid P) (st : Stable P) : Stable (lam P) := by
  intro D r mem suit
  rcases List.mem_append.mp mem with old|new
  · have : r=([0,1,2,3,4],2) := by
      have old' : r∈([([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2)] : Pat) := old
      simp at old'
      rcases old' with rfl|rfl|rfl
      · simp [suitable] at suit
      · simp [suitable] at suit
      · rfl
    subst this
    apply triv_of_predecessor (by decide)
    have : predecessor (lam P++D) 2=1 := by
      unfold lam; simp [predecessor,stem,base,fromEnd]
    exact this.le
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp new
    rw [la_suit] at suit
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ms
    have row := v.rows k hk
    have L := suit_len suit
    obtain ⟨lt,hi,_⟩ := gap_bounds row suit
    have fit := row.step_fits
    have bound : gapHi P[k]≤P.length := by omega
    have stop := (triv_iff_predecessor v lt bound).mp (by
      simpa only [List.append_nil] using st [] _ ms suit)
    have a : gapLo (la P[k])=up (gapLo P[k]) := by
      rw [la_long L]; exact map_getD up _ (by omega)
    have b : gapHi (la P[k])=up (gapHi P[k]) := by
      rw [la_long L]; exact map_getD up _ (by omega)
    apply triv_of_predecessor
    · rw [a,b]; exact up_mono lt
    · rw [a,b,lam_pred v D (by omega) bound]
      exact up_mono.monotone stop

/-! ### Completion -/

theorem range_up (a n : ℕ) : (List.range' a n).map up=List.range' (a+3) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,ih,show a+1+3=a+3+1 by omega]; rfl

theorem core_up (r : Row×ℕ) (S : Row) :
    (completedCore r S).map up=completedCore (r.1.map up,r.2) (S.map up) := by
  simp [completedCore,List.map_take,List.map_drop,List.map_dropLast,List.map_append]

theorem core_len (r : Row×ℕ) (S : Row) (h : r.2<r.1.length) :
    (completedCore r S).length+1=r.1.length+S.length := by
  simp [completedCore]; omega

theorem block_up {r : Row×ℕ} (S : Row) (n : ℕ) (h : r.2<r.1.length) (l : 3<r.1.length) :
    (compBlock r n S).map la=compBlock (la r) (n+3) (S.map up) := by
  have L (T : Row) (k : ℕ) : (completedCore r T++List.range' (n+1) (k+1)).length≠3 := by
    have := core_len r T h
    simp only [List.length_append,List.length_range']; omega
  rw [la_long (by omega : r.1.length≠3)]
  simp only [compBlock,List.map_append,List.map_cons,List.map_nil,List.length_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k _
    rw [Function.comp_apply,la_long (L _ _)]
    simp only [List.map_append]
    rw [range_up,core_up,List.map_take,show n+1+3=n+3+1 by omega]
  · rw [la_long (L _ _)]
    simp only [List.map_append]
    rw [range_up,core_up,show n+1+3=n+3+1 by omega]

theorem later_up (i n : ℕ) (r : Row×ℕ) :
    la (laterRow i n r)=laterRow (i+3) n (la r) := by
  have b (x : ℕ) : up (bump i n x)=bump (i+3) n (up x) := by
    unfold up bump; split_ifs <;> omega
  by_cases l : r.1.length=3
  · rw [la_short l,la_short (by simpa [laterRow] using l)]
    simp [laterRow,bump,Function.comp_def]
    intro x _; simpa [bump] using b x
  · rw [la_long l,la_long (by simpa [laterRow] using l)]
    simp only [laterRow,List.map_map]
    congr 1
    exact List.map_congr_left fun x _=>b x

theorem splice_up {k : ℕ} {r : Row×ℕ} (S : Row) (h : r.2<r.1.length) (l : 3<r.1.length) :
    splice (lam P) (k+3) (la r) (S.map up)=lam (splice P k r S) := by
  have tk : (lam P).take (k+3)=stem++(P.take k).map la := by
    unfold lam
    rw [List.take_append,List.take_of_length_le (by rw [stem_len]; omega),stem_len,
      Nat.add_sub_cancel,List.map_take]
  have dp : (lam P).drop (k+3+1)=(P.drop (k+1)).map la := by
    unfold lam
    rw [List.drop_append,List.drop_of_length_le (by rw [stem_len]; omega),stem_len,
      show k+3+1-3=k+1 by omega,List.map_drop,List.nil_append]
  unfold splice
  rw [tk,dp,show k+3+1=k+1+3 by omega,←block_up S _ h l,List.length_map]
  simp only [lam,List.map_append,List.append_assoc,List.map_map]
  congr 3
  apply List.map_congr_left
  intro t _
  exact (later_up _ _ _).symm

theorem fullcomp_at {k : ℕ} {r : Row×ℕ} {P : Pat} (e : P[k]?=some r) :
    fullcomp P (k+1)=comp P (k+1) (inserted P (gapLo r) (gapHi r)) := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  rfl

theorem fullcomp_up (v : Valid P) {k : ℕ} (h : k<P.length) (suit : suitable P[k].1=true) :
    fullcomp (lam P) (k+3+1)=lam (fullcomp P (k+1)) := by
  have row := v.rows k h
  have L := suit_len suit
  have fit := row.step_fits
  have nt := row.nontrivial
  obtain ⟨lt,hi,_⟩ := gap_bounds row suit
  have bound : gapHi P[k]≤P.length := by omega
  have a : gapLo (la P[k])=up (gapLo P[k]) := by
    rw [la_long L]; exact map_getD up _ (by omega)
  have b : gapHi (la P[k])=up (gapHi P[k]) := by
    rw [la_long L]; exact map_getD up _ (by omega)
  let T := inserted P (gapLo P[k]) (gapHi P[k])
  have te : inserted (lam P) (gapLo (la P[k])) (gapHi (la P[k]))=T.map up := by
    rw [a,b]
    exact (inserted_transport v up up_mono (fun x p q=>by
      simpa only [List.append_nil] using lam_pred v [] p q) bound).symm
  have e1 := List.getElem?_eq_getElem h
  have e2 := lam_get h
  by_cases emp : T=[]
  · rw [insertion_empty e1 emp,insertion_empty e2 (by rw [te,emp]; rfl)]
  have sort : (T.map up).insertionSort (· ≤ ·)=(T.insertionSort (· ≤ ·)).map up := by
    symm
    apply List.map_insertionSort
    exact fun x _ y _=>up_mono.le_iff_le.symm
  rw [fullcomp_at e1,fullcomp_at e2,te,splice_relation _ e1 emp,
    splice_relation _ e2 (by simpa using emp),sort]
  exact splice_up _ (by omega) (by omega)


/-! ### The whole completion schedule -/

theorem sched_up (C : Pat) : schedule (lam C)=(schedule C).map (·+3)++[2] := by
  have e : (List.range (lam C).length).reverse=
      (List.range C.length).reverse.map (·+3)++(List.range 3).reverse := by
    rw [lam_len,Nat.add_comm,List.range_add,List.reverse_append,←List.map_reverse]
    congr 1
    exact List.map_congr_left fun x _=>Nat.add_comm _ _
  unfold schedule
  rw [e,List.filter_append,List.filter_map]
  congr 1
  · congr 1
    apply List.filter_congr
    intro k mem
    have hk := List.mem_range.mp (List.mem_reverse.mp mem)
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem?_getD,lam_get hk,List.getD_eq_getElem _ _ hk]
    exact la_suit
  · rw [show (List.range 3).reverse=[2,1,0] from by decide]
    change List.filter (fun k=>suitable (((([0,1,2],1)::([0,1,2,3],1)::([0,1,2,3,4],2)::C.map la) :
      Pat).getD k ([],0)).1) [2,1,0]=[2]
    simp [suitable]

theorem finish_up (v : Valid P) {is : List ℕ} (desc : List.Pairwise (·>·) is)
    (ready : ∀ k∈is,∃ hk : k<P.length,suitable P[k].1=true) :
    finish (lam P) (is.map (·+3))=lam (finish P is) ∧ Valid (finish P is) := by
  induction is generalizing P with
  | nil => exact ⟨rfl,v⟩
  | cons k rest ih =>
    obtain ⟨hk,h⟩ := ready k (List.mem_cons_self ..)
    have o := fullcomp_post v hk h
    have tail : ∀ j∈rest,∃ hj : j<(fullcomp P (k+1)).length,
        suitable (fullcomp P (k+1))[j].1=true := by
      intro j mj
      have before := (List.pairwise_cons.mp desc).1 j mj
      obtain ⟨jP,q⟩ := ready j (List.mem_cons_of_mem _ mj)
      have jp : j<(P.take k).length := by rw [List.length_take]; omega
      have same := o.2.1.getElem jp
      rw [List.getElem_take] at same
      exact ⟨by omega,same ▸ q⟩
    have next := ih o.1 (List.pairwise_cons.mp desc).2 tail
    unfold finish at next ⊢
    simp only [List.map_cons,List.foldl_cons]
    rw [fullcomp_up v hk h]
    exact next

theorem complete_up (v : Valid P) : finish (lam P) (schedule (lam P))=lam (finish P (schedule P)) := by
  obtain ⟨e,w⟩ := finish_up v (schedule_desc P) (fun _=>schedule_hit)
  rw [sched_up]
  unfold finish at e w ⊢
  rw [List.foldl_append,e]
  exact finish_before_cut (U:=stem) (is:=[2]) (by
    have := lam_stable v
    intro D r m s
    have : r=([0,1,2,3,4],2) := by
      have old' : r∈([([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2)] : Pat) := m
      simp at old'
      rcases old' with rfl|rfl|rfl
      · simp [suitable] at s
      · simp [suitable] at s
      · rfl
    subst this
    apply triv_of_predecessor (by decide)
    have : predecessor (stem++D) 2=1 := by
      simp [predecessor,stem,base,fromEnd]
    exact this.le) (by
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨by decide,by decide⟩)

/-! ### Copying -/

theorem optMap_comm {α β α' β' : Type} (g : α→α') (h : β→β') {f : α→Option β} {f' : α'→Option β'} :
    ∀ {l : List α}, (∀ x∈l,f' (g x)=(f x).map h) → optMap f' (l.map g)=(optMap f l).map (List.map h)
  | [],_ => rfl
  | x::xs,H => by
    have a := H x (by simp)
    have b := optMap_comm g h (l:=xs) (fun y hy=>H y (by simp [hy]))
    simp only [List.map_cons,optMap,a,b]
    cases f x <;> cases optMap f xs <;> rfl

theorem idx_up (t : Row) (x : ℕ) : (t.map up).idxOf (up x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases h : a=x
    · subst h; simp
    · have h' : up a≠up x := fun e=>h (up_mono.injective e)
      rw [Bool.cond_eq_ite,Bool.cond_eq_ite,if_neg (by simpa using h'),if_neg (by simpa using h)]

theorem entry_up {t : Row} {l : ℕ} (fit : l+2≤t.length) (inc : Increasing t) (x : ℕ) :
    apEntry (t.map up) l (up x)=(apEntry t l x).map up := by
  unfold apEntry
  have hd : (t.map up).headD 0=up (t.headD 0) := by
    cases t with
    | nil => simp at fit
    | cons => rfl
  have m : up x∈t.map up ↔ x∈t := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      exact up_mono.injective e ▸ hy
    · exact List.mem_map_of_mem
  rw [fromEnd_map _ _ (by omega) (by omega),fromEnd_map _ _ (by omega) (by omega),
    fromEnd_map _ _ (by omega) (by omega),hd,idx_up]
  simp only [up_mono.lt_iff_lt,m]
  split_ifs with a b c d
  · rfl
  · rfl
  · simp only [Option.map_some,Option.some.injEq]
    by_cases q : t.idxOf x+l<t.length
    · exact map_getD up t q
    · exfalso
      have ix := List.idxOf_lt_length_of_mem d
      have gx := List.getElem_idxOf ix
      unfold fromEnd at c
      rw [List.getD_eq_getElem _ _ (by omega)] at c
      have := List.pairwise_iff_getElem.mp inc (t.length-(l+2)) (t.idxOf x) (by omega) ix (by omega)
      omega
  · rfl
  · simp only [Option.map_some,Option.some.injEq]; unfold up; omega

theorem entry_low {t : Row} {l y : ℕ} (ne : t≠[]) (fit : l+1≤t.length) (h : y<3) :
    apEntry (t.map up) l y=some y := by
  unfold apEntry
  have hd : 3≤(t.map up).headD 0 := by
    cases t with
    | nil => exact absurd rfl ne
    | cons => simp [up]
  rw [fromEnd_map _ _ (by omega) (by omega),if_neg (by unfold up; omega),if_pos (by omega)]

theorem ap_up {t s : Row} {l : ℕ} (fit : l+2≤t.length) (inc : Increasing t)
    (pos : 0<fromEnd t (l+2)) : ap (s.map up) (t.map up) l=(ap s t l).map (List.map up) := by
  unfold ap
  rw [fromEnd_map _ _ (by omega) (by omega),List.length_map,if_neg (by unfold up; omega),
    if_neg (by omega)]
  exact optMap_comm up up fun x _=>entry_up fit inc x

theorem ap_la {t : Row} {l : ℕ} (fit : l+2≤t.length) (inc : Increasing t)
    (pos : 0<fromEnd t (l+2)) (s : Row×ℕ) :
    (ap (la s).1 (t.map up) l).map (fun r=>(r,(la s).2))=
      ((ap s.1 t l).map (fun r=>(r,s.2))).map la := by
  by_cases h : s.1.length=3
  · rw [la_short h]
    have low (y : ℕ) (hy : y<3) := entry_low (t:=t) (l:=l) (by rintro rfl; simp at fit) (by omega) hy
    have e := ap_up (s:=s.1) fit inc pos
    have e' : ap ([0,1,2]++s.1.map up) (t.map up) l=
        (ap (s.1.map up) (t.map up) l).map ([0,1,2]++·) := by
      unfold ap
      split
      · rfl
      · simp only [List.cons_append,List.nil_append,optMap,low 0 (by omega),low 1 (by omega),
          low 2 (by omega)]
        cases optMap (apEntry (t.map up) l) (s.1.map up) <;> rfl
    simp only
    rw [e',e]
    cases k : ap s.1 t l with
    | none => rfl
    | some r =>
      have := ap_length k
      simp only [Option.map_some]
      rw [la_short (by simp only; omega)]
  · rw [la_long h]
    simp only
    rw [ap_up fit inc pos]
    cases k : ap s.1 t l with
    | none => rfl
    | some r =>
      have := ap_length k
      simp only [Option.map_some]
      rw [la_long (by simp only; omega)]

theorem cut_pos (h : RowAt i r) (l : r.1.length≠3) : 0<fromEnd r.1 (r.2+2) := by
  have n := h.nontrivial
  have fit := h.step_fits
  have idx : 0<r.1.length-(r.2+2) := by
    rcases h.step with o|e|b
    · omega
    · omega
    · rcases b.2.2 with e|e <;> omega
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ (by omega)]
  have := List.pairwise_iff_getElem.mp h.increasing 0 _ (by omega) (by omega) idx
  omega

theorem copied_up (v : Valid (D++[r])) (len : 2≤D.length) (l : r.1.length≠3) :
    copied (lam (D++[r]))=(copied (D++[r])).map lam := by
  have row := rowAt_last v
  have fit := row.step_fits
  have pos := cut_pos row l
  obtain ⟨t,st⟩ := r
  have fit' : st+2≤(t,st).1.length := fit
  change st+2≤t.length at fit
  change 0<fromEnd t (st+2) at pos
  change t.length≠3 at l
  rw [copied_concat (by omega),lam_snoc,la_long l,copied_concat (by rw [lam_len]; omega)]
  unfold copiedWith
  rw [fromEnd_map _ _ (by omega) (by omega),fromEnd_map _ _ (by omega) (by omega),
    List.length_map,if_neg (show ¬(t.length<st+2 ∨ up (fromEnd t (st+2))<1) by unfold up; omega),
    if_neg (show ¬(t.length<st+2 ∨ fromEnd t (st+2)<1) by omega)]
  have back : lam D++[(t.map up,st)]=lam (D++[(t,st)]) := by rw [lam_snoc,la_long l]
  have dp : ((lam D++[(t.map up,st)]).drop (up (fromEnd t (st+2))-1)).take
      (up (fromEnd t (st+1))-up (fromEnd t (st+2)))=
      (((D++[(t,st)]).drop (fromEnd t (st+2)-1)).take
        (fromEnd t (st+1)-fromEnd t (st+2))).map la := by
    rw [back,List.map_take,List.map_drop]
    unfold lam up
    rw [List.drop_append,List.drop_of_length_le (by rw [stem_len]; omega),stem_len,List.nil_append]
    rw [show fromEnd t (st+1)+3-(fromEnd t (st+2)+3)=fromEnd t (st+1)-fromEnd t (st+2) by omega,
      show fromEnd t (st+2)+3-1-3=fromEnd t (st+2)-1 by omega]
  rw [dp]
  have m := optMap_comm la la (f:=fun r : Row×ℕ=>(ap r.1 t st).map (fun s=>(s,r.2)))
    (f':=fun r : Row×ℕ=>(ap r.1 (t.map up) st).map (fun s=>(s,r.2)))
    (l:=((D++[(t,st)]).drop (fromEnd t (st+2)-1)).take
        (fromEnd t (st+1)-fromEnd t (st+2)))
    (fun s _=>ap_la fit row.increasing pos s)
  rw [m,List.dropLast_concat,List.dropLast_concat]
  cases optMap (fun r : Row×ℕ=>(ap r.1 t st).map (fun s=>(s,r.2)))
    (((D++[(t,st)]).drop (fromEnd t (st+2)-1)).take
        (fromEnd t (st+1)-fromEnd t (st+2))) with
  | none => rfl
  | some W => simp only [Option.map_some,lam_append]

theorem M_eq (P : Pat) : M P=(copied P).map fun Q=>finish Q (schedule Q) := rfl

theorem M_up (v : Valid (D++[r])) (len : 2≤D.length) (l : r.1.length≠3) :
    M (lam (D++[r]))=(M (D++[r])).map lam := by
  rw [M_eq,M_eq,copied_up v len l]
  cases c : copied (D++[r]) with
  | none => rfl
  | some C => simp only [Option.map_some,complete_up (copied_valid v c)]

/-! ### Expansion -/

theorem la_shift (a d : ℕ) (r : Row×ℕ) : la (mapRow (sh a d) r)=mapRow (sh (a+3) d) (la r) := by
  have b (x : ℕ) : up (sh a d x)=sh (a+3) d (up x) := by
    unfold up sh; split_ifs <;> omega
  by_cases l : r.1.length=3
  · rw [la_short l,la_short (by simpa [mapRow] using l)]
    simp [mapRow,Function.comp_def,b]
    simp [sh]
  · rw [la_long l,la_long (by simpa [mapRow] using l)]
    simp [mapRow,Function.comp_def,b]

theorem Estep_up (v : Valid P) {a : ℕ} (pos : 0<a) (fit : a≤P.length) :
    Estep (a+3) (lam P)=(Estep a P).map lam := by
  rw [affine_Estep v pos fit,affine_Estep (lam_valid v) (by omega) (by rw [lam_len]; omega)]
  have dp : (lam P).drop (a+3-1)=(P.drop (a-1)).map la := by
    unfold lam
    rw [List.drop_append,List.drop_of_length_le (by rw [stem_len]; omega),stem_len,
      show a+3-1-3=a-1 by omega,List.map_drop,List.nil_append]
  simp only [Option.map_some,Option.some.injEq,dp,List.length_map,lam_append,List.map_map]
  congr 1
  exact List.map_congr_left fun r _=>(la_shift a _ r).symm

theorem Eiter_up (v : Valid P) {a : ℕ} (pos : 0<a) (fit : a≤P.length) (m : ℕ) :
    Eiter (a+3) m (lam P)=(Eiter a m P).map lam := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    obtain ⟨Q,e,vq,len⟩ := estep_total v pos fit
    simp only [Eiter]
    rw [Estep_up v pos fit,e]
    simp only [Option.map_some,Option.bind_some]
    exact ih vq (by omega)


/-! ### Comparing ranks along calls -/

/-- `Q` is ranked, no higher than `P`, whenever `P` is ranked. -/
def Ge (P Q : Pat) : Prop := ∀ a : O, HasRankRaw P a → ∃ b ≤ a, HasRankRaw Q b

theorem Ge.trans {P Q R : Pat} (h : Ge P Q) (k : Ge Q R) : Ge P R := fun a r => by
  obtain ⟨b,ba,s⟩ := h a r
  obtain ⟨c,cb,t⟩ := k b s
  exact ⟨c,cb.trans ba,t⟩

theorem Ge.refl (P : Pat) : Ge P P := fun a r=>⟨a,le_rfl,r⟩

theorem Ge.call (h : StepR rawStep Q P) : Ge P Q := by
  intro a hα
  obtain ⟨m,h⟩ := h
  cases hα with
  | zero cl => simp [rawStep,cl] at h
  | del cl prev =>
    by_cases z : m=0
    · have e := by simpa [rawStep,cl,z] using h
      exact ⟨_,le_rfl,e ▸ prev⟩
    · simp [rawStep,cl,z] at h
  | @succ _ b cl prev =>
    by_cases z : m=0
    · have e := by simpa [rawStep,cl,z] using h
      exact ⟨b,(lt_add_one b).le,e ▸ prev⟩
    · simp [rawStep,cl,z] at h
  | trans cl step prev =>
    by_cases z : m=0
    · have e := by simpa [rawStep,cl,z,step] using h
      exact ⟨_,le_rfl,e ▸ prev⟩
    · simp [rawStep,cl,z] at h
  | lim f children cl e ranks =>
    have same := Option.some.inj ((e m).symm.trans (by simpa [rawStep,cl] using h))
    exact ⟨f m,Ordinal.le_iSup f m,same ▸ ranks m⟩

theorem Ge.reach (h : Reaches P Q) : Ge P Q := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact (Ge.call e).trans ih

theorem Ge.pre (v : Valid P) (st : Stable P) {U : Pat} (b : 2≤U.length) (k : U<+:P) : Ge P U := by
  intro a r
  have h := RawStablePrefixAccess.complete_prefix_reached v st ⟨a,r⟩ b k.length_le
  rw [←(List.prefix_iff_eq_take.mp k)] at h
  exact Ge.reach h a r

theorem stable_snoc (st : Stable P) (h : suitable r.1=false) : Stable (P++[r]) := by
  intro D s m suit
  rcases List.mem_append.mp m with old|new
  · simpa only [List.append_assoc] using st ([r]++D) s old suit
  · rw [List.mem_singleton.mp new,h] at suit
    exact absurd suit (by decide)

/-- The first rows of a transient copy survive its completion. -/
theorem Ge.first {V W : Pat} {t w : Row×ℕ} (v : Valid (V++[t])) (len : 2≤V.length)
    (st : Stable V) (cp : copied (V++[t])=some (V++w::W)) (k : Raw.case (V++[t])=.M)
    (hw : suitable w.1=false) : Ge (V++[t]) (V++[w]) := by
  have vc := copied_valid v cp
  have e : V++w::W=(V++[w])++W := by simp
  have vV : Valid V := by
    have := v.dropLast (by simp; omega)
    rwa [List.dropLast_concat] at this
  have keep : V++[w]<+:V++w::W := e ▸ List.prefix_append _ _
  have sw : Stable (V++[w]) := stable_snoc st hw
  have run : M (V++[t])=some (finish (V++w::W) (schedule (V++w::W))) := by rw [M_eq,cp]; rfl
  have pre : V++[w]<+:finish (V++w::W) (schedule (V++w::W)) := by
    apply RawStablePrefixAccess.protected_fold_prefix sw keep
    intro j mem inside
    obtain ⟨jd,good⟩ := schedule_hit mem
    have same : (V++[w])[j]=(V++w::W)[j] := keep.getElem inside
    rw [List.getD_eq_getElem _ _ inside,same]
    exact good
  exact (Ge.call ⟨0,by simp [rawStep,k,run]⟩).trans
    (Ge.pre (M_valid v run) (RawStableSweep.M_stabilizes v run) (by simp; omega) pre)

theorem case_of_kind (v : Valid P) (h : kind P=.successor ∨ kind P=.limit) :
    Raw.case P=kind P := RawCaseFaithful.case_eq_kind v h

theorem case_limit {V : Pat} {a j : ℕ} (v : Valid (V++[([0,1,2,a,j,j+1],3)]))
    (len : 2≤V.length) : Raw.case (V++[([0,1,2,a,j,j+1],3)])=.limit := by
  have k : kind (V++[([0,1,2,a,j,j+1],3)])=.limit := by
    rw [kind_concat (by omega)]; simp
  rw [case_of_kind v (.inr k),k]

theorem case_succ {V : Pat} {j : ℕ} (v : Valid (V++[([0,1,2,j,j+1],2)]))
    (len : 2≤V.length) : Raw.case (V++[([0,1,2,j,j+1],2)])=.successor := by
  have k : kind (V++[([0,1,2,j,j+1],2)])=.successor := by
    rw [kind_concat (by omega)]; simp
  rw [case_of_kind v (.inl k),k]

theorem link_at {a n : ℕ} (l : 2 < a) (h : a≤n) : RowAt (n+1) ([0,1,2,a,n+1,n+2],3) := by
  refine ⟨?_,by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩
  simp [Increasing]; omega

/-- A link to row `a` dominates a copy of row `a`. -/
theorem Ge.link {V : Pat} (v : Valid V) (st : Stable V) {a : ℕ} (l : 2 < a) (h : a≤V.length) :
    Ge (V++[([0,1,2,a,V.length+1,V.length+2],3)])
      (V++[mapRow (sh a (V.length+1-a)) (V[a-1]'(by omega))]) := by
  have vx := valid_snoc v (link_at l h)
  have b := v.base_len
  have c := case_limit vx b
  have e := affine_Estep v (a:=a) (by omega) h
  obtain ⟨Q,run,vq,-⟩ := estep_total v (a:=a) (by omega) h
  have sq := Estep_stable v st (by omega) h run
  have call : StepR rawStep Q (V++[([0,1,2,a,V.length+1,V.length+2],3)]) := by
    refine ⟨0,?_⟩
    simp only [rawStep,c]
    rw [E_concat]
    change Eiter a 1 V=some Q
    simp [Eiter,run]
  refine (Ge.call call).trans (Ge.pre vq sq (by simp; omega) ?_)
  have q := Option.some.inj (run.symm.trans e)
  rw [q]
  have dp : V.drop (a-1)=V[a-1]::V.drop a := by
    have := List.drop_eq_getElem_cons (l:=V) (i:=a-1) (by omega)
    rwa [show a-1+1=a by omega] at this
  have dl : (V.drop (a-1)).length=V.length+1-a := by simp; omega
  rw [dl,dp,List.map_cons]
  exact ⟨_,by rw [List.append_assoc]; rfl⟩

/-- The image of a root dominates a root. -/
theorem root_up (v : Valid D) (st : Stable D) :
    Ge (lam D++[([3,4,5,(lam D).length+1,(lam D).length+2],2)])
      (lam D++[([0,1,2,(lam D).length+1,(lam D).length+2],2)]) := by
  obtain ⟨B,hB⟩ := v.starts
  set V := lam D with hV
  have vV : Valid V := lam_valid v
  have sV : Stable V := lam_stable v st
  have shape : V=([0,1,2],1)::([0,1,2,3],1)::([0,1,2,3,4],2)::([0,1,2,3,4,5],3)::
      ([3,4,5,6],1)::B.map la := by
    rw [hV,←hB]
    simp [lam,stem,base,la,up]
    rfl
  have n : 5≤V.length := by rw [shape]; simp
  set L := V.length with hL
  have g2 : V[2]=([0,1,2,3,4],2) := by simp [shape]
  have g3 : V[3]=([0,1,2,3,4,5],3) := by simp [shape]
  have g4 : V[4]=([3,4,5,6],1) := by simp [shape]
  have r5 : RowAt (L+1) ([3,4,5,L+1,L+2],2) := by
    refine ⟨?_,by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩
    simp [Increasing]; omega
  have r4 : RowAt (L+1) ([3,4,L+1,L+2],1) := by
    refine ⟨?_,by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩
    simp [Increasing]; omega
  have c5 : copied (V++[([3,4,5,L+1,L+2],2)])=some (V++([0,1,2,5,L+1,L+2],3)::[]) := by
    rw [copied_concat (by omega)]
    unfold copiedWith
    have q : ((V++[([3,4,5,L+1,L+2],2)]).drop 3).take 1=[([0,1,2,3,4,5],3)] := by
      rw [shape]; rfl
    change (if _ then none else Option.map _ (optMap _ (((V++[([3,4,5,L+1,L+2],2)]).drop 3).take 1)))=_
    rw [q,if_neg (by simp [fromEnd]),List.dropLast_concat]
    simp [optMap,ap,apEntry,fromEnd]
  let f : ℕ→ℕ := fun x=>if x<3 then x else if x=3 then 4 else L+1+x-4
  have c4 : copied (V++[([3,4,L+1,L+2],1)])=
      some (V++([0,1,2,4,L+1,L+2],3)::(V.drop 4).map (mapRow f)) := by
    rw [copied_concat (by omega)]
    unfold copiedWith
    have q : ((V++[([3,4,L+1,L+2],1)]).drop 3).take (L+1-4)=V.drop 3 := by
      rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp; omega)]
    change (if _ then none else Option.map _ (optMap _ (((V++[([3,4,L+1,L+2],1)]).drop 3).take (L+1-4))))=_
    have m : optMap (fun r : Row×ℕ=>(ap r.1 [3,4,L+1,L+2] 1).map (fun s=>(s,r.2))) (V.drop 3)=
        some ((V.drop 3).map (mapRow f)) := by
      apply optMap_eq_map
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hr)
      have row := vV.rows i hi
      have bd (x : ℕ) (hx : x∈V[i].1) : x≤L+1 := by
        have := row.entry_le hx; omega
      have : ap V[i].1 [3,4,L+1,L+2] 1=some (V[i].1.map f) := by
        unfold ap
        rw [if_neg (by simp [fromEnd])]
        apply optMap_eq_map
        intro x hx
        have := bd x hx
        have e1 : fromEnd [3,4,L+1,L+2] (1+1)=L+1 := rfl
        have e2 : fromEnd [3,4,L+1,L+2] (1+2)=4 := rfl
        unfold apEntry
        rw [e1,e2,if_neg (by omega)]
        simp only [f,List.headD_cons]
        by_cases a : x<3
        · rw [if_pos a,if_pos a]
        · rw [if_neg a,if_neg a]
          by_cases b : x=3
          · subst b; simp
          · rw [if_neg (by omega),if_neg b]
      rw [this]; rfl
    rw [q,if_neg (by simp [fromEnd]),List.dropLast_concat,m,
      List.drop_eq_getElem_cons (l:=V) (i:=3) (by omega),g3]
    simp [mapRow,f]
  have k5 : Raw.case (V++[([3,4,5,L+1,L+2],2)])=.M := by
    unfold Raw.case
    rw [if_neg (by simp; omega),if_neg (by rw [c5]; simp),kind_concat (by omega)]; simp
  have k4 : Raw.case (V++[([3,4,L+1,L+2],1)])=.M := by
    unfold Raw.case
    rw [if_neg (by simp; omega),if_neg (by rw [c4]; simp),kind_concat (by omega)]; simp
  have s1 := Ge.first (valid_snoc vV r5) (by omega) sV c5 k5 (by simp [suitable])
  have s2 := Ge.link vV sV (a:=5) (by omega) (by omega)
  have s3 := Ge.first (valid_snoc vV r4) (by omega) sV c4 k4 (by simp [suitable])
  have s4 := Ge.link vV sV (a:=4) (by omega) (by omega)
  have s5 := Ge.link vV sV (a:=3) (by omega) (by omega)
  have m5 : mapRow (sh 5 (V.length+1-5)) (V[5-1]'(by omega))=([3,4,L+1,L+2],1) := by
    have h : V[5-1]'(by omega)=([3,4,5,6],1) := g4
    rw [h]
    simp [mapRow,sh]; omega
  have m4 : mapRow (sh 4 (V.length+1-4)) (V[4-1]'(by omega))=([0,1,2,3,L+1,L+2],3) := by
    have h : V[4-1]'(by omega)=([0,1,2,3,4,5],3) := g3
    rw [h]
    simp [mapRow,sh]; omega
  have m3 : mapRow (sh 3 (V.length+1-3)) (V[3-1]'(by omega))=([0,1,2,L+1,L+2],2) := by
    have h : V[3-1]'(by omega)=([0,1,2,3,4],2) := g2
    rw [h]
    simp [mapRow,sh]; omega
  rw [m5] at s2
  rw [m4] at s4
  rw [m3] at s5
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-! ### The comparison -/

theorem finish_stable (st : Stable P) : finish P (schedule P)=P := by
  have := finish_before_cut (D:=[]) st (is:=schedule P) (fun _=>schedule_hit)
  simpa using this

theorem step_grow (v : Valid D) (st : Stable D) {x : ℕ} (l : 0<x) (h : x≤D.length) :
    ∃ Q, Estep x D=some Q ∧ Valid Q ∧ Stable Q ∧
      M (D++[([x,D.length+1,D.length+2],1)])=some Q ∧
      Raw.case (D++[([x,D.length+1,D.length+2],1)])=.M := by
  obtain ⟨Q,run,vq,-⟩ := estep_total v l h
  have sq := Estep_stable v st l h run
  have cp : copied (D++[([x,D.length+1,D.length+2],1)])=some Q := run
  have b := v.base_len
  refine ⟨Q,run,vq,sq,?_,?_⟩
  · rw [M_eq,cp,Option.map_some,finish_stable sq]
  · unfold Raw.case
    rw [if_neg (by simp; omega),if_neg (by rw [cp]; simp),kind_concat (by omega)]
    simp

theorem limit_moves (v : Valid (D++[([0,1,2,i,j,j+1],3)])) (len : 2≤D.length)
    (st : Stable D) :
    M (D++[([0,1,2,i,j,j+1],3)])=some (D++[([i,j,j+1],1)]) := by
  have b := v.starts
  have vD : Valid D := by
    have := v.dropLast (by simp; omega)
    rwa [List.dropLast_concat] at this
  obtain ⟨B,hB⟩ := vD.starts
  have cp : copied (D++[([0,1,2,i,j,j+1],3)])=some (D++[([i,j,j+1],1)]) := by
    rw [copied_concat (by omega)]
    unfold copiedWith
    have q : ((D++[([0,1,2,i,j,j+1],3)]).drop 0).take 1=[([0,1,2],1)] := by
      rw [←hB]; rfl
    change (if _ then none else Option.map _ (optMap _ (((D++[([0,1,2,i,j,j+1],3)]).drop 0).take 1)))=_
    rw [q,if_neg (by simp [fromEnd]),List.dropLast_concat]
    simp [optMap,ap,apEntry,fromEnd]
  rw [M_eq,cp,Option.map_some,finish_stable (stable_snoc st (by simp [suitable]))]

theorem shape_succ (h : RowAt i r) (c : r.1.take 3=[0,1,2] ∧ r.1.length=5) :
    r=([0,1,2,i,i+1],2) := by
  obtain ⟨t,st⟩ := r
  obtain ⟨c,l⟩ := c
  match t,l with
  | [x,y,z,u,w],_ =>
    have o : u=i := h.own
    have n : w=i+1 := h.next
    have s1 : st=2 := by
      have := h.step
      simp [StepAllowed] at this
      omega
    simp at c
    obtain ⟨rfl,rfl,rfl⟩ := c
    subst o n s1
    rfl

theorem shape_limit (h : RowAt i r) (c : r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3) :
    ∃ a, 2 < a ∧ a < i ∧ r=([0,1,2,a,i,i+1],3) := by
  obtain ⟨t,st⟩ := r
  obtain ⟨c,l,s1⟩ := c
  match t,l with
  | [x,y,z,a,u,w],_ =>
    have o : u=i := h.own
    have n : w=i+1 := h.next
    have inc := h.increasing
    simp at c
    obtain ⟨rfl,rfl,rfl⟩ := c
    change st=3 at s1
    subst o n s1
    simp [Increasing] at inc
    exact ⟨a,by omega,by omega,rfl⟩

theorem kind_of_case (c : Raw.case P=.successor ∨ Raw.case P=.limit) : kind P=Raw.case P := by
  unfold Raw.case at c ⊢
  split at c
  · rcases c with c|c <;> contradiction
  · split at c
    · rcases c with c|c <;> contradiction
    · rename_i h k; rw [if_neg h,if_neg k]

/-- **Every stable tape is dominated by its linked copy.** -/
theorem le_lam_aux {X : Pat} (acc : Acc (Relation.TransGen (StepR rawStep)) X) :
    (∀ P, Valid P → Stable P → X=lam P → Ge X P) ∧
    (∀ D a, Valid (D++[([0,1,2,a,D.length+1,D.length+2],3)]) → Stable D → 2≤D.length →
      X=lam (D++[([a,D.length+1,D.length+2],1)]) → Ge X (D++[([0,1,2,a,D.length+1,D.length+2],3)])) := by
  induction acc with
  | intro X _ ih =>
  constructor
  · rintro P v st rfl c hc
    by_cases small : P.length=2
    · exact ⟨0,zero_le,.zero (by simp [Raw.case,small])⟩
    have big : 2<P.length := by have := v.base_len; omega
    obtain ⟨D,r,rfl⟩ : ∃ D r,P=D++[r] :=
      ⟨P.dropLast,P.getLast (by rintro rfl; simp at big),(List.dropLast_append_getLast _).symm⟩
    have vD : Valid D := by have := v.dropLast big; rwa [List.dropLast_concat] at this
    have sD : Stable D := stable_prefix v st (List.prefix_append ..)
    have lD : 2≤D.length := vD.base_len
    have row := rowAt_last v
    have vX := lam_valid v
    have sX := lam_stable v st
    have pre : Ge (lam (D++[r])) D := by
      have keep : lam D<+:lam (D++[r]) := by rw [lam_snoc]; exact List.prefix_append ..
      have strict := RawStablePrefixAccess.complete_proper_prefix_strict vX sX ⟨c,hc⟩
        (k:=(lam D).length) (by rw [lam_len]; omega) (by simp only [lam_len,List.length_append]; simp)
      rw [←(List.prefix_iff_eq_take.mp keep)] at strict
      exact (Ge.pre vX sX (by rw [lam_len]; omega) keep).trans ((ih _ strict).1 D vD sD rfl)
    have del (h : Raw.case (D++[r])=.del) : ∃ b≤c,HasRankRaw (D++[r]) b := by
      obtain ⟨b,le,hb⟩ := pre c hc
      exact ⟨b,le,.del h (by rwa [List.dropLast_concat])⟩
    by_cases three : r.1.length=3
    · obtain ⟨x,lt,rfl⟩ := short_form row three
      by_cases z : x=0
      · subst z
        apply del
        have : copied (D++[([0,D.length+1,D.length+1+1],1)])=none := by
          rw [copied_concat (by omega)]; simp [copiedWith,fromEnd]
        simp only [Raw.case,this,if_neg (show (D++[([0,D.length+1,D.length+1+1],1)]).length≠2 by simp; omega),
          if_true]
      · obtain ⟨Q,run,vQ,sQ,mv,cs⟩ := step_grow vD sD (x:=x) (by omega) (by omega)
        have eX : lam (D++[([x,D.length+1,D.length+1+1],1)])=
            lam D++[([0,1,2,x+3,D.length+4,D.length+4+1],3)] := by
          rw [lam_snoc,la_short rfl]; rfl
        have cl : Raw.case (lam (D++[([x,D.length+1,D.length+1+1],1)]))=.limit := by
          rw [eX]; exact case_limit (eX ▸ vX) (by rw [lam_len]; omega)
        have call : StepR rawStep (lam Q) (lam (D++[([x,D.length+1,D.length+1+1],1)])) := by
          refine ⟨0,?_⟩
          simp only [rawStep,cl]
          rw [eX,E_concat]
          change Eiter (x+3) 1 (lam D)=_
          rw [Eiter_up vD (by omega) (by omega)]
          simp [Eiter,run]
        obtain ⟨b,le,hb⟩ := ((Ge.call call).trans ((ih _ (.single call)).1 Q vQ sQ rfl)) c hc
        exact ⟨b,le,.trans cs mv hb⟩
    have mu := M_up v lD three
    have cu := copied_up v lD three
    have ck : copied (D++[r])≠none → Raw.case (lam (D++[r]))=.M := by
      intro ne
      have : copied (lam (D++[r]))≠none := by
        rw [cu]; cases h : copied (D++[r]) with
        | none => exact absurd h ne
        | some _ => simp
      unfold Raw.case
      rw [if_neg (by rw [lam_len]; omega),if_neg this,lam_snoc,la_long three,
        kind_concat (by rw [lam_len]; omega)]
      have n := row.nontrivial
      have no : ¬ (r.1.map up).take 3=[0,1,2] := by
        intro e
        have := congrArg (fun t : Row=>t.headD 0) e
        cases h : r.1 with
        | nil => simp [h] at n
        | cons a t => simp [h,up] at this
      simp only [no,false_and,if_false]
    cases cs : Raw.case (D++[r]) with
    | zero => exact ⟨0,zero_le,.zero cs⟩
    | del => exact del cs
    | successor =>
      have shape : r=([0,1,2,D.length+1,D.length+2],2) := by
        have k := (kind_of_case (.inl cs)).trans cs
        obtain ⟨t,l⟩ := r
        rw [kind_concat (by omega)] at k
        split at k
        · contradiction
        · split at k
          · rename_i h; exact shape_succ row h
          · contradiction
      subst shape
      have eX : lam (D++[([0,1,2,D.length+1,D.length+2],2)])=
          lam D++[([3,4,5,(lam D).length+1,(lam D).length+2],2)] := by
        rw [lam_snoc,la_long three,lam_len]; rfl
      obtain ⟨b,le,hb⟩ := root_up vD sD c (eX ▸ hc)
      have keep : lam D<+:lam (D++[([0,1,2,D.length+1,D.length+2],2)]) := by
        rw [lam_snoc]; exact List.prefix_append ..
      have strict := RawStablePrefixAccess.complete_proper_prefix_strict vX sX ⟨c,hc⟩
        (k:=(lam D).length) (by rw [lam_len]; omega) (by simp only [lam_len,List.length_append]; simp)
      rw [←(List.prefix_iff_eq_take.mp keep)] at strict
      have vR : Valid (lam D++[([0,1,2,(lam D).length+1,(lam D).length+2],2)]) := by
        apply valid_snoc (lam_valid vD)
        refine ⟨?_,by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩
        simp [Increasing,lam_len]
      have cR := case_succ vR (by rw [lam_len]; omega)
      cases hb with
      | zero h => rw [cR] at h; contradiction
      | del h => rw [cR] at h; contradiction
      | lim _ _ h => rw [cR] at h; contradiction
      | trans h => rw [cR] at h; contradiction
      | @succ _ e _ he =>
        rw [List.dropLast_concat] at he
        obtain ⟨d,de,hd⟩ := (ih _ strict).1 D vD sD rfl e he
        refine ⟨d+1,?_,.succ cs (by rwa [List.dropLast_concat])⟩
        exact (add_le_add_left de 1).trans le
    | limit =>
      have shape : ∃ a, 2 < a ∧ a < D.length+1 ∧ r=([0,1,2,a,D.length+1,D.length+2],3) := by
        have k := (kind_of_case (.inr cs)).trans cs
        obtain ⟨t,l⟩ := r
        rw [kind_concat (by omega)] at k
        split at k
        · rename_i h; exact shape_limit row h
        · split at k <;> contradiction
      obtain ⟨a,a2,aD,rfl⟩ := shape
      have mv := limit_moves v lD sD
      have ne : copied (D++[([0,1,2,a,D.length+1,D.length+2],3)])≠none := by
        intro h; rw [M_eq,h] at mv; simp at mv
      have call : StepR rawStep (lam (D++[([a,D.length+1,D.length+2],1)]))
          (lam (D++[([0,1,2,a,D.length+1,D.length+2],3)])) :=
        ⟨0,by simp only [rawStep,ck ne,mu,mv]; rfl⟩
      exact ((Ge.call call).trans ((ih _ (.single call)).2 D a v sD lD rfl)) c hc
    | M =>
      have ne : copied (D++[r])≠none := by
        intro h; simp [Raw.case,h] at cs
        split at cs <;> contradiction
      have total : ∃ Q,M (D++[r])=some Q := by
        rw [M_eq]; cases h : copied (D++[r]) with
        | none => exact absurd h ne
        | some C => exact ⟨_,rfl⟩
      obtain ⟨Q,mv⟩ := total
      have call : StepR rawStep (lam Q) (lam (D++[r])) :=
        ⟨0,by simp [rawStep,ck ne,mu,mv]⟩
      obtain ⟨b,le,hb⟩ := ((Ge.call call).trans ((ih _ (.single call)).1 Q (M_valid v mv)
        (RawStableSweep.M_stabilizes v mv) rfl)) c hc
      exact ⟨b,le,.trans cs mv hb⟩
  · rintro D a v sD lD rfl c hc
    have vD : Valid D := by
      have := v.dropLast (by simp; omega)
      rwa [List.dropLast_concat] at this
    have row := rowAt_last v
    have a2 : 2 < a ∧ a < D.length+1 := by
      have := row.increasing; simp [Increasing] at this; omega
    have eX : lam (D++[([a,D.length+1,D.length+2],1)])=
        lam D++[([0,1,2,a+3,D.length+4,D.length+4+1],3)] := by
      rw [lam_snoc,la_short rfl]; rfl
    have vX : Valid (lam (D++[([a,D.length+1,D.length+2],1)])) :=
      lam_valid (valid_snoc vD (expansionTag_at (by omega)))
    have cl : Raw.case (lam (D++[([a,D.length+1,D.length+2],1)]))=.limit := by
      rw [eX]; exact case_limit (eX ▸ vX) (by rw [lam_len]; omega)
    have open' (m : ℕ) : ∃ Q,E (D++[([0,1,2,a,D.length+1,D.length+2],3)]) (m+1)=some Q ∧
        Valid Q ∧ Stable Q ∧
        E (lam (D++[([a,D.length+1,D.length+2],1)])) (m+1)=some (lam Q) := by
      obtain ⟨Q,run,vQ,-⟩ := eiter_total (a:=a) (by omega) (m+1) D vD (by omega)
      refine ⟨Q,by rw [E_concat]; exact run,vQ,Eiter_stable vD sD (by omega) (by omega) run,?_⟩
      rw [eX,E_concat]
      change Eiter (a+3) (m+1) (lam D)=_
      rw [Eiter_up vD (by omega) (by omega),run]; rfl
    choose Q eQ vQ sQ eL using open'
    cases hc with
    | zero h => rw [cl] at h; contradiction
    | del h => rw [cl] at h; contradiction
    | succ h => rw [cl] at h; contradiction
    | trans h => rw [cl] at h; contradiction
    | lim f q h e rr =>
      have pick (m : ℕ) : ∃ b≤f m,HasRankRaw (Q m) b := by
        have same : q m=lam (Q m) := Option.some.inj ((e m).symm.trans (eL m))
        have call : StepR rawStep (lam (Q m)) (lam (D++[([a,D.length+1,D.length+2],1)])) :=
          ⟨m,by simp only [rawStep,cl]; exact eL m⟩
        exact (ih _ (.single call)).1 (Q m) (vQ m) (sQ m) rfl (f m) (same ▸ rr m)
      choose g gf gr using pick
      refine ⟨⨆ m,g m,?_,.lim g Q (case_limit v lD) eQ gr⟩
      exact Ordinal.iSup_le fun m=>(gf m).trans (Ordinal.le_iSup f m)

/-- **Every stable tape is dominated by its linked copy**: if the linked copy has rank `c`
then the tape has a rank, at most `c`. -/
theorem le_lam (v : Valid P) (st : Stable P) {c : O} (h : HasRankRaw (lam P) c) :
    ∃ b ≤ c, HasRankRaw P b :=
  (le_lam_aux (acc_transGen_iff.mpr (raw_calls_accessible h))).1 P v st rfl c h

#print axioms le_lam


/-! ### Consequences -/

theorem la_form (h : RowAt i r) : Form (la r) := by
  by_cases l : r.1.length=3
  · rw [la_short l]
    refine .link (by simpa using l) fun x hx=>?_
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    unfold up; omega
  · rw [la_long l]
    refine .upper ⟨fun x hx=>?_,?_⟩
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      unfold up; omega
    · have n := h.nontrivial
      simp only [List.length_map]
      rcases h.step with o|e|b
      · omega
      · omega
      · rcases b.2.2 with e|e <;> omega

theorem lam_linked (v : Valid P) : Linked (P.map la) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hs
  exact la_form (v.rows k hk)

theorem lam_width {n : ℕ} (six : 6≤n) (h : ∀ r∈P,r.1.length≤n) : ∀ r∈lam P,r.1.length≤n := by
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · have a' : r∈([([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2)] : Pat) := a
    simp at a'
    rcases a' with rfl|rfl|rfl <;> simp <;> omega
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp a
    by_cases l : s.1.length=3
    · rw [la_short l]; simp [l]; omega
    · rw [la_long l]; simpa using h s hs

/-- Ranks of the stable tapes over the stem whose later rows are links or high rows. -/
def linkedRanks : Set O :=
  {a | ∃ W, Linked W ∧ Valid (stem++W) ∧ Stable (stem++W) ∧ HasRankRaw (stem++W) a}

/-- The same with rows of length at most `n`. -/
def linkedNarrow (n : ℕ) : Set O :=
  {a | ∃ W, Linked W ∧ Valid (stem++W) ∧ Stable (stem++W) ∧ (∀ r∈stem++W,r.1.length≤n) ∧
    HasRankRaw (stem++W) a}

/-- Rank existence for stable tapes needs checking only on linked ones, at every row length. -/
theorem ranked_of_linked {n : ℕ} (six : 6≤n)
    (H : ∀ W, Linked W → Valid (stem++W) → Stable (stem++W) →
      (∀ r∈stem++W,r.1.length≤n) → RawMacroLeaves.Ranked (stem++W))
    (v : Valid P) (st : Stable P) (w : ∀ r∈P,r.1.length≤n) : RawMacroLeaves.Ranked P := by
  obtain ⟨c,hc⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st) (lam_width six w)
  obtain ⟨b,_,hb⟩ := le_lam v st hc
  exact ⟨b,hb⟩

/-- At every row length from six on, only linked tapes count. -/
theorem narrowSup_eq {n : ℕ} (six : 6≤n)
    (H : ∀ W, Linked W → Valid (stem++W) → Stable (stem++W) →
      (∀ r∈stem++W,r.1.length≤n) → RawMacroLeaves.Ranked (stem++W)) :
    narrowSup n=sSup (linkedNarrow n) := by
  have sub : linkedNarrow n ⊆ narrowRanks n := by
    rintro a ⟨W,_,v,s,w,r⟩; exact ⟨_,v,s,w,r⟩
  have bd : BddAbove (narrowRanks n) := ⟨_,narrow_upper n⟩
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨P,v,st,w,r⟩
    obtain ⟨c,hc⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st) (lam_width six w)
    obtain ⟨b,bc,hb⟩ := le_lam v st hc
    rw [hasRankRaw_unique r hb]
    exact bc.trans (le_csSup (bd.mono sub)
      ⟨_,lam_linked v,lam_valid v,lam_stable v st,lam_width six w,hc⟩)
  · exact csSup_le_csSup' bd sub

/-- The supremum over all stable tapes is the supremum over the linked ones. -/
theorem stableSup_eq
    (H : ∀ W, Linked W → Valid (stem++W) → Stable (stem++W) → RawMacroLeaves.Ranked (stem++W)) :
    BOPath.Projection.stableSup=sSup linkedRanks := by
  have bd : BddAbove linkedRanks :=
    ⟨_,by rintro a ⟨W,_,v,s,r⟩; exact BOPath.Projection.stable_le v s r⟩
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P,v,st,a,r⟩
    rw [RawNumericLeaves.value_eq r]
    obtain ⟨c,hc⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st)
    obtain ⟨b,bc,hb⟩ := le_lam v st hc
    rw [hasRankRaw_unique r hb]
    exact bc.trans (le_csSup bd ⟨_,lam_linked v,lam_valid v,lam_stable v st,hc⟩)
  · apply csSup_le'
    rintro a ⟨W,_,v,s,r⟩; exact BOPath.Projection.stable_le v s r

#print axioms ranked_of_linked
#print axioms narrowSup_eq
#print axioms stableSup_eq

end LogicUnity.CrossRepo.ClaudeRank2Linked

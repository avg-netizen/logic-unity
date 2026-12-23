import LogicUnity.CrossRepo.RoadCrossRootIncOmega
import LogicUnity.CrossRepo.RawPointerWords
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open RawNodeProjection RawCallOrder RawMacroLeaves RawTransientClosure
abbrev Word := List ℕ
abbrev blocks := _root_.LogicUnity.CrossRepo.RawPointerWords.blocks
abbrev junkRow := _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.junkRow

/-- 0 is a successor; 1 is a silent deletion; p≥3 is an E pointer.
Unlike an ordinary forest, pointers can cross arbitrarily. -/
def tag (p n : ℕ) : Row × ℕ := if p = 1 then junkRow n else nodeRow p n

def rows : ℕ → Word → Pat
  | _, [] => []
  | n,p::w => tag p n :: rows (n+1) w

def tape (w : Word) : Pat := base ++ rows 3 w

def Allowed (w : Word) : Prop := ∀ j (h : j<w.length),
  w[j]=0 ∨ w[j]=1 ∨ 3≤w[j] ∧ w[j]<j+3

theorem rows_len (n : ℕ) (w : Word) : (rows n w).length=w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons p w ih => simp [rows,ih]

theorem tape_len (w : Word) : (tape w).length=w.length+2 := by simp [tape,rows_len,base]

theorem rows_append (n : ℕ) (u v : Word) :
    rows n (u++v)=rows n u++rows (n+u.length) v := by
  induction u generalizing n with
  | nil => simp [rows]
  | cons p u ih =>
    simp only [List.cons_append,rows,List.length_cons,ih,List.cons.injEq,true_and]
    rw [show n+1+u.length=n+(u.length+1) by omega]

theorem tape_snoc (w : Word) (p : ℕ) : tape (w++[p])=tape w++[tag p (3+w.length)] := by
  simp only [tape,rows_append,rows,List.append_assoc]

theorem rows_entry {n : ℕ} {w : Word} {j : ℕ} (h : j<w.length) :
    (rows n w)[j]'(by simpa only [rows_len] using h)=tag w[j] (n+j) := by
  induction w generalizing n j with
  | nil => simp at h
  | cons p w ih =>
    cases j with
    | zero => simp [rows]
    | succ j =>
      rw [show n+(j+1)=n+1+j by omega]
      exact ih (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using h)

theorem tape_row {w : Word} {j : ℕ} (h : j<w.length) :
    (tape w)[j+2]'(by rw [tape_len];omega)=tag w[j] (j+3) := by
  simp only [tape,List.getElem_append_right (show base.length≤j+2 by change 2≤j+2;omega),
    show base.length=2 by decide,Nat.add_sub_cancel]
  simpa only [Nat.add_comm 3 j] using rows_entry (n:=3) h

theorem valid_iff {w : Word} : Valid (tape w) ↔ Allowed w := by
  constructor
  · intro v j h
    have R := v.rows (j+2) (by rw [tape_len];omega)
    rw [tape_row h] at R
    by_cases e : w[j]=1
    · exact .inr (.inl e)
    · by_cases z : w[j]=0
      · exact .inl z
      · right;right
        have b := R.increasing
        simp [tag,e,nodeRow,z,Increasing,List.pairwise_cons] at b
        omega
  · intro ok
    refine ⟨List.prefix_append ..,?_⟩
    intro i h
    by_cases early : i<2
    · have E : i=0 ∨ i=1 := by omega
      rcases E with rfl|rfl
      · change RowAt 1 ([0,1,2],1)
        exact ⟨by simp [Increasing,List.pairwise_cons],by decide,by decide,by decide,by simp [StepAllowed]⟩
      · change RowAt 2 ([0,1,2,3],1)
        exact ⟨by simp [Increasing,List.pairwise_cons],by decide,by decide,by decide,by simp [StepAllowed]⟩
    · let j := i-2
      have E : j+2=i := by dsimp [j];omega
      have fit : j<w.length := by rw [tape_len] at h;omega
      have eq : (tape w)[i]=tag w[j] (i+1) := by
        simpa only [E,show j+3=i+1 by omega] using tape_row fit
      rw [eq]
      rcases ok j fit with z|e|⟨lo,hi⟩
      · rw [z,tag,if_neg (by decide : (0:ℕ)≠1)]
        exact root_row (by omega)
      · rw [e,tag,if_pos rfl]
        change RowAt (i+1) ([0,i+1,i+1+1],1)
        exact ⟨by simp [junkRow,Increasing,List.pairwise_cons],by simp [junkRow],by simp [junkRow,fromEnd],by simp [junkRow,fromEnd],by simp [junkRow,StepAllowed]⟩
      · rw [tag,if_neg (by omega)]
        exact node_row (by omega) (.inr ⟨lo,by omega⟩)

theorem tag_shift {a n p d : ℕ} (a3 : 3≤a) (an : a≤n) (ok : p=0 ∨ p=1 ∨ 3≤p) :
    mapRow (sh a d) (tag p n)=tag (sh a d p) (n+d) := by
  rcases ok with rfl|rfl|P
  · simp only [tag,show (0:ℕ)≠1 by decide,if_false]
    rw [mapped_node a3 an (.inl rfl),show sh a d 0=0 from if_pos (by omega),show sh a d n=n+d from if_neg (by omega)]
    rfl
  · simp [tag,junkRow,_root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.junkRow,mapRow,sh,show 0<a by omega,show 1<a by omega,show ¬n<a by omega,show ¬n+1<a by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · have Z : sh a d p≠1 := by unfold sh;split <;> omega
    rw [tag,if_neg (by omega),tag,if_neg Z,mapped_node a3 an (.inr P),show sh a d n=n+d from if_neg (by omega)]

theorem rows_map {a j d : ℕ} (a3 : 3≤a) (aj : a≤j) (w : Word)
    (ok : ∀ p∈w,p=0 ∨ p=1 ∨ 3≤p) :
    (rows j w).map (mapRow (sh a d))=rows (j+d) (w.map (sh a d)) := by
  induction w generalizing j with
  | nil => rfl
  | cons p w ih =>
    simp only [rows,List.map_cons,tag_shift a3 aj (ok p (List.mem_cons_self ..)),
      ih (by omega : a≤j+1) (fun q h=>ok q (List.mem_cons_of_mem p h))]
    rw [show j+1+d=j+d+1 by omega]

theorem rows_blocks {a : ℕ} (a3 : 3≤a) (B : Word)
    (ok : ∀ p∈B,p=0 ∨ p=1 ∨ 3≤p) (k : ℕ) :
    rows a (blocks a B k)=copies a (rows a B) k := by
  have L (k : ℕ) : (blocks a B k).length=B.length*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [blocks,_root_.LogicUnity.CrossRepo.RawPointerWords.blocks,ih,Nat.mul_succ]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show blocks a B (k+1)=blocks a B k++B.map (sh a (B.length*k)) from rfl,rows_append,L,ih,RawTransientClosure.copies,rows_len,rows_map a3 le_rfl B ok]

def step (w : Word) (m : ℕ) : Option Word :=
  match w.getLast? with
  | none => none
  | some p => if p<3 then if m=0 then some w.dropLast else none else
    let U := w.dropLast.take (p-3)
    let B := w.dropLast.drop (p-3)
    some (U++blocks p B (2^(m+1)))

theorem move {w : Word} (ok : Allowed w) (m : ℕ) :
    rawStep (tape w) m=(step w m).map tape := by
  cases last : w.getLast? with
  | none =>
    have nil : w=[] := List.getLast?_eq_none_iff.mp last
    subst w
    simp [rawStep,tape,rows,step,Raw.case,base]
  | some p =>
    let W := w.dropLast
    have whole : w=W++[p] := (List.dropLast_append_getLast? p (by rw [last];simp)).symm
    have form : tape w=tape W++[tag p (3+W.length)] := (congrArg tape whole).trans (tape_snoc ..)
    have ij : W.length<w.length := by rw [whole];simp
    have row : w[W.length]=p := by
      have z := congrArg (fun l : Word=>l[W.length]?) whole
      rw [List.getElem?_eq_getElem ij,List.getElem?_append_right le_rfl,Nat.sub_self] at z
      exact Option.some.inj z
    have permit := ok W.length ij
    rw [row] at permit
    rcases permit with rfl|rfl|⟨p3,pr⟩
    · have c : Raw.case (tape w)=.successor := by rw [form,tag,if_neg (by decide : (0:ℕ)≠1),tape,case_node,if_pos rfl]
      rw [rawStep,c,form,step,last]
      simp only [List.dropLast_concat,show (0:ℕ)<3 by decide,if_true]
      by_cases z : m=0 <;> simp [z,W]
    · have c : Raw.case (tape w)=.del := by
        rw [form,tag,if_pos rfl]
        exact _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.junk_case _ _ (by rw [tape_len];omega)
      rw [rawStep,c,form,step,last]
      simp only [List.dropLast_concat,show (1:ℕ)<3 by decide,if_true]
      by_cases z : m=0 <;> simp [z,W]
    · let U := W.take (p-3)
      let B := W.drop (p-3)
      have split : U++B=W := List.take_append_drop ..
      have fitU : U.length+3=p := by simp [U,List.length_take,Nat.min_eq_left (by omega : p-3≤W.length)];omega
      have entire : tape W=tape U++rows p B := by
        rw [←split]
        simp only [tape,rows_append,List.append_assoc,show 3+U.length=p by omega]
      have V := valid_iff.mpr ok
      have vW : Valid (tape W) := by
        have h : 2<(tape w).length := by rw [form,List.length_append,tape_len];simp
        have v' := V.dropLast h
        rw [form,List.dropLast_concat] at v'
        exact v'
      have BW : ∀ q∈B,q=0 ∨ q=1 ∨ 3≤q := by
        intro q h
        have M : q∈w := by rw [whole,←split];exact List.mem_append_left _ (List.mem_append_right _ h)
        obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem M
        rcases ok j hj with z|e|P
        · exact .inl z
        · exact .inr (.inl e)
        · exact .inr (.inr P.1)
      rw [form,tag,if_neg (by omega : p≠1)] at V ⊢
      have c : Raw.case (tape W++[nodeRow p (3+W.length)])=.limit := by rw [tape,case_node,if_neg (by omega)]
      have run := node_step (Y:=tape W) (a:=p) (by simpa only [tape_len,show 3+W.length=W.length+2+1 by omega] using V) p3 (by rw [tape_len];omega) m
      rw [show (tape W).length+1=3+W.length by rw [tape_len];omega] at run
      rw [run,step,last]
      simp only [if_neg (not_lt.mpr p3),Option.map_some]
      have addr : (tape U).length=p-1 := by rw [tape_len];omega
      have tTake : (tape W).take (p-1)=tape U := by rw [entire,←addr,List.take_left]
      have tDrop : (tape W).drop (p-1)=rows p B := by rw [entire,←addr,List.drop_left]
      rw [tTake,tDrop,←rows_blocks p3 B BW]
      change some (tape U++rows p (blocks p B (2^(m+1))))=some (tape (U++blocks p B (2^(m+1))))
      simp only [tape,rows_append,List.append_assoc,show 3+U.length=p by omega]

theorem move_valid {w z : Word} (ok : Allowed w) {m : ℕ} (h : step w m=some z) : Allowed z := by
  have r:= move ok m
  rw [h,Option.map_some] at r
  exact valid_iff.mp (raw_call_valid (valid_iff.mpr ok) r)

#print axioms valid_iff
#print axioms move
#print axioms move_valid
end LogicUnity.CrossRepo.DotCrossRootJunkWord

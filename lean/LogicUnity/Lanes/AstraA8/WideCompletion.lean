import LogicUnity.Lanes.AstraA8.WideCopy

/-! Compute the entire M schedule on its ordinary copy C. Every chain is
read in C, even when the suffix D has already grown. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open LogicUnity.Lanes.AstraA9
variable {P Q C D : Pat} {r : R} {i j k n x y z : ℕ}

open RawStableSweep RawCompletionLocality RawSpineCompletion

def names (C : Pat) (r : R) := (inserted C (gapLo r) (gapHi r)).reverse

theorem names_sorted (v : Valid C) (b : gapHi r≤C.length) :
    (inserted C (gapLo r) (gapHi r)).insertionSort (·≤·)=names C r := by
  have a := inserted_desc v (lo:=gapLo r) b
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort ..) _
    ((List.perm_insertionSort ..).trans (List.reverse_perm _).symm)
  exact List.pairwise_reverse.mpr (a.1.imp (fun h=>Nat.le_of_lt h))

theorem no_names (u : RowAt i r) : compBlock r i []=[r] := by
  have len := u.step_fits
  have ne : r.1.drop r.2≠[] := by simp;omega
  have h : r.1.dropLast++[i+1]=r.1 := by
    have e := row_split_last u
    conv => lhs;rw [e]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    rw [List.append_assoc];exact e.symm
  have g := List.dropLast_append_of_ne_nil (l':=r.1.take r.2) ne
  rw [List.take_append_drop] at g
  change [(r.1.take r.2++[]++(r.1.drop r.2).dropLast++[i+1],r.2)]=[r]
  rw [List.append_nil,←g,h]

theorem faces (r : R) (i : ℕ) (T : Row) :
    let face := fun j d => (r.1.take r.2 ++ T.take j ++ (r.1.drop r.2).dropLast ++
      List.range' (i+1) d,r.2+j)
    compBlock r i T = (List.range T.length).map (fun k=>face (k+1) (k+1)) ++
      [face T.length (T.length+1)] := by
  simp only [compBlock,completedCore,List.take_length,Nat.add_assoc]

/-- Process the row at i in front of an already expanded suffix. -/
def put (r : R) (i : ℕ) (T : Row) (D : Pat) :=
  compBlock r i T ++ D.map (mapRow (sh (i+1) T.length))

theorem complete_at (v : Valid C) (idx : k<C.length) (s : suitable C[k].1=true) (D : Pat) :
    fullcomp (C.take (k+1)++D) (k+1) =
      C.take k ++ put C[k] (k+1) (names C C[k]) D := by
  let r := C[k]
  let B := C.take (k+1)++D
  have u : RowAt (k+1) r := v.rows k idx
  have bound : gapHi r≤k := Nat.le_of_lt_succ (gap_bounds u s).2.1
  have eq : C.take (k+1)=B.take (k+1) := by
    simp [B,Nat.min_eq_left (show k+1≤C.length by omega)]
  have atK : B[k]?=some r := (lookup_same eq (by omega : k<k+1)).symm.trans
    (List.getElem?_eq_getElem idx)
  have keep : B.take k=C.take k := by
    simpa only [List.take_take,Nat.min_eq_left (by omega : k≤k+1)] using
      congrArg (List.take k) eq.symm
  have tail : B.drop (k+1)=D := by
    have len : (C.take (k+1)).length=k+1 := by simp;omega
    exact len ▸ List.drop_left (l₁:=C.take (k+1)) (l₂:=D)
  let T := inserted C (gapLo r) (gapHi r)
  have clean : inserted B (gapLo r) (gapHi r)=T := by
    unfold T inserted
    rw [chain_same eq v idx _ _ _ (by omega : gapHi r≤k+1)]
  have raw : fullcomp B (k+1)=comp B (k+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,atK]
    exact congrArg (comp B (k+1)) clean
  rw [raw]
  change comp B (k+1) T=C.take k++put r (k+1) T.reverse D
  by_cases nil : T=[]
  · rw [nil]
    have ident : sh (k+1+1) 0=id := by funext x;simp [sh]
    have mid : mapRow id=id := by funext t;simp [mapRow]
    change B=_
    rw [put,List.reverse_nil,no_names u,List.length_nil,ident,mid,List.map_id,←List.append_assoc]
    exact congrArg (· ++ D) (List.take_succ_eq_append_getElem idx)
  have ord : T.insertionSort (·≤·)=T.reverse := names_sorted v (by omega : gapHi r≤C.length)
  rw [splice_relation _ atK nil,ord,splice,keep,tail,put,List.append_assoc]
  unfold laterRow; rw [bump_eq];rfl

def expand (C : Pat) : ℕ → Pat → Pat
  | 0,D => D
  | k+1,D =>
    let r := C.getD k ([],0)
    expand C k (if suitable r.1 then put r (k+1) (names C r) D else r::D)

def finish (C : Pat) := expand C C.length []

theorem schedule_eq (v : Valid C) (h : k≤C.length) (D : Pat) :
    (schedule C k).foldl (fun X j=>fullcomp X (j+1)) (C.take k++D)=expand C k D := by
  induction k generalizing D with
  | zero => simp [schedule,expand]
  | succ k ih =>
    have idx : k<C.length := h
    rw [schedule_succ,List.foldl_append,expand,List.getD_eq_getElem _ _ idx]
    by_cases s : suitable C[k].1=true
    · rw [if_pos s,if_pos s,List.foldl_cons,List.foldl_nil,complete_at v idx s]
      exact ih idx.le _
    rw [if_neg s,if_neg s,List.foldl_nil,List.take_succ_eq_append_getElem idx,List.append_assoc]
    exact ih idx.le _

theorem finish_copy (v : Valid P) (e : copied P=some C) :
    M P=some (finish C) ∧ Valid (finish C) ∧ Stable (finish C) := by
  have run : M P=some (finish C) := by
    rw [M,e,Option.map_some]
    have a := schedule_eq (copied_valid v e) le_rfl []
    rw [List.take_length,List.append_nil] at a
    exact congrArg some a
  exact ⟨run,M_valid v run,M_stabilizes v run⟩

theorem M_iff (v : Valid (P++[r])) (size : 2≤P.length) :
    M (P++[r])=some Q ↔ 0<cutLo r ∧ Supports (allowed r) (spanRows P r) ∧
      Q=finish (image P r) := by
  constructor
  · intro run
    have e := run
    unfold M at e
    obtain ⟨C,c,_⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨p,s,rfl⟩ := (copy_iff v size).mp c
    exact ⟨p,s,Option.some.inj (run.symm.trans (finish_copy v c).1)⟩
  rintro ⟨p,s,rfl⟩
  exact (finish_copy v ((copy_iff v size).mpr ⟨p,s,rfl⟩)).1

#print axioms names_sorted
#print axioms no_names
#print axioms faces
#print axioms complete_at
#print axioms schedule_eq
#print axioms finish_copy
#print axioms M_iff
end LogicUnity.Lanes.AstraA8.Wide

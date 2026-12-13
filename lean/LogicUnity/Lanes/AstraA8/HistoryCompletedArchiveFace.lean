import LogicUnity.Lanes.AstraA8.HistoryCompletedArchiveWindow

/-! Pointwise lookup through completion. It does not
materialize the completed rows and works when the
queried cut lands strictly inside a completion packet. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {B C H : Pat} {r : R} {i k x : ℕ} {T : Row}

def packetWidth (C : Pat) (r : R) : ℕ :=
  if suitable r.1 then (names C r).length+1 else 1

def sweepOldAt (C : Pat) (B : Pat) (k x : ℕ) : Bool :=
  match B with
  | [] => false
  | r::B =>
    if k < packetWidth C r then
      r.1.contains x || (suitable r.1 && ((names C r).take (k+1)).contains x)
    else sweepOldAt C B (k-packetWidth C r) x

theorem compBlock_length : (compBlock r i T).length=T.length+1 := by
  rw [comp_faces]
  simp

theorem compBlock_getD_old (row : RowAt i r) (old : x < i+1) :
    x∈((compBlock r i T).getD k ([],0)).1 ↔
      k≤T.length ∧ (x∈r.1 ∨ x∈T.take (k+1)) := by
  by_cases lo : k<T.length
  · have within : k < (compBlock r i T).length := by rw [compBlock_length];omega
    rw [List.getD_eq_getElem _ _ within]
    have e : (compBlock r i T)[k]=evenFace r i T k := by
      have l : k<((List.range T.length).map (evenFace r i T)).length := by simpa using lo
      simp [comp_faces,List.getElem_append_left l]
    rw [e,evenFace,mem_face_old_iff row old, and_iff_right lo.le]
  have ge : T.length≤k := le_of_not_gt lo
  rw [comp_faces,List.getD_append_right _ _ _ _ (by simpa using ge)]
  change x∈([lastFace r i T].getD (k-((List.range T.length).map (evenFace r i T)).length) ([],0)).1 ↔ _
  simp only [List.length_map,List.length_range]
  rcases eq_or_lt_of_le ge with rfl|after
  · simp only [Nat.sub_self,List.getD_cons_zero,le_refl,true_and,lastFace,completedCore]
    have all : T.take (T.length+1)=T := List.take_of_length_le (by omega)
    simpa only [List.take_length,all] using (mem_face_old_iff (T:=T) row old T.length (T.length+1))
  have later : 1≤k-T.length := by omega
  rw [List.getD_eq_default _ _ (by simpa using later)]
  simp [show ¬k≤T.length by omega]

private theorem getD_shift_old (old : x < i+1) (d : ℕ) :
    x∈((B.map (mapRow (sh (i+1) d))).getD k ([],0)).1 ↔ x∈(B.getD k ([],0)).1 := by
  have e : (B.map (mapRow (sh (i+1) d))).getD k ([],0)=mapRow (sh (i+1) d) (B.getD k ([],0)) := by
    have zero : ([],0)=mapRow (sh (i+1) d) ([],0) := rfl
    conv_lhs => rw [zero]
    exact List.getD_map ..
  rw [e]
  have eq := uses_shift_old (B:=[B.getD k ([],0)]) (T:=List.replicate d 0) old
  simpa [UsesName] using eq

/-- Exact low fields at each physical face of the
completed suffix. Any missing point beyond its length
returns false. Different length packet families are
not treated as pointwise equal. -/
theorem sweepOldAt_iff (old : x < i+1)
    (loc : ∀ j (hj : j<B.length),RowAt (i+j) B[j]) :
    sweepOldAt C B k x=true ↔ x∈((sweep C i B []).getD k ([],0)).1 := by
  induction B generalizing i k with
  | nil => simp [sweepOldAt,sweep,List.getD]
  | cons r B ih =>
    have row : RowAt i r := loc 0 (by simp)
    have rest : ∀ j (hj : j<B.length),RowAt (i+1+j) B[j] := by
      intro j hj
      have there := loc (j+1) (by simp;omega)
      change RowAt (i+(j+1)) B[j] at there
      convert there using 1; omega
    simp only [sweepOldAt,sweep,place]
    by_cases suit : suitable r.1=true
    · simp only [packetWidth,suit,if_true,Bool.true_and,put]
      by_cases inPacket : k < (names C r).length+1
      · rw [if_pos inPacket,List.getD_append _ _ _ _ (by rwa [compBlock_length])]
        rw [compBlock_getD_old row old,and_iff_right (by omega),Bool.or_eq_true,
          List.contains_iff_mem,List.contains_iff_mem]
      rw [if_neg inPacket,List.getD_append_right _ _ _ _ (by rw [compBlock_length];omega),compBlock_length,
        getD_shift_old old]
      exact ih (by omega) rest
    have off := Bool.eq_false_iff.mpr suit
    simp only [packetWidth,off,Bool.false_and,Bool.or_false]
    cases k with
    | zero => simp
    | succ k =>
      simpa using (ih (i:=i+1) (k:=k) (by omega) rest)

theorem finish_oldAt_iff (v : Valid (H++B)) (st : Stable H) (old : x≤H.length) :
    sweepOldAt (H++B) B k x=true ↔ x∈((finish (H++B)).getD (H.length+k) ([],0)).1 := by
  rw [finish_block v st,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
  apply sweepOldAt_iff (by omega)
  intro j hj
  have there := v.rows (H.length+j) (by simp;omega)
  rw [List.getElem_append_right (by omega)] at there
  simp only [Nat.add_sub_cancel_left] at there
  convert there using 1; omega

/-- Jump over each packet at its actual width. On
an overlap, only the rightmost selected face is
needed for all its old fields. -/
def sweepOldWindow (C : Pat) (B : Pat) (lo hi x : ℕ) : Bool :=
  match B with
  | [] => false
  | r::B =>
    let w := packetWidth C r
    (decide (lo<hi ∧ lo<w) &&
      (r.1.contains x || (suitable r.1 && ((names C r).take (min hi w)).contains x))) ||
        sweepOldWindow C B (lo-w) (hi-w) x

theorem sweepOldWindow_iff {lo hi : ℕ} :
    sweepOldWindow C B lo hi x=true ↔
      ∃ k, lo≤k ∧ k<hi ∧ sweepOldAt C B k x=true := by
  induction B generalizing lo hi with
  | nil => simp [sweepOldWindow,sweepOldAt]
  | cons r B ih =>
    let w := packetWidth C r
    change (decide (lo<hi ∧ lo<w) &&
      (r.1.contains x || (suitable r.1 && ((names C r).take (min hi w)).contains x)) ||
        sweepOldWindow C B (lo-w) (hi-w) x)=true ↔ _
    rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨⟨a,b⟩,hit⟩|⟨k,lower,upper,found⟩)
      · have cap : lo<min hi w := by omega
        refine ⟨min hi w-1,by omega,by omega,?_⟩
        simp only [sweepOldAt]
        have before : min hi w-1<packetWidth C r := by change _<w;omega
        rw [if_pos before,Nat.sub_add_cancel (by omega)]
        exact hit
      refine ⟨k+w,by omega,by omega,?_⟩
      simp only [sweepOldAt,show ¬ k+w<packetWidth C r by change ¬k+w<w;omega,if_false]
      change sweepOldAt C B (k+w-w) x=true
      simpa using found
    rintro ⟨k,lower,upper,hit⟩
    simp only [sweepOldAt] at hit
    by_cases first : k<w
    · rw [if_pos (show k<packetWidth C r from first)] at hit
      left
      refine ⟨⟨by omega,by omega⟩,?_⟩
      rw [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hit ⊢
      exact hit.imp_right (fun ⟨su,mem⟩=>⟨su,List.contains_iff_mem.mpr ((List.take_sublist_take_left (show k+1≤min hi w by omega)).subset (List.contains_iff_mem.mp mem))⟩)
    right
    rw [if_neg (show ¬k<packetWidth C r from first)] at hit
    exact ⟨k-w,by omega,by omega,hit⟩

def completionArchiveGuard (C B : Pat) (Δ : List ℕ) (L : Finset ℕ)
    (head lo hi : ℕ) : Bool :=
  !(Δ.any fun x=>decide (Unbounded.dormantBelow Δ L head x) && sweepOldWindow C B lo hi x)

/-- Exact dormant-archive guard for any physical
cut interval in the completed suffix. In particular
neither endpoint needs to be a writer boundary.
The queried head is old, so no newly generated
owner is an eligible dormant receipt. -/
theorem completionArchiveGuard_iff {Δ : List ℕ} {L : Finset ℕ} {r : R}
    (v : Valid (H++B)) (st : Stable H) (head : hd r≤H.length+1)
    (lo : H.length+1≤cutLo r) :
    completionArchiveGuard (H++B) B Δ L (hd r)
      (cutLo r-(H.length+1)) (cutHi r-(H.length+1))=true ↔
      Unbounded.archiveDormantGuard Δ L (hd r) (finish (H++B)) r=true := by
  rw [Unbounded.archiveDormantGuard_iff]
  unfold completionArchiveGuard
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  apply Iff.not
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,_,hit⟩
    rw [Bool.and_eq_true] at hit
    obtain ⟨dorm,occurs⟩ := hit
    have dx := decide_eq_true_eq.mp dorm
    obtain ⟨k,lower,upper,lookup⟩ := sweepOldWindow_iff.mp occurs
    have md := (finish_oldAt_iff (k:=k) v st (show x≤H.length by have := dx.2.1;omega)).mp lookup
    have bound : H.length+k<(finish (H++B)).length := by
      by_contra! off
      rw [List.getD_eq_default _ _ off] at md
      exact List.not_mem_nil md
    rw [List.getD_eq_getElem _ _ bound] at md
    have sp := (Unbounded.span_member_iff_index (K:=finish (H++B)) (r:=r) (by omega : 0<cutLo r)).mpr
      ⟨H.length+k,bound,rfl,by omega,by omega⟩
    exact ⟨_,sp,x,md,dx,dx.2.1⟩
  · rintro ⟨s,ms,x,m,dx,lt⟩
    obtain ⟨j,hj,eq,above,below⟩ := (Unbounded.span_member_iff_index (by omega : 0<cutLo r)).mp ms
    let k := j-H.length
    have age : x≤H.length := by omega
    refine ⟨x,dx.2.2.1,?_⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true_eq.mpr dx,sweepOldWindow_iff.mpr
      ⟨k,by dsimp [k];omega,by dsimp [k];omega,(finish_oldAt_iff v st age).mpr ?_⟩⟩
    have e : H.length+k=j := by dsimp [k];omega
    rw [e,List.getD_eq_getElem _ _ hj,eq]
    exact m

#print axioms compBlock_getD_old
#print axioms sweepOldAt_iff
#print axioms finish_oldAt_iff
#print axioms completionArchiveGuard_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

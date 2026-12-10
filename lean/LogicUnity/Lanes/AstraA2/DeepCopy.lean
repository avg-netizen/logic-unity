import LogicUnity.Lanes.AstraA2.ScopedRange

namespace LogicUnity.Lanes.AstraA2.DeepCopy
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- An enclosing marker, then a fresh owner and a unit on that owner. -/
def frame (l : U5) : U5 := .tr .nil (.child .nil (.unit .nil l))
def frames : ℕ → U5 → U5
  | 0,l => l
  | n+1,l => frame (frames n l)

theorem frames_wf {l : U5} (h : WfF5 l) : ∀ d, WfF5 (frames d l)
  | 0 => h
  | d+1 => .tr .nil (.child .nil (.unit .nil (frames_wf h d)))

def chainRows (x : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => [([x,x+1,x+2,x+3,x+4],2), nodeRow (x+3) (x+4), ([x+3,x+4,x+5,x+6],1)]
      ++ chainRows (x+3) n

theorem enc_frames (d x : ℕ) (l : U5) : enc5 (frames d l) (x+2) x (x+1) (x+3) =
    chainRows x d ++ enc5 l (x+3*d+2) (x+3*d) (x+3*d+1) (x+3*d+3) := by
  induction d generalizing x with
  | zero => simp [frames,chainRows]
  | succ n ih =>
    simp only [frames,frame,enc5,size5,Nat.add_zero,List.nil_append,chainRows]
    rw [show x+3+1+1 = (x+3)+2 by omega,show x+3+1+1+1 = (x+3)+3 by omega,ih]
    simp [show x+3+3*n = x+3*(n+1) by omega]

def pre (d : ℕ) := beforeMarker ++ chainRows 3 d
def top (d n : ℕ) := placed (frames d (AstraA.markers n))
def marker (d : ℕ) := 6+3*d

theorem split_top (d n : ℕ) : pat5 (top d n) = pre d ++
    enc5 (AstraA.markers n) (3+3*d+2) (3+3*d) (3+3*d+1) (3+3*d+3) := by
  change beforeMarker ++ enc5 (frames d (AstraA.markers n)) (3+2) 3 (3+1) (3+3) = _
  rw [enc_frames]; simp [pre,List.append_assoc]

private theorem chain_len (x d : ℕ) : (chainRows x d).length = 3*d := by
  induction d generalizing x with
  | zero => rfl
  | succ n ih => simp [chainRows,ih]; omega

def localTail (d : ℕ) := pat5 (top d 1) ++ [nodeRow (marker d) (marker d+2)]
def external (d : ℕ) := pat5 (top d 1) ++ [(Outer.request 3 4 5 (marker d) (marker d+2),3)]

theorem E_localTail (d m : ℕ) : E (localTail d) m = some (pat5 (top d (2^m))) := by
  rw [localTail,E_concat,fromEnd_nodeRow (by simp [marker]),split_top,split_top]
  rw [show marker d = 3+3*d+3 by unfold marker; omega,
    Eiter_block5 (pre := pre d) (by simp [pre,beforeMarker,base,chain_len]; omega) (by omega)
      (by omega) (by omega) (by omega),double_markers,one_mul]

private theorem stable_top (d n : ℕ) : Stable (pat5 (top d n)) := by
  have h := stable_graft (R := []) (stable_of_local (by decide)) (top_placed (frames_wf (wf_markers n) d))
  simpa [top,pat5,graft,base] using h

theorem M_external (d : ℕ) : M (external d) = some (localTail d) := by
  let mid := [([3,4,5,6],1)] ++ chainRows 3 d ++
    enc5 (AstraA.markers 1) (3+3*d+2) (3+3*d) (3+3*d+1) (3+3*d+3)
  have sp : pat5 (top d 1) = (base ++ [nodeRow 0 3]) ++ [nodeRow 3 4] ++ mid := by
    rw [split_top]; simp [pre,beforeMarker,mid,List.append_assoc]
  have h := Outer.copied_outer (pre := base ++ [nodeRow 0 3]) (block := [nodeRow 3 4]) (mid := mid)
    (x := 3) (y := 4) (c := 5) (a := marker d) (j := marker d+2) (by decide) (by decide)
    (by unfold marker; omega) (by omega) rfl rfl (by simp [base]; omega) (by decide)
  have rename : mapRow (Raw.sub 3 (marker d) (marker d+2-4)) (nodeRow 3 4) =
      nodeRow (marker d) (marker d+2) := by simp [mapRow,Raw.sub,nodeRow,marker]; omega
  apply M_of_triv
  · simpa only [external,localTail,sp,List.map_cons,List.map_nil,rename] using h
  · have H := stable_append_unsuitable (stable_top d 1) (r := nodeRow (marker d) (marker d+2))
      (by simp [marker,nodeRow,suitable])
    intro r hr hs
    simpa [localTail] using H [] r hr hs

private theorem frame_ge (l : U5) : op5 l 0 ≤ op5 (frame l) 0 := by
  change op5 l 0 ≤ MH (op5 .nil) (ω^((0 : O)+ω^(op5 l 0))) 0
  rw [zero_add]
  have inc : StrictMono (fun t : O => MH (op5 .nil) t 0) := fun _ _ h => MH_strict (lt_op5 _) _ h
  exact ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)).trans inc.le_apply

private theorem frame_rung (d n : ℕ) : action n 0 ≤ t5 (top d n) := by
  have lower : action n 0 ≤ op5 (frames d (AstraA.markers n)) 0 := by
    induction d with
    | zero => simp [frames,op_markers]
    | succ d ih => exact ih.trans (frame_ge _)
  rw [top,placed,t5_place5]
  exact lower.trans ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))

theorem rank_localTail (d : ℕ) : HasRankRaw (localTail d) siblingOrdinal := by
  let f := fun m : ℕ => t5 (top d (2^(m+1)))
  have eq : (⨆ m, f m) = siblingOrdinal := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (u5_bound _).1.le
    · apply Ordinal.iSup_le
      intro n
      have hn : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      exact (((action_strict 0).monotone hn).trans (frame_rung d _)).trans (Ordinal.le_iSup f n)
  rw [← eq]
  apply HasRankRaw.lim f _ _ (fun m => E_localTail d (m+1))
    (fun m => raw_theorem_J5 (top_placed (frames_wf (wf_markers _) d)))
  rw [localTail,pat5,case_node,if_neg (by simp [marker])]

theorem rank_external (d : ℕ) : HasRankRaw (external d) siblingOrdinal := by
  have h := M_external d
  apply HasRankRaw.trans _ h (rank_localTail d)
  have cp : copied (external d) ≠ none := by intro e; rw [M,e] at h; contradiction
  rw [Raw.case,if_neg (by simp [external,pat5,base]),if_neg cp,external,kind_concat (by simp [pat5,base])]
  rfl

end LogicUnity.Lanes.AstraA2.DeepCopy

#print axioms LogicUnity.Lanes.AstraA2.DeepCopy.E_localTail
#print axioms LogicUnity.Lanes.AstraA2.DeepCopy.M_external
#print axioms LogicUnity.Lanes.AstraA2.DeepCopy.rank_external

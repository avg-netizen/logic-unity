import LogicUnity.Lanes.AstraA6.BOFossilPacketPositions
import LogicUnity.Lanes.AstraA6.RawCompletionSpans

/-! The position of a packet can be found from the raw tape.
Above the common small head, a row in a packet can point
backwards past its start only at the fixed fossil owner. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def fossilOrigin (a start i : ℕ) (P : Pat) : Option ℕ :=
  ((fossilPositions a start P).filter (·≤start+i)).getLast?

private theorem fossilPositions_lt {a start : ℕ} {P : Pat} {x : ℕ}
    (h : x∈fossilPositions a start P) : x<start+P.length := by
  induction P generalizing start with
  | nil=>contradiction
  | cons r P ih=>
    simp only [fossilPositions] at h
    split at h
    · rcases List.mem_cons.mp h with e|rest
      · simp only [e,List.length_cons]; omega
      · have H := ih rest
        simp only [List.length_cons]; omega
    · have H := ih h
      simp only [List.length_cons]; omega

private theorem FossilPacketMode.front_addresses_local (g : FossilPacketMode)
    {d a v : ℕ} {r : Row × ℕ} (hr : r∈g.front d a v) {x : ℕ} (hx : x∈r.1) :
    x≤d+2 ∨ x=a ∨ v≤x := by
  cases g <;>
    simp [FossilPacketMode.front,anchorOnlyBlock,templateBlocks,templateBlock,templateRows,
      escapeLink,escapeRollFive,escapeAnchor] at hr
  all_goals
    rcases hr with rfl|rfl|rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem fossilPositions_packet_one (g : FossilPacketMode) {d a v : ℕ} {T : Pat}
    (D : d+2<a) (V : a<v) (H : TerminalTail d v T) :
    fossilPositions a v (g.front d a v++T)=[v] := by
  have z := FossilPackets.mark_positions_add (g:=g) (d:=d) (a:=a) (start:=v)
    (FossilPackets.nil : FossilPackets g d a v []) D
    (by simpa only [List.length_nil,add_zero] using V) (by simpa only [List.length_nil,add_zero] using H)
  simpa only [List.nil_append,List.length_nil,add_zero,fossilPositions] using z

theorem FossilPackets.local_to_origin {g : FossilPacketMode} {d a start : ℕ} {S : Pat}
    (H : FossilPackets g d a start S) (D : d+2<a) (A : a<start) :
    ∀ i<S.length,∃ v,v≤start+i ∧ fossilOrigin a start i S=some v ∧
      ∀ x∈(S.getD i ([],0)).1,x≤d+2 ∨ x=a ∨ v≤x := by
  induction H with
  | nil=>simp
  | @add S T old clean ih=>
    let v := start+S.length
    let U := g.front d a v++T
    have av : a<v := A.trans_le (Nat.le_add_right _ _)
    have mark : fossilPositions a v U=[v] := fossilPositions_packet_one g D av clean
    intro i il
    by_cases iS : i<S.length
    · obtain ⟨u,le,orig,loc⟩ := ih i iS
      refine ⟨u,le,?_,?_⟩
      · unfold fossilOrigin at orig ⊢
        rw [fossilPositions_append,show start+S.length=v from rfl,mark,
          List.filter_append,List.filter_cons,List.filter_nil,if_neg (by
            simp only [decide_eq_true_eq]
            change ¬start+S.length≤start+i
            omega),List.append_nil]
        exact orig
      · rw [List.getD_append _ _ _ _ iS]
        exact loc
    · have sv : v≤start+i := by dsimp [v]; omega
      refine ⟨v,sv,?_,?_⟩
      · unfold fossilOrigin
        rw [fossilPositions_append,show start+S.length=v from rfl,mark,List.filter_append,
          List.filter_cons,List.filter_nil,if_pos (by simpa only [decide_eq_true_eq] using sv)]
        simp
      · intro x hx
        have J : i-S.length<U.length := by
          change i<(S++U).length at il
          rw [List.length_append] at il
          omega
        have hrow : (U.getD (i-S.length) ([],0))∈U := by
          rw [List.getD_eq_getElem _ _ J]
          exact List.getElem_mem J
        rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt iS)] at hx
        rcases List.mem_append.mp hrow with front|rest
        · exact g.front_addresses_local front hx
        · exact ((clean _ rest).2 x hx).imp id Or.inr

/-- An actual predecessor exiting its current fossil packet can only
    enter the common small head or the fixed fossil owner. -/
theorem FossilPackets.completion_exit_portals {g : FossilPacketMode} {d a start : ℕ} {S P : Pat}
    (H : FossilPackets g d a start S) (D : d+2<a) (A : a<start)
    (sz : P.length+1=start) {i : ℕ} (il : i<S.length) :
    ∃ v, fossilOrigin a start i S=some v ∧
      let x := completionPredecessor (P++S) (start+i)
      x<v → x≤d+2 ∨ x=a := by
  obtain ⟨v,_,mark,loc⟩ := H.local_to_origin D A i il
  refine ⟨v,mark,?_⟩
  have ix : start+i-1=P.length+i := by omega
  have e : (P++S).getD (start+i-1) ([],0)=S.getD i ([],0) := by
    rw [ix,List.getD_append_right _ _ _ _ (by omega),show P.length+i-P.length=i by omega]
  let xs := (S.getD i ([],0)).1
  have hpred : completionPredecessor (P++S) (start+i)=fromEnd xs 3 := by
    unfold completionPredecessor
    rw [e]
  change completionPredecessor (P++S) (start+i)<v →
    completionPredecessor (P++S) (start+i)≤d+2 ∨ completionPredecessor (P++S) (start+i)=a
  rw [hpred]
  intro y
  by_cases h : xs.length-3<xs.length
  · have mem : fromEnd xs 3∈xs := by
      rw [fromEnd,List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    exact (loc _ mem).elim Or.inl (fun R=>R.elim Or.inr (fun R=>(y.not_ge R).elim))
  · unfold fromEnd
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.length≤xs.length-3)]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPackets.local_to_origin

#print axioms LogicUnity.Lanes.AstraA6.FossilPackets.completion_exit_portals

import LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocks
import LogicUnity.Lanes.AstraA8.HistoryRootPaddedRankExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆ P₉)
set_option maxHeartbeats 1500000

def blockNative : Pat := [nodeRow 3 7]
def blockPadded : Pat := [nodeRow 0 7,nodeRow 0 8,nodeRow 3 9]
def blockPlace := retargetOwner id 6 9

/-- The move acts badly on unused coordinates 4 and 5.
It is a legal literal sparse move on all actual support.
Its old archive is replaced and its native caller is
shifted from 7 to 10, while the receiver's is at 12. -/
def blockMove (x : ℕ) : ℕ := if x≤3 then x else if x<7 then 0 else x+3

private theorem node_block_move : SparseMove [3] 7 blockPadded blockMove := by
  have support : ∀ {x},Names [3] 7 blockPadded x → x≤3 ∨ 7≤x := by
    rintro x (a|b|c|⟨t,mt,mx⟩)
    · exact .inl (by omega)
    · simp only [List.mem_singleton] at b
      omega
    · exact .inr c
    · have all : ∀ r∈blockPadded, ∀ i∈r.1, i≤3 ∨ 7 ≤ i := by decide
      exact all _ mt _ mx
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x le;unfold blockMove;rw [if_pos (by omega)]
  · intro d
    rw [show blockMove 7=10 by decide]
    unfold blockMove
    rw [if_neg (by omega),if_neg (by omega)]
    omega
  intro x y hx hy xy
  rcases support hx with a|a <;> rcases support hy with b|b <;> unfold blockMove <;>
    split_ifs <;> omega

theorem block_relocates_to_changed_saved_context :
    Worlds.Block Unbounded.Tape [3] 7 blockPadded ∧
    ¬ StrictMono blockMove ∧ A (P₉++blockPadded.map (mapRow blockMove)) := by
  have v : Unbounded.Tape (P₆++blockNative) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape (P₆++blockPadded) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have old : Valid P₆ := valid_iff_syntax.mpr (by decide)
  have idshadow : RoleShadow id P₆ P₆ := by
    refine ⟨fun _ _ a=>a,fun _ _=>rfl,?_⟩
    intro j hj
    rw [id,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj,role_eq_map (g:=id) (old.rows j hj) rfl]
    exact ⟨by omega,by simp [mapRow]⟩
  have gapsh : RoleShadow id P₆ (P₆++[nodeRow 0 7,nodeRow 0 8]) := by
    refine ⟨idshadow.mono,idshadow.fix,?_⟩
    intro j hj
    rw [id,Nat.add_sub_cancel,List.getD_append _ _ _ _ hj]
    exact ⟨by rw [List.length_append];omega,(idshadow.atRow j hj).2⟩
  have shadow := gapsh.extend_owner (r:=nodeRow 3 7) (s:=nodeRow 3 9) old (by decide)
  have sh : RoleShadow blockPlace (P₆++blockNative) (P₆++blockPadded) := shadow
  have roots : RootPadding blockPlace (P₆++blockNative) (P₆++blockPadded) := by
    intro j hj no
    have limit : j<9 := hj
    have slots : j=6 ∨ j=7 := by
      by_contra! rest
      rcases show j<6 ∨ j=8 by omega with small|rfl
      · exact no (j+1) (by omega) (by change j+1≤7;omega) (by
          change retargetOwner id 6 9 (j+1)=j+1
          rw [retarget_old (by omega)];rfl)
      exact no 7 (by decide) (by decide) (by decide)
    rcases slots with rfl|rfl
    · exact ⟨7,8,rfl⟩
    exact ⟨8,9,rfl⟩
  have fixed : ∀ x≤P₆.length,blockPlace x=x := by
    intro x small
    change retargetOwner id 6 9 x=x
    exact retarget_old small
  have cert : Worlds.Block Unbounded.Tape [3] (P₆.length+1) blockNative :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have cp := root_padded_block sh fixed v w roots cert
  have ur : Unbounded.Real [3] P₉ := Unbounded.Example.paid.tail.tail.tail.tail.tail.tail
  have moved : Unbounded.Tape (P₉++blockPadded.map (mapRow blockMove)) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have op := cp.2 _ (List.prefix_refl _) blockMove node_block_move P₉ (by decide) ur moved
  exact ⟨cp,fun m=> (by decide : ¬blockMove 3<blockMove 4) (m (by decide : 3<4)),op⟩

#print axioms block_relocates_to_changed_saved_context
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

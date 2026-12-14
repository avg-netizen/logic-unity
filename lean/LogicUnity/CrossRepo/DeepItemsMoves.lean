import LogicUnity.CrossRepo.DeepItemsCapture
import LogicUnity.CrossRepo.DeepItemsStability
import LogicUnity.CrossRepo.DeepItemsPair

namespace LogicUnity.CrossRepo.DeepItems
open LogicUnity.Lanes.AstraA3
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

private theorem unit_zero (o : Owner) (i : Items) :
    CopyStep (o.cursor.read (.unit i .nil)) (o.cursor.read (.node i i)) := by
  rw [Cursor.read_unit,Cursor.read_nil,Cursor.enter_front,Cursor.read_material]
  exact (Owner.Request.unit (o := o) (i := i)).raw [] (by rw [List.append_nil]; exact o.read_source i)

private theorem mark_zero (o : Owner) (s : Items) (l : Forest) :
    let c := o.cursor.enter .unit s.word
    CopyStep (c.read (.mark l .nil)) (c.read (.node l s)) := by
  let c := o.cursor.enter .unit s.word
  let j := c.addr l.word
  have hc : o.cut s < j := by dsimp [j,c,Cursor.addr]; rw [Cursor.enter_start]; unfold Owner.cut; omega
  let r := Owner.Request.mark j hc
  let p := o.cursor.read s
  let mid := Tag.unit.row o.cursor.e (o.cut s) :: l.word.emit c.e c.start
  have he : c.read l = (base ++ o.before) ++ material s o.parent o.idx ++ mid := by
    rw [Cursor.read_eq,← o.read_source]
    rw [show c.front = p ++ [Tag.unit.row o.cursor.e (o.cut s)] from o.cursor.enter_front ..]
    simp [p,mid,List.append_assoc]
  dsimp only
  rw [Cursor.read_mark,Cursor.read_nil,Cursor.enter_front,Cursor.read_material]
  exact r.raw mid he

private theorem copy_last (o : Owner) (s : Items) (l : Forest) (b : Body) :
    let c := o.cursor.enter .unit s.word
    let d := c.enter .mark l.word
    CopyStep (d.read (.copy b .nil)) (d.read (.node b s)) := by
  let c := o.cursor.enter .unit s.word
  let a := c.addr l.word
  let d := c.enter .mark l.word
  let j := d.addr b.word
  have hca : o.cut s < a := by dsimp [a,c,Cursor.addr]; rw [Cursor.enter_start]; unfold Owner.cut; omega
  have haj : a < j := by dsimp [j,d,Cursor.addr]; rw [Cursor.enter_start]; dsimp [a]; omega
  let r := Owner.Request.copy a j hca haj
  let p := o.cursor.read s
  let mid := Tag.unit.row o.cursor.e (o.cut s) ::
    (l.word.emit c.e c.start ++ Tag.mark.row c.e a :: b.word.emit d.e d.start)
  have he : d.read b = (base ++ o.before) ++ material s o.parent o.idx ++ mid := by
    rw [Cursor.read_eq,← o.read_source,show d.front = c.read l ++ [Tag.mark.row c.e a] from c.enter_front ..,
      Cursor.read_eq,show c.front = p ++ [Tag.unit.row o.cursor.e (o.cut s)] from o.cursor.enter_front ..]
    simp [p,mid,List.append_assoc]
  dsimp only
  rw [Cursor.read_copy,Cursor.read_nil,Cursor.enter_front,Cursor.read_material]
  exact r.raw mid he

private theorem one_step {P Q : Pat} (hk : Raw.case P = .M) (hM : M P = some Q) :
    moves 1 P = some Q := by
  simp [moves,hk,hM]
private theorem of_copyStep {z} {s : Items} {u : Term z} {c : Cursor} {P : Pat}
    (cs : CopyStep P (c.read u)) (hc : Placed z s c) (hp : Stable c.front) :
    ∃ n, 0 < n ∧ moves n P = some (c.read u) :=
  ⟨1,Nat.one_pos,
    one_step cs.1 (M_of_triv cs.2 (fun r hr hs => by simpa using u.stable hc hp [] _ hr hs))⟩
/-- A move of the grammar is a positive number of actual M calls: one for the three
copy requests, four for the pair placed after a list. -/
theorem Term.Move.raw {z} {s : Items} {t u : Term z} (h : Term.Move s t u) {c : Cursor}
    (hc : Placed z s c) (hp : Stable c.front) :
    ∃ n, 0 < n ∧ moves n (c.read t) = some (c.read u) := by
  induction h generalizing c with
  | @node z s i k k' h ih =>
    simp only [Cursor.read_node]
    exact ih (hc.node i) (stable_enter_node (i.stable hc hp))
  | @unit s i l l' h ih =>
    simp only [Cursor.read_unit]
    exact ih (hc.unit i) (stable_enter_unit (i.stable hc hp))
  | @mark s l b b' h ih =>
    simp only [Cursor.read_mark]
    exact ih (hc.mark l) (stable_enter_mark hc (l.stable hc hp))
  | @deep s b k k' h ih =>
    simp only [Cursor.read_copy]
    exact ih (hc.copy b) (stable_enter_copy (b.stable hc hp))
  | @unit0 s i =>
    obtain ⟨o,rfl⟩ := hc.owner rfl
    exact of_copyStep (unit_zero o i) hc hp
  | @mark0 s l =>
    obtain ⟨o,rfl⟩ := hc.forest rfl
    exact of_copyStep (mark_zero o s l) hc hp
  | @copy s b =>
    obtain ⟨o,l,rfl⟩ := hc.body rfl
    exact of_copyStep (copy_last o s l b) hc hp
  | @om s i =>
    obtain ⟨o,rfl⟩ := hc.owner rfl
    exact ⟨4,by decide,Pair.four_moves o i hp⟩
  | @kf s =>
    obtain ⟨o,rfl⟩ := hc.forest rfl
    refine ⟨4,by decide,?_⟩
    have h := Pair.four_moves_forest o s hp
    rwa [← Cursor.read_unit_kf,Cursor.read_unit,Cursor.read_unit] at h
end LogicUnity.CrossRepo.DeepItems

#print axioms LogicUnity.CrossRepo.DeepItems.Term.Move.raw


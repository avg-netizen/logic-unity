import LogicUnity.CrossRepo.DeepItemsCapture
import LogicUnity.CrossRepo.DeepItemsStability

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

theorem Term.Move.raw_copy {z} {s : Items} {t u : Term z} (h : Term.Move s t u) {c : Cursor}
    (hc : Placed z s c) : CopyStep (c.read t) (c.read u) := by
  induction h generalizing c with
  | node h ih => simp only [Cursor.read_node]; exact ih (hc.node _)
  | unit h ih => simp only [Cursor.read_unit]; exact ih (hc.unit _)
  | mark h ih => simp only [Cursor.read_mark]; exact ih (hc.mark _)
  | unit0 => obtain ⟨o,rfl⟩ := hc.owner rfl; exact unit_zero ..
  | mark0 => obtain ⟨o,rfl⟩ := hc.forest rfl; exact mark_zero ..
  | copy => obtain ⟨o,l,rfl⟩ := hc.body rfl; exact copy_last ..
  | deep h ih => simp only [Cursor.read_copy]; exact ih (hc.copy _)

theorem Term.Move.raw {z} {s : Items} {t u : Term z} (h : Term.Move s t u) {c : Cursor}
    (hc : Placed z s c) (hp : Stable c.front) :
    Raw.case (c.read t) = .M ∧ M (c.read t) = some (c.read u) := by
  obtain ⟨hk,hm⟩ := h.raw_copy hc
  exact ⟨hk,M_of_triv hm (fun r hr hs => by simpa using u.stable hc hp [] _ hr hs)⟩

end LogicUnity.CrossRepo.DeepItems

#print axioms LogicUnity.CrossRepo.DeepItems.Term.Move.raw


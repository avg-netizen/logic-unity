import LogicUnity.CrossRepo.DeepItemsEncoding
import LogicUnity.CrossRepo.ForeignItemAtom

namespace LogicUnity.CrossRepo.DeepItems
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)

private theorem stable_cons_end {p : Pat} {r : Row × ℕ} (hp : Stable p)
    (h : ∀ rest, Triv ((p ++ [r]) ++ rest) r) : Stable (p ++ [r]) := by
  intro tail z hz hs
  rcases List.mem_append.1 hz with hm | hm
  · rw [List.append_assoc]; exact hp _ _ hm hs
  · obtain rfl := List.mem_singleton.1 hm; exact h _

theorem stable_enter_node {c : Cursor} {i : Term z} (hi : Stable (c.read i)) :
    Stable (c.enter .node i.word).front := by
  rw [Cursor.enter_front]
  by_cases hp : c.e.p = 0
  · apply stable_cons_end hi
    intro rest
    simp only [Tag.row,hp]
    apply triv_root
    simpa only [Cursor.read,List.append_assoc] using getD_one_base (c.extra i.word ++ [nodeRow 0 (c.addr i.word)] ++ rest)
  · exact stable_append_unsuitable hi (by simp [Tag.row,nodeRow,hp,suitable])

theorem stable_enter_unit {c : Cursor} {i : Items} (hi : Stable (c.read i)) :
    Stable (c.enter .unit i.word).front := by
  rw [Cursor.enter_front]; exact stable_append_unsuitable hi (by simp [Tag.row,suitable])

theorem stable_enter_mark {c : Cursor} {s : Items} {l : Forest}
    (hc : Placed .forest s c) (hl : Stable (c.read l)) :
    Stable (c.enter .mark l.word).front := by
  obtain ⟨o,rfl⟩ := hc.forest rfl
  let p := o.cursor.read s
  let a := o.cursor.addr s.word
  have hlen : p.length+1 = a := o.cursor.length_extra _
  have hlt : o.idx < a := by dsimp [a,Cursor.addr]; rw [o.start]; omega
  let r : Row × ℕ := ([o.parent,o.idx,a,a+1],1)
  let c := o.cursor.enter .unit s.word
  have fe : c.front = p ++ [r] := o.cursor.enter_front ..
  rw [Cursor.enter_front]
  apply stable_cons_end hl
  intro rest
  apply triv_T _ hlt
  change (((c.read l ++ [_]) ++ rest).getD (a-1) ([],0)) = r
  rw [Cursor.read_eq,fe,← hlen]
  simp [List.append_assoc,List.getD_eq_getElem?_getD]

theorem stable_enter_copy {c : Cursor} {b : Body} (hb : Stable (c.read b)) :
    Stable (c.enter .copy b.word).front := by
  rw [Cursor.enter_front]; exact stable_append_unsuitable hb (by simp [Tag.row,suitable])
theorem stable_stem {s : Items} {c : Cursor} (hc : Placed .items s c) {i : Items}
    (hi : Stable (c.read i)) : Stable (c.read (.unit i (.mark .nil .nil))) := by
  rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_nil]
  exact stable_enter_mark (hc.unit i) (by rw [Cursor.read_nil]; exact stable_enter_unit hi)
theorem Term.stable (t : Term z) {s : Items} {c : Cursor} (hc : Placed z s c) (hp : Stable c.front) :
    Stable (c.read t) := by
  induction t generalizing c s with
  | nil => rwa [Cursor.read_nil]
  | node i k hi hk =>
    rw [Cursor.read_node]; exact hk (hc.node i) (stable_enter_node (hi hc hp))
  | unit i l hi hl =>
    rw [Cursor.read_unit]; exact hl (hc.unit i) (stable_enter_unit (hi hc hp))
  | mark l b hl hb =>
    rw [Cursor.read_mark]; exact hb (hc.mark l) (stable_enter_mark hc (hl hc hp))
  | copy b k hb hk =>
    rw [Cursor.read_copy]; exact hk (hc.copy b) (stable_enter_copy (hb hc hp))

  | kf =>
    rw [Cursor.read_kf]
    exact stable_append_unsuitable
      (stable_enter_mark hc (by rw [Cursor.read_nil]; exact hp)) (by simp [suitable])
  | om i hi =>
    rw [Cursor.read_om]
    exact stable_append_unsuitable (stable_stem hc (hi hc hp)) (by simp [suitable])
  | omega =>
    obtain ⟨o,rfl⟩ := hc.owner rfl
    rw [Cursor.read_eq]
    exact LogicUnity.CrossRepo.ForeignItemAtom.stable o.toOld hp

end LogicUnity.CrossRepo.DeepItems

#print axioms LogicUnity.CrossRepo.DeepItems.Term.stable


import LogicUnity.CrossRepo.DeepRequestsPlacement

/-! Stability of every encoded term (generated from `DeepItemsStability`). The only
suitable rows are root nodes and markers; a request row, like a copy head, has even
length. Stability needs no owners, only the shape of a forest cursor. -/
namespace LogicUnity.CrossRepo.DeepRequests
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

/-- A forest cursor sits right after its unit row. -/
structure Shaped (z : Zone) (c : Cursor) : Prop where
  bound : c.Bounded
  forest : z = .forest → c.e.q < c.e.p ∧
    ∃ P : Pat, c.front = P ++ [([c.e.r,c.e.q,c.e.p,c.e.p+1],1)] ∧ P.length+1 = c.e.p

namespace Shaped

theorem enter {c : Cursor} (hc : c.Bounded) (h : Head) (w : FWord) (hz : z ≠ .forest) :
    Shaped z (c.enter h w) := ⟨c.bounded_enter _ _ hc,fun e => (hz e).elim⟩

theorem unit {c : Cursor} (hc : c.Bounded) (w : FWord) : Shaped .forest (c.enter .unit w) := by
  refine ⟨c.bounded_enter _ _ hc,fun _ => ⟨?_,base ++ c.extra w,?_,?_⟩⟩
  · exact hc.1.1.trans_le (c.addr_ge w)
  · rw [Cursor.enter_front]; rfl
  · exact c.length_extra w

theorem of_zoned {c : Cursor} (hc : Zoned z c) : Shaped z c := by
  refine ⟨hc.bound,fun hz => ?_⟩
  obtain ⟨o,s,rfl⟩ := hc.forest hz
  exact ⟨o.lt_cut s,base ++ o.cursor.extra s.word,by rw [Cursor.enter_front]; rfl,
    o.cursor.length_extra _⟩

end Shaped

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
    simp only [Head.row,hp]
    apply triv_root
    simpa only [Cursor.read,List.append_assoc] using
      getD_one_base (c.extra i.word ++ [nodeRow 0 (c.addr i.word)] ++ rest)
  · exact stable_append_unsuitable hi (by simp [Head.row,nodeRow,hp,suitable])

theorem stable_enter_even {c : Cursor} {t : Term z} (hi : Stable (c.read t)) {h : Head}
    (hh : h = .unit ∨ h = .copy ∨ ∃ r, h = .req r) : Stable (c.enter h t.word).front := by
  rw [Cursor.enter_front]
  apply stable_append_unsuitable hi
  rcases hh with rfl | rfl | ⟨r,rfl⟩ <;> simp [Head.row,reqRow,suitable]

theorem stable_enter_mark {c : Cursor} {l : Forest} (hc : Shaped .forest c)
    (hl : Stable (c.read l)) : Stable (c.enter .mark l.word).front := by
  obtain ⟨hlt,P,hf,hlen⟩ := hc.forest rfl
  rw [Cursor.enter_front]
  apply stable_cons_end hl
  intro rest
  apply triv_T _ hlt
  change (((c.read l ++ [_]) ++ rest).getD (c.e.p-1) ([],0)) = _
  rw [Cursor.read_eq,hf,← hlen]
  simp [List.append_assoc,List.getD_eq_getElem?_getD]

theorem stable_stem {c : Cursor} (hc : c.Bounded) {i : Items} (hi : Stable (c.read i)) :
    Stable (c.read (.unit i (.mark .nil .nil))) := by
  rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_nil]
  exact stable_enter_mark (Shaped.unit hc i.word)
    (by rw [Cursor.read_nil]; exact stable_enter_even hi (.inl rfl))

theorem Cursor.read_om (c : Cursor) (i : Items) :
    c.read (.om i) = c.read (.unit i (.mark .nil .nil)) ++
      [([c.addr i.word,c.addr i.word+1,c.addr i.word+2,c.addr i.word+3],1)] := by
  simp [Cursor.read_eq,Term.word,FWord.join,FWord.headed,FWord.empty,Cursor.addr,Head.row,Head.down,
    List.append_assoc,Nat.add_assoc]

theorem Cursor.read_unit_kf (c : Cursor) (i : Items) : c.read (.unit i .kf) = c.read (.om i) := by
  simp [Cursor.read_eq,Term.word,FWord.join,FWord.headed,FWord.empty,Cursor.addr,Head.row,Head.down,
    Head.push,List.append_assoc,Nat.add_assoc]

theorem Cursor.read_kf (c : Cursor) :
    c.read .kf = (c.enter .mark (Term.nil : Forest).word).front ++
      [([c.e.p,c.start,c.start+1,c.start+2],1)] := by
  simp [Cursor.read_eq,Cursor.enter,Term.word,FWord.join,FWord.headed,FWord.empty,Cursor.extra,
    Cursor.addr,Cursor.front,Head.row,Head.down,List.append_assoc,Nat.add_assoc]

theorem Term.stable (t : Term z) {c : Cursor} (hc : Shaped z c) (hp : Stable c.front) :
    Stable (c.read t) := by
  induction t generalizing c with
  | nil => rwa [Cursor.read_nil]
  | @node z i k hi hk =>
    rw [Cursor.read_node]
    exact hk (Shaped.enter hc.bound _ _ (fun h => Term.under_inner z (.inl h)))
      (stable_enter_node (hi hc hp))
  | @req z r i k hi hk =>
    rw [Cursor.read_req]
    exact hk (Shaped.enter hc.bound _ _ (by simp)) (stable_enter_even (hi hc hp) (.inr (.inr ⟨r,rfl⟩)))
  | unit i l hi hl =>
    rw [Cursor.read_unit]
    exact hl (Shaped.unit hc.bound _) (stable_enter_even (hi hc hp) (.inl rfl))
  | mark l b hl hb =>
    rw [Cursor.read_mark]
    exact hb (Shaped.enter hc.bound _ _ (by simp)) (stable_enter_mark hc (hl hc hp))
  | copy b k hb hk =>
    rw [Cursor.read_copy]
    exact hk (Shaped.enter hc.bound _ _ (by simp)) (stable_enter_even (hb hc hp) (.inr (.inl rfl)))
  | kf =>
    rw [Cursor.read_kf]
    exact stable_append_unsuitable
      (stable_enter_mark hc (by rw [Cursor.read_nil]; exact hp)) (by simp [suitable])
  | om i hi =>
    rw [Cursor.read_om]
    exact stable_append_unsuitable (stable_stem hc.bound (hi hc hp)) (by simp [suitable])

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.stable

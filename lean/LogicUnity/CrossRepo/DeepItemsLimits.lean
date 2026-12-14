import LogicUnity.CrossRepo.DeepItemsStability

namespace LogicUnity.CrossRepo.DeepItems
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)

namespace Cursor

theorem read_leaf (c : Cursor) (i : Term z) :
    c.read (.node i .nil) = c.read i ++ [nodeRow c.e.p (c.addr i.word)] := by
  rw [read_node,read_nil,enter_front]; rfl

private theorem rep_addr (c : Cursor) (step : Term z → Term z) (u : Word)
    (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) (n : ℕ) :
    c.addr (Term.rep step n i).word = c.addr i.word+u.size*n := by
  induction n with
  | zero => simp [Term.rep_zero]
  | succ n ih =>
    rw [Term.rep_succ,hs]
    change c.start+((Term.rep step n i).word.size+u.size) = _
    rw [← Nat.add_assoc,← addr,ih,Nat.mul_succ,Nat.add_assoc]

theorem read_join (c : Cursor) (step : Term z → Term z) (u : Word)
    (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) :
    c.read (step i) = c.read i ++ u.emit c.e (c.addr i.word) := by
  simp only [read_eq,hs,Word.join,addr,List.append_assoc]

private theorem read_rep (c : Cursor) (hc : c.Bounded) (step : Term z → Term z) (u : Word)
    (hu : 0 < u.size) (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) (n : ℕ) :
    c.read (Term.rep step n i) = c.read i ++
      (u.layout hu c.e c.start c.start_ge hc).blocks (c.addr i.word) n := by
  induction n with
  | zero => simp [Term.rep_zero,Layout.blocks]
  | succ n ih =>
    rw [Term.rep_succ,c.read_join _ _ hs,rep_addr _ _ _ hs,ih,Layout.blocks,List.append_assoc]
    rfl

private theorem leaf_family (c : Cursor) (hc : c.Bounded) (step : Term z → Term z) (u : Word)
    (hu : 0 < u.size) (hs : ∀ i, (step i).word = i.word.join u) (i t : Term z) (j : ℕ)
    (he : c.read t = c.read (step i) ++ [nodeRow (c.addr i.word) j]) :
    Raw.case (c.read t) = .limit ∧
    ∀ m, E (c.read t) m = some (c.read (Term.rep step (2^m) i)) := by
  let b := u.layout hu c.e c.start c.start_ge hc
  have ha := c.addr_ge i.word
  have h3 := c.start_ge.trans ha
  rw [he]
  refine ⟨?_,fun m => ?_⟩
  · change Raw.case ((base ++ _) ++ _) = _
    rw [case_node,if_neg (by omega)]
  · rw [c.read_join step u hs,c.read_rep hc step u hu hs]
    exact b.E_leaf (c.length_extra _) ha h3 j m

end Cursor

/-- A semantic limit may be exposed by a finite sequence of actual M calls.
This permits the foreign atom without adding transient syntax constructors. -/
theorem Term.Lim.raw {t : Term z} {f} (h : Term.Lim t f) (c : Cursor)
    {s : Items} (hc : Placed z s c) (hp : Stable c.front) :
    ∃ n Q, moves n (c.read t) = some Q ∧ Raw.case Q = .limit ∧
      ∀ m, E Q m = some (c.read (f m)) := by
  induction h generalizing c s with
  | @node z i k f h ih =>
    simp only [Cursor.read_node]
    exact ih _ (hc.node i) (stable_enter_node (i.stable hc hp))
  | @unit i l f h ih =>
    simp only [Cursor.read_unit]
    exact ih _ (hc.unit i) (stable_enter_unit (i.stable hc hp))
  | @mark l b f h ih =>
    simp only [Cursor.read_mark]
    exact ih _ (hc.mark l) (stable_enter_mark hc (l.stable hc hp))
  | @nodeLeaf z i k =>
    refine ⟨0,_,rfl,?_⟩
    apply c.leaf_family hc.bound (fun j => .node j k) (.headed .node k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter .node i.word).addr k.word)
    rw [c.read_node,c.read_node,(c.enter .node i.word).read_leaf]; rfl
  | unitLeaf i l =>
    refine ⟨0,_,rfl,?_⟩
    apply c.leaf_family hc.bound (fun j => .unit j l) (.headed .unit l.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter .unit i.word).addr l.word)
    rw [c.read_unit,c.read_unit,(c.enter .unit i.word).read_leaf]; rfl
  | markLeaf l b =>
    refine ⟨0,_,rfl,?_⟩
    apply c.leaf_family hc.bound (fun j => .mark j b) (.headed .mark b.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) l _ ((c.enter .mark l.word).addr b.word)
    rw [c.read_mark,c.read_mark,(c.enter .mark l.word).read_leaf]; rfl
  | @deep b k f h ih =>
    simp only [Cursor.read_copy]
    exact ih _ (hc.copy b) (stable_enter_copy (b.stable hc hp))
  | copyLeaf b k =>
    refine ⟨0,_,rfl,?_⟩
    apply c.leaf_family hc.bound (fun x => .copy x k) (.headed .copy k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) b _ ((c.enter .copy b.word).addr k.word)
    rw [c.read_copy,c.read_copy,(c.enter .copy b.word).read_leaf]; rfl
  | omega =>
    obtain ⟨o,rfl⟩ := hc.owner rfl
    obtain ⟨Q,hQ,hk,hE⟩ := LogicUnity.CrossRepo.ForeignItemAtom.runs o.toOld hp
    refine ⟨4,Q,?_,hk,?_⟩
    · rw [Cursor.read_eq]
      exact hQ
    · intro m
      rw [Cursor.read_ofOld]
      exact hE m

end LogicUnity.CrossRepo.DeepItems

#print axioms LogicUnity.CrossRepo.DeepItems.Term.Lim.raw

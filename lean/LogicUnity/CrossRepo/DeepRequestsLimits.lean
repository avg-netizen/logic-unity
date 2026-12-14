import LogicUnity.CrossRepo.DeepRequestsEncoding

/-! The limit rule of the request grammar (generated from `DeepItemsLimits`): a last
leaf repeats its parent block, now also under a request (`Lim.reqLeaf`). Only the
bounds of the cursor are used. -/
namespace LogicUnity.CrossRepo.DeepRequests
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

namespace Cursor

theorem read_leaf (c : Cursor) (i : Term z) :
    c.read (.node i .nil) = c.read i ++ [nodeRow c.e.p (c.addr i.word)] := by
  rw [read_node,read_nil,enter_front]; rfl

private theorem rep_addr (c : Cursor) (step : Term z → Term z) (u : FWord)
    (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) (n : ℕ) :
    c.addr (Term.rep step n i).word = c.addr i.word+u.size*n := by
  induction n with
  | zero => simp [Term.rep_zero]
  | succ n ih =>
    rw [Term.rep_succ,hs]
    change c.start+((Term.rep step n i).word.size+u.size) = _
    rw [← Nat.add_assoc,← addr,ih,Nat.mul_succ,Nat.add_assoc]

theorem read_join (c : Cursor) (step : Term z → Term z) (u : FWord)
    (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) :
    c.read (step i) = c.read i ++ u.emit c.e c.st (c.addr i.word) := by
  simp only [read_eq,hs,FWord.join,addr,List.append_assoc]

private theorem read_rep (c : Cursor) (hc : c.Bounded) (step : Term z → Term z) (u : FWord)
    (hu : 0 < u.size) (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) (n : ℕ) :
    c.read (Term.rep step n i) = c.read i ++
      (u.layout hu c.e c.st c.start c.start_ge hc.1 hc.2).blocks (c.addr i.word) n := by
  induction n with
  | zero => simp [Term.rep_zero,Layout.blocks]
  | succ n ih =>
    rw [Term.rep_succ,c.read_join _ _ hs,rep_addr _ _ _ hs,ih,Layout.blocks,List.append_assoc]
    rfl

private theorem leaf_family (c : Cursor) (hc : c.Bounded) (step : Term z → Term z) (u : FWord)
    (hu : 0 < u.size) (hs : ∀ i, (step i).word = i.word.join u) (i t : Term z) (j : ℕ)
    (he : c.read t = c.read (step i) ++ [nodeRow (c.addr i.word) j]) :
    Raw.case (c.read t) = .limit ∧
    ∀ m, E (c.read t) m = some (c.read (Term.rep step (2^m) i)) := by
  let b := u.layout hu c.e c.st c.start c.start_ge hc.1 hc.2
  have ha := c.addr_ge i.word
  have h3 := c.start_ge.trans ha
  rw [he]
  refine ⟨?_,fun m => ?_⟩
  · change Raw.case ((base ++ _) ++ _) = _
    rw [case_node,if_neg (by omega)]
  · rw [c.read_join step u hs,c.read_rep hc step u hu hs]
    exact b.E_leaf (c.length_extra _) ha h3 j m

end Cursor

/-- A limit of the grammar is a limit of the actual tape: `E` at `m` gives the encoded
`m`-th child. -/
theorem Term.Lim.raw {t : Term z} {f} (h : Term.Lim t f) (c : Cursor) (hc : c.Bounded) :
    Raw.case (c.read t) = .limit ∧ ∀ m, E (c.read t) m = some (c.read (f m)) := by
  induction h generalizing c with
  | @node z i k f h ih =>
    simp only [Cursor.read_node]
    exact ih _ (c.bounded_enter _ _ hc)
  | @req z r i k f h ih =>
    simp only [Cursor.read_req]
    exact ih _ (c.bounded_enter _ _ hc)
  | @unit i l f h ih =>
    simp only [Cursor.read_unit]
    exact ih _ (c.bounded_enter _ _ hc)
  | @mark l b f h ih =>
    simp only [Cursor.read_mark]
    exact ih _ (c.bounded_enter _ _ hc)
  | @deep b k f h ih =>
    simp only [Cursor.read_copy]
    exact ih _ (c.bounded_enter _ _ hc)
  | @nodeLeaf z i k =>
    apply c.leaf_family hc (fun j => .node j k) (.headed .node k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter .node i.word).addr k.word)
    rw [c.read_node,c.read_node,(c.enter .node i.word).read_leaf]; rfl
  | @reqLeaf z r i k =>
    apply c.leaf_family hc (fun j => .req r j k) (.headed (.req r) k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter (.req r) i.word).addr k.word)
    rw [c.read_req,c.read_req,(c.enter (.req r) i.word).read_leaf]; rfl
  | unitLeaf i l =>
    apply c.leaf_family hc (fun j => .unit j l) (.headed .unit l.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter .unit i.word).addr l.word)
    rw [c.read_unit,c.read_unit,(c.enter .unit i.word).read_leaf]; rfl
  | markLeaf l b =>
    apply c.leaf_family hc (fun j => .mark j b) (.headed .mark b.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) l _ ((c.enter .mark l.word).addr b.word)
    rw [c.read_mark,c.read_mark,(c.enter .mark l.word).read_leaf]; rfl
  | copyLeaf b k =>
    apply c.leaf_family hc (fun x => .copy x k) (.headed .copy k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) b _ ((c.enter .copy b.word).addr k.word)
    rw [c.read_copy,c.read_copy,(c.enter .copy b.word).read_leaf]; rfl

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.Lim.raw

import LogicUnity.CrossRepo.O9Gain2Action

/-! Countable ordinal presentations and request dialogues. The query
argument is the *current* input, not necessarily the original frame. -/
namespace LogicUnity.CrossRepo.O10Gain2
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Cap)
open LogicUnity.CrossRepo.O9Gain2
abbrev Ord0 := Ordinal.{0}

inductive S where
  | z
  | s (v : S)
  | lim (v : ℕ → S)

noncomputable def ht : S → Ord0
  | .z => 0
  | .s v => ht v + 1
  | .lim v => ⨆ n, ht (v n)

def dy {α : Type} (f : α → α) (x : α) (n : ℕ) := f^[2^n] x

def addNode (x : S) : S → S
  | .z => .s x
  | .s y => .lim (dy (fun u => addNode u y) x)
  | .lim v => .lim fun n => addNode x (v n)
termination_by structural y => y

inductive Presents : Items → S → Prop
  | nil : Presents .nil .z
  | leaf {i x} : Presents i x → Presents (.node i .nil) (.s x)
  | move {i j x} : Term.Move [] none i j → Presents j x → Presents i x
  | lim {i f} {v : ℕ → S} : Term.Lim i f → (∀ n, Presents (f n) (v n)) → Presents i (.lim v)

theorem Presents.tree {i x} (h : Presents i x) : Tree i (ht x) := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | move m _ ih => exact .move m ih
  | lim l _ ih => exact .lim _ l ih

theorem present {i x} (h : Tree i x) : ∃ v, Presents i v ∧ ht v = x := by
  induction h with
  | nil => exact ⟨_,.nil,rfl⟩
  | leaf _ ih => obtain ⟨_,v,rfl⟩ := ih; exact ⟨_,.leaf v,rfl⟩
  | move m _ ih => obtain ⟨_,v,rfl⟩ := ih; exact ⟨_,.move m v,rfl⟩
  | lim v l _ ih =>
    choose w p e using ih
    exact ⟨_,.lim l p,congrArg iSup (funext e)⟩

theorem rep {α β : Type} {P : α → β → Prop} {a b} (h : P a b) {f g}
    (s : ∀ {x y}, P x y → P (f x) (g y)) (n : ℕ) : P (f^[n] a) (g^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact s ih

theorem Presents.node {i j x y} (h : Presents i x) (k : Presents j y) :
    Presents (.node i j) (addNode x y) := by
  induction k generalizing i x with
  | nil => rw [addNode]; exact .leaf h
  | @leaf j y _ ih =>
    rw [addNode]; exact .lim (.nodeLeaf i j) fun n => rep h (fun p => ih p) _
  | move m _ ih => exact .move (.node m) (ih h)
  | lim l _ ih => rw [addNode]; exact .lim (.node l) fun n => ih n h

inductive D where
  | z
  | s (v : D)
  | lim (v : ℕ → D)
  | ask (f : S → D)

def hang (p : D) : S → D
  | .z => .s p
  | .s v => .lim (dy (fun u => hang u v) p)
  | .lim v => .lim fun n => hang p (v n)
termination_by structural v => v

def request (p : D) : D → D
  | .z => .ask (hang p)
  | .s v => .lim (dy (fun u => request u v) p)
  | .lim v => .lim fun n => request p (v n)
  | .ask f => .ask fun x => request p (f x)
termination_by structural v => v

def send (p : D) : S → D
  | .z => .ask fun _ => request p p
  | .s v => .lim (dy (fun u => send u v) p)
  | .lim v => .lim fun n => send p (v n)
termination_by structural v => v

inductive Own : Items → D → Prop
  | nil : Own .nil .z
  | leaf {k v} : Own k v → Own (.node k .nil) (.s v)
  | lim {k f} {v : ℕ → D} : Term.Lim k f → (∀ n, Own (f n) (v n)) → Own k (.lim v)
  | ask {k} {f : S → D} {j : Items → Items} : (∀ i, Term.Move (frame i) (some 0) k (j i)) →
      (∀ {i x}, Presents i x → Own (j i) (f x)) → Own k (.ask f)
  | mv {k j v} : (∀ i, Term.Move (frame i) (some 0) k j) → Own j v → Own k v

noncomputable def point (x : S) : D → Ord0
  | .z => 0
  | .s v => point x v + 1
  | .lim v => ⨆ n, point x (v n)
  | .ask f => point x (f x)

theorem Own.action {i x k v} (h : Own k v) (p : Presents i x) : A i k (point x v) := by
  induction h with
  | nil => rw [point]; exact .nil
  | leaf _ ih => rw [point]; exact .leaf ih
  | lim l _ ih => rw [point]; exact .sup _ le_rfl fun n => .lim n l (ih n)
  | mv m _ ih => exact .move (m i) ih
  | ask m _ ih => rw [point]; exact .move (m i) (ih p)

theorem Own.hanging {k v j y} (h : Own k v) (u : Presents j y) :
    Own (.node k (j.lift 0 1)) (hang v y) := by
  induction u generalizing k v with
  | nil => rw [hang]; exact .leaf h
  | @leaf j y _ ih =>
    rw [hang]; exact .lim (.nodeLeaf k (j.lift 0 1)) fun n => rep h (fun p => ih p) _
  | @move _ j _ m _ ih => exact .mv (j := .node k (j.lift 0 1)) (fun i => .node (replayMove m (frame i))) (ih h)
  | lim l _ ih => rw [hang]; exact .lim (.node (replayLim l 1)) fun n => ih n h

theorem Own.req {k v j y} (h : Own k v) (u : Own j y) :
    Own (.req 0 k j) (request v y) := by
  induction u generalizing k v with
  | nil =>
    rw [request]
    exact .ask (j := fun i => .node k (i.lift 0 1)) (fun i => .reqLeaf (by simp [frame])) (fun p => h.hanging p)
  | @leaf j y _ ih =>
    rw [request]; exact .lim (.reqLeaf 0 k j) fun n => rep h (fun p => ih p) _
  | mv m _ ih => exact .mv (fun i => .req (m i)) (ih h)
  | lim l _ ih => rw [request]; exact .lim (.req l) fun n => ih n h
  | @ask _ _ j m _ ih =>
    rw [request]; exact .ask (j := fun i => .req 0 k (j i)) (fun i => .req (m i)) (fun p => ih p h)

inductive Plain : DeepRequests.Forest → S → Prop
  | nil : Plain .nil .z
  | leaf {l x} : Plain l x → Plain (.node l .nil) (.s x)
  | move {l j x} : (∀ i k, Term.Move (frame i ++ [⟨some 0,k⟩]) (some 0) l j) → Plain j x → Plain l x
  | lim {l f} {v : ℕ → S} : Term.Lim l f → (∀ n, Plain (f n) (v n)) → Plain l (.lim v)

theorem Plain.node {l x j y} (h : Plain l x) (u : Presents j y) :
    Plain (.node l (j.lift 0 2)) (addNode x y) := by
  induction u generalizing l x with
  | nil => rw [addNode]; exact .leaf h
  | @leaf j y _ ih =>
    rw [addNode]; exact .lim (.nodeLeaf l (j.lift 0 2)) fun n => rep h (fun p => ih p) _
  | move m _ ih => exact .move (fun i k => .node (replayMove m (frame i ++ [⟨some 0,k⟩]))) (ih h)
  | lim m _ ih => rw [addNode]; exact .lim (.node (replayLim m 2)) fun n => ih n h

theorem Own.unit {k v j y} (h : Own k v) (u : Plain j y) :
    Own (.unit k j) (send v y) := by
  induction u generalizing k v with
  | nil => rw [send]; exact .ask (j := fun _ => .req 0 k k) (fun _ => .unit0) (fun _ => h.req h)
  | @leaf j y _ ih =>
    rw [send]; exact .lim (.unitLeaf k j) fun n => rep h (fun p => ih p) _
  | move m _ ih => exact .mv (fun i => .unit (m i k)) (ih h)
  | lim l _ ih => rw [send]; exact .lim (.unit l) fun n => ih n h

#print axioms Presents.tree
#print axioms present
#print axioms rep
#print axioms Presents.node
#print axioms Own.action
#print axioms Own.hanging
#print axioms Own.req
#print axioms Plain.node
#print axioms Own.unit
end LogicUnity.CrossRepo.O10Gain2

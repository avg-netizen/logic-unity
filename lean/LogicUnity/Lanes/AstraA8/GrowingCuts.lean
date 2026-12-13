import LogicUnity.Lanes.AstraA8.CutIteration

/-! Monotone subsequences of switches retain comparable source prefixes. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw

variable {α : Type} {r : α → α → Prop} {x y : Checked}

def Rising (r : α → α → Prop) (size : α → ℕ) (b a : α) :=
  TransGen r b a ∧ size a ≤ size b

/-- Minimize a natural statistic on the reachable inaccessible points.
Repeat the minimization after each strict move. -/
theorem rising_wf (size : α → ℕ) (w : WellFounded (Rising r size)) : WellFounded r := by
  classical
  let low := fun a => ∀ b, TransGen r b a → ¬Acc r b → size a ≤ size b
  have pick (a) (n : ¬Acc r a) : ∃ b, ReflTransGen r b a ∧ ¬Acc r b ∧ low b := by
    have ex : ∃ k, ∃ b, ReflTransGen r b a ∧ ¬Acc r b ∧ size b=k := ⟨_,a,.refl,n,rfl⟩
    obtain ⟨b,p,u,e⟩ := Nat.find_spec ex
    refine ⟨b,p,u,?_⟩
    intro c d v
    rw [e]
    exact Nat.find_min' ex ⟨c,d.to_reflTransGen.trans p,v,rfl⟩
  have good : ∀ a, low a → Acc r a := by
    intro a
    induction a using w.induction with
    | h a ih =>
      intro l
      refine .intro _ ?_
      intro b p
      by_contra no
      obtain ⟨c,d,n,k⟩ := pick b no
      have t := TransGen.tail' d p
      exact n (ih c ⟨t,l c t n⟩ k)
  constructor
  intro a
  by_contra n
  obtain ⟨b,_,u,k⟩ := pick a n
  exact u (good b k)

theorem CutEdge.keep (e : CutEdge y x) : x.op.K<+:y.op.K := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := e
  exact h

theorem Switch.keep (e : Switch y x) : x.op.K<+:y.op.K ∧ y.input<+:y.op.K := by
  obtain ⟨z,p,d,n⟩ := e
  have k := d.keep
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cases⟩ := d
  have eq := (cases.resolve_left (fun h=>n h.1)).2.2.2.2.1
  refine ⟨List.IsPrefix.trans ?_ k,by rw [eq];exact (List.take_prefix ..).trans k⟩
  clear * - p
  induction p with
  | refl => exact List.prefix_refl _
  | tail _ a ih => exact a.1.keep.trans ih

theorem switch_path (e : TransGen Switch y x) : x.op.K<+:y.op.K ∧ y.input<+:y.op.K := by
  induction e with
  | single h => exact h.keep
  | tail _ d ih => exact ⟨d.keep.1.trans ih.1,ih.2⟩

def Growth (y x : Checked) :=
  TransGen Switch y x ∧ x.input<+:x.op.K ∧ y.input<+:y.op.K ∧
  x.op.K<+:y.op.K ∧ x.op.H<+:y.op.H ∧ x.input<+:y.input ∧ x.arg.length ≤ y.arg.length

theorem growth_iff : LateClosure Six ↔ WellFounded Growth := by
  rw [switches_iff]
  refine ⟨fun w=>w.transGen.mono fun _ _ h=>h.1,?_⟩
  intro w
  let R := Rising Switch (fun a=>a.op.H.length)
  let T := Rising R (fun a=>a.arg.length)
  apply rising_wf (fun a=>a.op.H.length)
  apply rising_wf (fun a=>a.arg.length)
  have path {a b} (e : TransGen R b a) : TransGen Switch b a ∧ a.op.H.length ≤ b.op.H.length := by
    induction e with
    | single h => exact h
    | tail _ d ih => exact ⟨ih.1.trans d.1,d.2.trans ih.2⟩
  have good (a) (ok : Acc Growth a) : a.input<+:a.op.K → Acc T a := by
    induction ok with
    | intro a _ ih =>
      intro h
      refine .intro _ ?_
      rintro b ⟨p,l⟩
      obtain ⟨d,m⟩ := path p
      obtain ⟨k,g⟩ := switch_path d
      have sub := List.prefix_of_prefix_length_le (h.trans k) g
        (by simp only [Checked.input,List.length_append];exact Nat.add_le_add m l)
      have H := List.prefix_of_prefix_length_le ((List.prefix_append a.op.H a.arg).trans sub)
        (List.prefix_append b.op.H b.arg) m
      exact ih b ⟨d,h,g,k,H,sub,l⟩ g
  exact ⟨fun a=>.intro _ fun b t=>good b (w.apply b) (switch_path (path t.1).1).2⟩

#print axioms rising_wf
#print axioms CutEdge.keep
#print axioms Switch.keep
#print axioms switch_path
#print axioms growth_iff
end LogicUnity.Lanes.AstraA8.Transform

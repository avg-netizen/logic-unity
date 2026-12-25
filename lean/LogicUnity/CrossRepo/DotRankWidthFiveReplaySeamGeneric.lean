import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeam

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam.Generic
open LogicUnity.CrossRepo.DotRankWidthFiveSeam
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed

/-- Same fixed base, followed by rows with equal dynamic columns. -/
def Aligned (rel : R → R → Prop) (H : Pat) (P Q : Pat) : Prop :=
  ∃ A B, P = H ++ A ∧ Q = H ++ B ∧ List.Forall₂ (rel) A B

theorem Aligned.length_eq {rel : R → R → Prop} {H P Q : Pat} (h : Aligned rel H P Q) :
    P.length = Q.length := by
  obtain ⟨A,B,rfl,rfl,r⟩ := h
  simp [r.length_eq]

private theorem rel_drop {α β : Type} {rel : α → β → Prop} {A B}
    (h : List.Forall₂ rel A B) (j : ℕ) :
    List.Forall₂ rel (A.drop j) (B.drop j) := by
  induction j generalizing A B with
  | zero => exact h
  | succ j ih =>
    cases h with
    | nil => exact .nil
    | cons _ h => exact ih h

private theorem rel_take {α β : Type} {rel : α → β → Prop} {A B}
    (h : List.Forall₂ rel A B) (j : ℕ) :
    List.Forall₂ rel (A.take j) (B.take j) := by
  induction j generalizing A B with
  | zero => exact .nil
  | succ j ih =>
    cases h with
    | nil => exact .nil
    | cons e h => exact .cons e (ih h)

private theorem rel_append {α β : Type} {rel : α → β → Prop} {A B C D}
    (h : List.Forall₂ rel A B) (u : List.Forall₂ rel C D) :
    List.Forall₂ rel (A++C) (B++D) := by
  induction h with
  | nil => exact u
  | cons e _ ih => exact .cons e ih

/-- Copying the same high caller commutes with decorating every donor
row. Unlike terminal alias equivalence, this allows an arbitrary donor
interval and arbitrary already-present decorations. -/
theorem copied_aligned {p : ℕ} {rel : R → R → Prop} {H A B : Pat} {t : R}
    (h : List.Forall₂ rel A B) (m : Seam p t)
    (closed : ∀ r s, rel r s → OptRel rel (img t r) (img t s))
    (hH : 2 ≤ H.length)
    (left : H.length ≤ fromEnd t.1 (t.2+2)-1)
    (right : (fromEnd t.1 (t.2+2)-1-H.length) +
      (fromEnd t.1 (t.2+1)-fromEnd t.1 (t.2+2)) ≤ A.length) :
    OptRel (fun P Q => Aligned rel H P Q ∧ (H++A).length ≤ P.length)
      (copied ((H++A)++[t])) (copied ((H++B)++[t])) := by
  let j := fromEnd t.1 (t.2+2)-1-H.length
  let d := fromEnd t.1 (t.2+1)-fromEnd t.1 (t.2+2)
  have sk : fromEnd t.1 (t.2+2)-1=H.length+j := by dsimp [j]; omega
  have cut : j+d ≤ A.length := right
  have slice (C : Pat) (b : j+d ≤ C.length) :
      ((((H++C)++[t]).drop (fromEnd t.1 (t.2+2)-1)).take d) =
        (C.drop j).take d := by
    rw [sk,List.append_assoc,List.drop_append,List.drop_of_length_le (by omega),
      List.nil_append,show H.length+j-H.length=j by omega,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp;omega)]
  have eq := h.length_eq
  have related : List.Forall₂ rel ((A.drop j).take d) ((B.drop j).take d) :=
    rel_take (rel_drop h j) d
  have cA := slice A cut
  have cB := slice B (by omega)
  obtain ⟨r,l⟩ := t
  rw [copied_concat (by simp;omega),copied_concat (by simp;omega)]
  unfold copiedWith
  by_cases guard : r.length < l+2 ∨ fromEnd r (l+2)<1
  · simp only [if_pos guard]
    exact .none
  · simp only [if_neg guard,List.dropLast_concat]
    change OptRel _ ((optMap (img (r,l)) (((H++A)++[(r,l)]).drop (fromEnd r (l+2)-1) |>.take d)).map ((H++A)++·))
      ((optMap (img (r,l)) (((H++B)++[(r,l)]).drop (fromEnd r (l+2)-1) |>.take d)).map ((H++B)++·))
    rw [cA,cB]
    have q := optMapRel related closed
    cases ha : optMap (img (r,l)) ((A.drop j).take d) with
    | none =>
      cases hb : optMap (img (r,l)) ((B.drop j).take d) with
      | none => exact .none
      | some out => rw [ha,hb] at q;cases q
    | some outA =>
      cases hb : optMap (img (r,l)) ((B.drop j).take d) with
      | none => rw [ha,hb] at q;cases q
      | some outB =>
        rw [ha,hb] at q
        cases q with
        | some u =>
          exact .some ⟨⟨A++outA,B++outB,List.append_assoc ..,List.append_assoc ..,rel_append h u⟩,by simp⟩

theorem estep_seam {p a n : ℕ} (pa : p ≤ a) (an : a ≤ n) :
    Seam p ([a,n,n+1],1) := by
  constructor
  · intro x hx
    unfold apEntry
    change (if n<x then none else if x<a then some x else _) = _
    rw [if_neg (by omega),if_pos (by omega)]
  · intro x y px h
    unfold apEntry at h
    change (if n<x then none else if x<a then some x else if x<a then _ else some (n+x-a)) = some y at h
    split at h
    · contradiction
    · split at h
      · injection h with e;omega
      · injection h with e;omega

theorem estep_aligned {p a : ℕ} {rel : R → R → Prop} {H P Q : Pat}
    (h : Aligned rel H P Q) (hH : 2 ≤ H.length)
    (closed : ∀ t, Seam p t → ∀ r s, rel r s → OptRel rel (img t r) (img t s))
    (hp : p ≤ a) (lo : H.length+1 ≤ a) (hi : a ≤ P.length+1) :
    OptRel (fun P' Q' => Aligned rel H P' Q' ∧ P.length ≤ P'.length)
      (Estep a P) (Estep a Q) := by
  obtain ⟨A,B,rfl,rfl,r⟩ := h
  have eq : (H++A).length=(H++B).length := by simp [r.length_eq]
  let n := (H++A).length+1
  unfold Estep
  rw [←eq]
  have m := estep_seam (n:=n) hp hi
  exact copied_aligned r m (closed _ m) hH (by change H.length≤a-1;omega)
    (by change a-1-H.length+(n-a)≤A.length;dsimp [n];simp only [List.length_append] at *;omega)

theorem eiter_aligned {p a : ℕ} {rel : R → R → Prop} {H P Q : Pat}
    (h : Aligned rel H P Q) (hH : 2 ≤ H.length)
    (closed : ∀ t, Seam p t → ∀ r s, rel r s → OptRel rel (img t r) (img t s))
    (hp : p ≤ a) (lo : H.length+1 ≤ a) (hi : a ≤ P.length+1) (m : ℕ) :
    OptRel (Aligned rel H) (Eiter a m P) (Eiter a m Q) := by
  induction m generalizing P Q with
  | zero => exact .some h
  | succ m ih =>
    have e := estep_aligned h hH closed hp lo hi
    simp only [Eiter]
    cases ha : Estep a P with
    | none =>
      cases hb : Estep a Q with
      | none => exact .none
      | some out => rw [ha,hb] at e; cases e
    | some P' =>
      cases hb : Estep a Q with
      | none => rw [ha,hb] at e;cases e
      | some Q' =>
        rw [ha,hb] at e
        cases e with
        | some u => exact ih u.1 (by omega)

#print axioms copied_aligned
#print axioms estep_aligned
#print axioms eiter_aligned
end LogicUnity.CrossRepo.DotRankWidthFiveSeam.Generic

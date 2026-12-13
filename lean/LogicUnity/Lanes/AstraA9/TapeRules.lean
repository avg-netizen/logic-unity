import LogicUnity.Lanes.AstraA9.TapeOpening

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier RawTransientClosure
open RawCallOrder (StepR rawStep)
variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

inductive Clause where
  | entry | pair | root | node | cap | face
  deriving DecidableEq

/-- The strict prefix, acting row and literal child of each ordinary clause. -/
inductive Rule : Clause → Pat → R → Pat → Prop
  | entry {P : Pat} {x y k} : Book P → P.length+1=k → Live P (.link x y) →
      Rule .entry P (w4 x y k) (P++(span P y k).map (mapRow (single x y y k)))
  | pair {P : Pat} {x y z i} : Book P → P.length+1=i → Live P (.level x y z) →
      Rule .pair (P++[w5 x y z i]) (w4 z i (i+1)) (frame P x y z i++[w7 x y z i])
  | root {P : Pat} {x y z k} : Book P → P.length+1=k → Live P (.level x y z) →
      Rule .root P (w5 x y z k) (P++(span P y z).map (mapRow (single x y z k)))
  | node {P : Pat} {x y z j k} : Book P → P.length+1=k → Live P (.level x y z) →
      z<j → Live P (.aim j) →
      Rule .node P (w6 x y z j k) (P++(span P y z).map (mapRow (single x y j k)))
  | cap {P : Pat} {x y z h b k} : Book P → P.length+1=k → Live P (.level x y z) →
      z<h → Live P (.link h b) →
      Rule .cap P (seven x y z h b k) (P++(span P z h).map (mapRow (place x y z h b k)))
  | faceRow {P : Pat} {x y z a h b k} : Book P → P.length+1=k → Live P (.level x y z) →
      z<a → Live P (.aim a) → a<h → Live P (.link h b) →
      Rule .face P (face x y z a h b k) (P++(span P z a).map (mapRow (place x y z h b k)))

theorem Rule.call {c} (t : Rule c P r Q) (v : Valid (P++[r])) (s : Stable (P++[r]))
    (m : Raw.case (P++[r])=.M) :
    M (P++[r])=some Q ∧ Book Q ∧
      (copied (P++[r])=some Q ∨
        c=.pair ∧ ∃ C, copied (P++[r])=some C ∧ Q.length=C.length+1) := by
  have st := stable_prefix v s (List.prefix_append P [r])
  have plain (h : M (P++[r])=some Q ∧ Book Q ∧ copied (P++[r])=some Q) :
      M (P++[r])=some Q ∧ Book Q ∧
        (copied (P++[r])=some Q ∨
          c=.pair ∧ ∃ C, copied (P++[r])=some C ∧ Q.length=C.length+1) :=
    ⟨h.1,h.2.1,.inl h.2.2⟩
  cases t with
  | entry p e l => exact plain (M_entry p l e st v m)
  | pair p e l => exact ⟨M_pair st p l e,pair_book p l e,
      .inr ⟨rfl,_,pair_copy p l e,by simp [frame]⟩⟩
  | root p e l => exact plain (M_w5 p l e st v m)
  | node p e l d a => exact plain (M_w6 p l d a e st v m)
  | cap p e l d a => exact plain (M_seven p l d a e st v m)
  | faceRow p e l d _ u a => exact plain (M_face p l d u a e st v m)

theorem Book.rule (q : Book H) (m : Raw.case H=.M) :
    ∃ c P r Q, H=P++[r] ∧ Rule c P r Q := by
  cases q with
  | base => simp [Raw.case,Raw.base] at m
  | snoc p l =>
    cases l with
    | entry e v => exact ⟨_,_,_,_,rfl,.entry p e v⟩
    | root e v => exact ⟨_,_,_,_,rfl,.root p e v⟩
    | node e v lt a => exact ⟨_,_,_,_,rfl,.node p e v lt a⟩
    | sealRow e v lt a => exact ⟨_,_,_,_,rfl,.cap p e v lt a⟩
    | faceRow e v lt a d t => exact ⟨_,_,_,_,rfl,.faceRow p e v lt a d t⟩
    | pair _ t =>
      obtain ⟨U,x,y,rfl⟩ := t
      obtain ⟨b,e,v⟩ := p.rootEnd
      exact ⟨_,_,_,_,rfl,.pair b e v⟩

theorem Book.step (p : Book P) (v : Valid P) (s : Stable P) (call : StepR rawStep Q P) :
    Book Q := by
  obtain ⟨m,e⟩ := call
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | del | successor =>
    have h : 2<P.length := by
      by_contra! he
      have d : P.length=2 := le_antisymm he v.base_len
      simp [Raw.case,d] at c
    have eq := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,c] using e).2
    exact eq ▸ p.pre (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)
  | limit =>
    obtain ⟨Y,a,rfl,d,l⟩ := limit_node v c
    rw [node_step v d l m] at e
    obtain rfl := Option.some.inj e
    rw [show nodeRow a (Y.length+1)=w6 0 1 2 a (Y.length+1) by
      simp [nodeRow,w6,show a≠0 by omega]] at p
    obtain ⟨b,t⟩ := p.unsnoc (by omega)
    cases t with
    | node _ _ _ a => exact limit_book b a m
  | M =>
    obtain ⟨k,U,r,W,rfl,t⟩ := p.rule c
    obtain ⟨u,b,_⟩ := t.call v s c
    have ma := (show m=0 ∧ M (U++[r])=some Q by simpa [rawStep,c] using e).2
    exact Option.some.inj (u.symm.trans ma) ▸ b

end LogicUnity.Lanes.AstraA9.Tape

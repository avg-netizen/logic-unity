import LogicUnity.Lanes.AstraA9.Limits
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy
variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}
  {S : ℕ → Prop} {f : ℕ → ℕ}

/-- Rows in the one-based half-open interval [i,j). -/
def span (P : Pat) (i j : ℕ) := (P.drop (i-1)).take (j-i)
/-- Total extension of the one-name move. On a successful copy,
every entry of the source segment lies in oneDom. -/
def single (x y t k v : ℕ) := if v<x then v else if v<y then t else k+v-y
/-- The cap sends x to i and y to i+1. Only values on twoDom matter. -/
def double (x y z i v : ℕ) := if v<x then v else if v=y then i+1 else
    if v<z then i else i+2+v-z
def oneDom (x y v : ℕ) : Prop := v≤x ∨ y≤v
def twoDom (x y z v : ℕ) : Prop := v≤x ∨ v=y ∨ z≤v

theorem span_eq (e : H.length+1=i) (d : H.length+1+B.length=j) (D : Pat) :
    span (H++B++D) i j = B := by
  unfold span
  rw [show i-1=H.length by omega,show j-i=B.length by omega,List.append_assoc,
    List.drop_left,List.take_left]

def Action (r : R) (S : ℕ → Prop) (f : ℕ → ℕ) :=
  ∀ v w, apEntry r.1 r.2 v = some w → S v ∧ w=f v

theorem act4 (_h : x<y) (d : y<k) : Action (w4 x y k) (oneDom x y) (single x y y k) := by
  intro v w
  simp only [w4,apEntry,fromEnd,List.length_cons,List.length_nil,List.headD_cons]
  change (if k<v then none else if v<x then some v else if v<y then _ else some (k+v-y)) =
    some w → _
  unfold single oneDom
  split_ifs <;> simp_all <;> grind

theorem act5 (_h : x<y) (d : y<z) (q : z<k) :
    Action (w5 x y z k) (oneDom x y) (single x y z k) := by
  intro v w
  change (if z<v then none else if v<x then some v else if v<y then
    (if v ∈ [x,y,z,k,k+1] then some ([x,y,z,k,k+1].getD
      ([x,y,z,k,k+1].idxOf v + 2) 0) else none) else some (k+v-y)) = some w → _
  unfold single oneDom
  split_ifs <;> simp_all <;> grind

theorem act6 (_h : x<y) (d : y<z) (q : z<j) (u : j<k) :
    Action (w6 x y z j k) (oneDom x y) (single x y j k) := by
  intro v w
  change (if z<v then none else if v<x then some v else if v<y then
    (if v ∈ [x,y,z,j,k,k+1] then some ([x,y,z,j,k,k+1].getD
      ([x,y,z,j,k,k+1].idxOf v + 3) 0) else none) else some (k+v-y)) = some w → _
  unfold single oneDom
  split_ifs <;> simp_all <;> grind

theorem act7 (h : x<y) (d : y<z) (q : z < i) :
    Action (w7 x y z i) (twoDom x y z) (double x y z i) := by
  intro v w
  change (if i<v then none else if v<x then some v else if v<z then
    (if v ∈ [x,y,z,i,i+1,i+2,i+3] then some ([x,y,z,i,i+1,i+2,i+3].getD
      ([x,y,z,i,i+1,i+2,i+3].idxOf v + 3) 0) else none) else some (i+2+v-z)) = some w → _
  unfold double twoDom
  split_ifs <;> simp_all <;> grind

theorem actionRows (a : Action r S f) {C : Pat}
    (e : optMap (fun t : R => (ap t.1 r.1 r.2).map (fun s => (s,t.2))) B=some C) :
    Supports S B ∧ C=B.map (mapRow f) := by
  have aux {s t : Row} (h : ap s r.1 r.2=some t) :
      (∀ x ∈ s,S x) ∧ t=s.map f := by
    have l := ap_rel h
    clear h
    induction l with
    | nil => simp
    | cons e _ ih =>
      obtain ⟨v,rfl⟩ := a _ _ e
      simp [v,ih.2]; exact ih.1
  have l := optMap_rel _ e
  clear e
  induction l with
  | nil => simp [Supports]
  | @cons t u B C h _ ih =>
    obtain ⟨s,eq,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,rfl⟩ := aux eq
    refine ⟨?_,by simp [ih.2,mapRow]⟩
    intro q g
    rcases List.mem_cons.mp g with rfl|m
    · exact v
    · exact ih.1 _ m

theorem copy_rule (a : Action r S f) (lo : fromEnd r.1 (r.2+2)=i)
    (hi : fromEnd r.1 (r.2+1)=j) (pos : 0 < i) (fit : j ≤ P.length+1) (c : Raw.case (P++[r]) = .M) :
    Supports S (span P i j) ∧
    copied (P++[r]) = some (P++(span P i j).map (mapRow f)) := by
  have ne : copied (P++[r]) ≠ none := by intro h; simp [Raw.case,h] at c; split at c <;> contradiction
  have size : P.length ≠ 1 := by intro h; simp [Raw.case,h] at c
  have eq : ((P++[r]).drop (i-1)).take (j-i) = span P i j := by
    unfold span
    rw [List.take_drop,List.take_drop]
    by_cases ij : i≤j
    · rw [List.take_append_of_le_length (by omega)]
    · simp [show j-i=0 by omega]
  rw [show r = (r.1,r.2) from rfl,copied_concat size,copiedWith] at ne ⊢
  simp only [lo,hi,eq,List.dropLast_concat] at ne ⊢
  split at ne
  · contradiction
  · rename_i h
    rw [if_neg h]
    obtain ⟨C,d⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨U,e,rfl⟩ := Option.map_eq_some_iff.mp d
    obtain ⟨s,rfl⟩ := actionRows a e
    exact ⟨s,by rw [e]; rfl⟩
end LogicUnity.Lanes.AstraA9

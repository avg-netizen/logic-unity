import LogicUnity.Lanes.AstraA5.Translation

/-! An independent list-of-rows encoder for every translated first-gadget top.
Only natural-number addresses and the raw row constructors occur in the encoder. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA3

def leafRows (parent first : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => leafRows parent first n ++ [nodeRow parent (first+n)]

def transferRow (i : ℕ) : Row × ℕ := ([3,4,5,i,i+1],2)
def localCopyRow (i : ℕ) : Row × ℕ := ([3,4,5,i,i+1,i+2],3)

def highCode : List ℕ → ℕ → Pat
  | [],_ => []
  | e::es,i => [transferRow i,localCopyRow i] ++ leafRows i (i+2) e ++ highCode es (i+2+e)

def bareCode (first : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => bareCode first n ++ [transferRow (first+n)]

theorem pending_size (e : ℕ) : (pendingBody e).word.size = 1+e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [show pendingBody (e+1) = .node (pendingBody e) .nil from Term.rep_succ ..]
    change (pendingBody e).word.size + 1 = _
    rw [ih]; omega

theorem pending_emit (e : ℕ) (i : ℕ) :
    (pendingBody e).word.emit ⟨i,5,4,3⟩ (i+1) =
    [localCopyRow i] ++ leafRows i (i+2) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [show pendingBody (e+1) = .node (pendingBody e) .nil from Term.rep_succ ..]
    change (pendingBody e).word.emit _ (i+1) ++ [nodeRow i (i+1+(pendingBody e).word.size)] = _
    rw [ih,pending_size,leafRows,List.append_assoc]
    rw [show i+1+(1+e) = i+2+e by omega]

theorem high_emit (es : List ℕ) (l : Forest) (j : ℕ) :
    (highMarkers es l).word.emit ⟨5,4,3,0⟩ j =
    l.word.emit ⟨5,4,3,0⟩ j ++ highCode es (j+l.word.size) := by
  induction es generalizing l with
  | nil => simp [highMarkers,highCode]
  | cons e es ih =>
    let a := j+l.word.size
    rw [highMarkers,ih]
    change (l.word.emit _ j ++ transferRow a :: (pendingBody e).word.emit ⟨a,5,4,3⟩ (a+1)) ++
      highCode es (j+(l.word.size+(1+(pendingBody e).word.size))) = _
    rw [pending_emit,pending_size]
    simp only [highCode,List.cons_append,List.nil_append,List.append_assoc]
    rw [show j+(l.word.size+(1+(1+e))) = a+2+e by dsimp [a]; omega]

theorem low_size (x : ℕ) (l : Forest) : (lowMarkers x l).word.size = l.word.size+x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [show lowMarkers (x+1) l = .mark (lowMarkers x l) (bare 0) from Term.rep_succ ..]
    change (lowMarkers x l).word.size+1 = _
    rw [ih]; omega

theorem low_emit (x : ℕ) (l : Forest) (j : ℕ) :
    (lowMarkers x l).word.emit ⟨5,4,3,0⟩ j =
    l.word.emit ⟨5,4,3,0⟩ j ++ bareCode (j+l.word.size) x := by
  induction x with
  | zero => simp [lowMarkers,markerSeq,Term.rep_zero,bareCode]
  | succ x ih =>
    rw [show lowMarkers (x+1) l = .mark (lowMarkers x l) (bare 0) from Term.rep_succ ..]
    change ((lowMarkers x l).word.emit _ j ++ [transferRow (j+(lowMarkers x l).word.size)]) = _
    rw [ih,low_size,bareCode,List.append_assoc,Nat.add_assoc]

theorem open_code (es : List ℕ) : openRows es = beforeMarker ++ highCode es 6 := by
  change beforeMarker ++ (highMarkers es .nil).word.emit ⟨5,4,3,0⟩ 6 = _
  rw [high_emit]; rfl

theorem high_width (es : List ℕ) : (highMarkers es .nil).word.size = (highCode es 6).length := by
  have h := (highMarkers es .nil).word.len ⟨5,4,3,0⟩ 6
  rw [high_emit] at h
  exact h.symm

theorem closed_code (es : List ℕ) (x : ℕ) : closedRows es x =
    beforeMarker ++ highCode es 6 ++ bareCode (6+(highCode es 6).length) x ++
      [nodeRow 5 (6+(highCode es 6).length+x)] := by
  change beforeMarker ++ ((lowMarkers x (highMarkers es .nil)).word.emit ⟨5,4,3,0⟩ 6 ++
    [nodeRow 5 (6+(lowMarkers x (highMarkers es .nil)).word.size)]) = _
  rw [low_emit,low_size,high_width,high_emit]
  simp only [Term.word,Word.empty,Nat.add_zero,List.nil_append,List.append_assoc,Nat.add_assoc]

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.pending_emit
#print axioms LogicUnity.Lanes.AstraA5.open_code
#print axioms LogicUnity.Lanes.AstraA5.closed_code

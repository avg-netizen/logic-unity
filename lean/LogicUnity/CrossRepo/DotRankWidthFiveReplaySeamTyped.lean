import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamGeneric

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.DotRankWidthFiveSeam

inductive Shape
  | root | node | pair | nodeAlias | pairAlias
  deriving DecidableEq

def Shape.dynLen : Shape → ℕ
  | .root => 2
  | .node | .nodeAlias => 3
  | .pair | .pairAlias => 4

def Shape.leftPrefix (h b c d : ℕ) : Shape → Row
  | .root | .node => [0,1,2]
  | .pair => []
  | .nodeAlias => [h,b,c]
  | .pairAlias => [h,b,c,d]

def Shape.rightPrefix : Shape → Row
  | .root | .node | .nodeAlias => [0,1,2]
  | .pair | .pairAlias => []

def Shape.leftStep : Shape → ℕ
  | .root => 2
  | .node | .nodeAlias => 3
  | .pair => 1
  | .pairAlias => 4

def Shape.rightStep : Shape → ℕ
  | .root => 2
  | .node | .nodeAlias => 3
  | .pair | .pairAlias => 1

def PairRel (p h b c d : ℕ) (r s : R) : Prop :=
  ∃ (sh : Shape) (z : Row), z.length=sh.dynLen ∧ High p z ∧
    r=(sh.leftPrefix h b c d++z,sh.leftStep) ∧
    s=(sh.rightPrefix++z,sh.rightStep)

theorem left_low {p h b c d : ℕ} (p3 : 3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (s:Shape) : Low p (s.leftPrefix h b c d) := by
  cases s <;> simp [Low,Shape.leftPrefix] <;> omega

theorem right_low {p : ℕ} (p3 : 3≤p) (s:Shape) : Low p s.rightPrefix := by
  cases s <;> simp [Low,Shape.rightPrefix] <;> omega

theorem remap {p h b c d : ℕ} {t r s : R} (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (m:Seam p t) (rel:PairRel p h b c d r s) :
    OptRel (PairRel p h b c d) (img t r) (img t s) := by
  obtain ⟨sh,z,len,hi,rfl,rfl⟩ := rel
  unfold img
  simp only [ap_fixed_prefix m (left_low p3 hh hb hc hd sh),ap_fixed_prefix m (right_low p3 sh)]
  cases e : ap z t.1 t.2 with
  | none => exact .none
  | some Z =>
    exact .some ⟨sh,Z,(ap_length e).symm.trans len,ap_high m hi e,rfl,rfl⟩

theorem suit_same {p h b c d : ℕ} {r s : R} (rel:PairRel p h b c d r s) :
    suitable r.1 = suitable s.1 := by
  obtain ⟨sh,z,len,hi,rfl,rfl⟩:=rel
  cases sh <;> simp [Shape.leftPrefix,Shape.rightPrefix,Shape.dynLen] at len ⊢ <;>
    simp [suitable,len]

theorem root_only {p h b c d : ℕ} {r s : R} (rel:PairRel p h b c d r s)
    (su : suitable r.1 = true) : ∃ z : Row,z.length=2 ∧ r=([0,1,2]++z,2) ∧ s=r := by
  obtain ⟨sh,z,len,hi,rfl,rfl⟩:=rel
  cases sh with
  | root => exact ⟨z,len,rfl,rfl⟩
  | node => simp [Shape.dynLen] at len; simp [suitable,Shape.leftPrefix,len] at su
  | pair => simp [Shape.dynLen] at len; simp [suitable,Shape.leftPrefix,len] at su
  | nodeAlias => simp [Shape.dynLen] at len; simp [suitable,Shape.leftPrefix,len] at su
  | pairAlias => simp [Shape.dynLen] at len; simp [suitable,Shape.leftPrefix,len] at su

theorem eiter_typed {p h b c d a : ℕ} {H P Q : Pat}
    (rel : Generic.Aligned (PairRel p h b c d) H P Q) (hH:2≤H.length)
    (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (hp:p≤a) (lo:H.length+1≤a) (hi:a≤P.length+1) (m:ℕ) :
    OptRel (Generic.Aligned (PairRel p h b c d) H) (Eiter a m P) (Eiter a m Q) :=
  Generic.eiter_aligned rel hH (fun _ s _ _ r => remap p3 hh hb hc hd s r) hp lo hi m

/-- A literal high pair is a seam map. -/
theorem pair_seam {p b c n : ℕ} (pb:p≤b) (bc:b<c) (cn:c<n) :
    Seam p ([b,c,n,n+1],1) := by
  constructor
  · intro x hx
    unfold apEntry
    change (if n<x then none else if x<b then some x else _) = _
    rw [if_neg (by omega),if_pos (by omega)]
  · intro x y px e
    unfold apEntry at e
    change (if n<x then none else if x<b then some x else if x<c then
      (if x∈([b,c,n,n+1]:Row) then some (([b,c,n,n+1]:Row).getD (([b,c,n,n+1]:Row).idxOf x+1) 0) else none)
      else some (n+x-c))=some y at e
    by_cases h1:n<x
    · rw [if_pos h1] at e;contradiction
    rw [if_neg h1] at e
    by_cases h2:x<b
    · rw [if_pos h2] at e;injection e with e;omega
    rw [if_neg h2] at e
    by_cases h3:x<c
    · rw [if_pos h3] at e
      split at e
      · rename_i hx
        simp at hx
        have ex:x=b:=by rcases hx with h|h|h|h <;> omega
        subst x
        simp only [List.idxOf_cons_eq, Nat.zero_add, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq] at e
        omega
      · contradiction
    · rw [if_neg h3] at e;injection e with e;omega

#print axioms remap
#print axioms suit_same
#print axioms root_only
#print axioms eiter_typed
#print axioms pair_seam
end LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed

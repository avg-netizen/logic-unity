import LogicUnity.Lanes.AstraA3.Rank
import LogicUnity.Lanes.AstraA2.FlatLimit

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators

def bare : ℕ → Body
  | 0 => .nil
  | n+1 => .copy (bare n)

def markerSeq (d n : ℕ) (l : Forest) := Term.rep (fun j => .mark j (bare d)) n l

def atUnit (r : Roots) (i : Items) (l : Forest) : Roots :=
  .node r (.node .nil (.unit i l))

theorem bare_data (d : ℕ) : (bare d).eval.val = 0 ∧ (bare d).eval.stem = B d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    refine ⟨rfl,?_⟩
    funext g s
    change it (bare n).eval.stem (ω^((bare n).eval.val+ω^s)) g s = _
    rw [ih.1,ih.2,zero_add]; rfl

theorem bare_act (d : ℕ) (g : Op) : (bare d).eval.act g = B d g := by
  rw [Data.act,(bare_data d).1,opow_zero,iter_one,(bare_data d).2]

theorem markerSeq_op (d n : ℕ) (l : Forest) :
    (markerSeq d n l).eval.op = (B d)^[n] l.eval.op := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Term.rep _ (n+1) l).eval.op = _
    rw [Term.rep_succ,Function.iterate_succ_apply']
    change (bare d).eval.act (markerSeq d n l).eval.op = _
    rw [bare_act,ih]

theorem atUnit_val (r : Roots) (i : Items) (l : Forest) :
    (atUnit r i l).eval.val = r.eval.val + ω^ω^(l.eval.op i.eval.val) := by
  simp [atUnit,Term.eval]

/-- Any number of markers of a fixed multiplicity act on the operator accumulated
by the preceding siblings of the very same unit. -/
theorem raw_markerSeq (r : Roots) (i : Items) (l : Forest) (d n : ℕ) :
    HasRankRaw (atUnit r i (markerSeq d n l)).rows
      (r.eval.val+ω^ω^(((B d)^[n] l.eval.op) i.eval.val)) := by
  have H := (atUnit r i (markerSeq d n l)).rank
  rwa [atUnit_val,markerSeq_op] at H

theorem raw_two_markers (r : Roots) (i : Items) (l : Forest) :
    HasRankRaw (atUnit r i (markerSeq 2 2 l)).rows
      (r.eval.val+ω^ω^(B 2 (B 2 l.eval.op) i.eval.val)) :=
  raw_markerSeq r i l 2 2

theorem bare_size (d : ℕ) : (bare d).word.size = d := by induction d <;> simp_all [bare,Term.word,Word.empty,Word.join,Word.headed]

theorem bare_rows (d : ℕ) (e : Regs) (j : ℕ) :
    (bare d).word.emit e j = CopyChild.heads [e.s,e.r,e.q,e.p] 3 j d := by
  induction d with
  | zero => rfl
  | succ n ih => simp [bare,Term.word,Word.join,Word.headed,Word.empty,Tag.row,ih,bare_size,CopyChild.heads]

def flatTerm (d : ℕ) := atUnit .nil .nil (.mark .nil (bare d))

theorem flat_rows (d : ℕ) : (flatTerm d).rows = CopyChild.flat d := by
  change base ++ ([nodeRow 0 3,nodeRow 3 4,([3,4,5,6],1),([3,4,5,6,7],2)] ++
    (bare d).word.emit ⟨6,5,4,3⟩ 7) = _
  rw [bare_rows]; rfl

/-- LU-A-C12 on the literal F(d) for every finite d, including existence. -/
theorem raw_flat (d : ℕ) : HasRankRaw (CopyChild.flat d) (predicted d) := by
  have H := (flatTerm d).rank
  rw [flat_rows] at H
  change HasRankRaw _ (atUnit .nil .nil (.mark .nil (bare d))).eval.val at H
  rw [atUnit_val] at H
  change HasRankRaw _ ((0 : O)+ω^ω^((bare d).eval.act (action 0) 0)) at H
  rwa [zero_add,bare_act] at H

theorem raw_F3 : HasRankRaw (CopyChild.flat 3) (ω^ω^(B 3 (action 0) 0)) := raw_flat 3

/-- The precise input named in A-R37, with a variable incoming forest; the M image
loses the last K and each E child repeats the remaining marker. -/
theorem flat_to_markerSeq (r : Roots) (l : Forest) (d : ℕ) :
    let p := atUnit r .nil (.mark l (bare (d+1)))
    let q := atUnit r .nil (.mark l (.node (bare d) .nil))
    Raw.case p.rows = .M ∧ M p.rows = some q.rows ∧ Raw.case q.rows = .limit ∧
      ∀ m, E q.rows m = some (atUnit r .nil (markerSeq d (2^m) l)).rows := by
  dsimp only
  have hm : Term.Move .nil (atUnit r .nil (.mark l (bare (d+1))))
      (atUnit r .nil (.mark l (.node (bare d) .nil))) :=
    .node (.node (.unit (.mark .copy)))
  have he : Term.Lim (atUnit r .nil (.mark l (.node (bare d) .nil)))
      (fun m => atUnit r .nil (markerSeq d (2^m) l)) :=
    .node (.node (.unit (.markLeaf l (bare d))))
  have hp : Stable Cursor.root.front := stable_of_local (by decide)
  have M := hm.raw Placed.root hp
  have E := he.raw Cursor.root Placed.root.bound
  exact ⟨M.1,M.2,E⟩

theorem raw_Qprime : HasRankRaw copyWithChild candidate :=
  child_of_flat (fun m => raw_flat (2^(m+1)))

theorem flat_rank_iff (d : ℕ) (α : O) : HasRankRaw (CopyChild.flat d) α ↔ α = predicted d :=
  ⟨fun h => hasRankRaw_unique h (raw_flat d),fun e => e ▸ raw_flat d⟩

theorem child_exact_iff (α : O) : HasRankRaw copyWithChild α ↔ α = candidate :=
  ⟨fun h => hasRankRaw_unique h raw_Qprime,fun e => e ▸ raw_Qprime⟩

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.raw_two_markers
#print axioms LogicUnity.Lanes.AstraA3.flat_to_markerSeq
#print axioms LogicUnity.Lanes.AstraA3.flat_rank_iff
#print axioms LogicUnity.Lanes.AstraA3.raw_F3
#print axioms LogicUnity.Lanes.AstraA3.child_exact_iff

import LogicUnity.Lanes.OpusA6.FirstLimit
import LogicUnity.Lanes.AstraA2.Descent

/-!
# Uniform structure of the recursive first-limit family

These theorems concern the existing literal `OpusA6.L`, without changing its
definition. They replace the finite shape checks by uniform formulas: every
positive member begins with the original base, has the stated last two rows,
has quadratic length, and is a copyable limit pattern.

The assertion that `paired n` reaches this family by its full transient trace
is a separate normalization theorem; it is not assumed here.
-/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

/-- The explicit two-row tail, with its first entry separated from the index. -/
def tailPair (a : ℕ) : Pat :=
  [([a,a+1,a+2,a+3,a+4,a+5],3), ([0,1,2,a+4,a+5,a+6],3)]

theorem lastTwo_eq_tailPair (n : ℕ) : lastTwo n = tailPair (n*(n+4)) := by
  simp [lastTwo, tailPair, List.range'_succ, Nat.add_assoc]

@[simp] theorem relRow_false (c : ℕ) (r : Row × ℕ) :
    relRow c false r = (r.1.map (fun x => x+c),r.2) := by
  simp [relRow]

theorem rel_cons_append (c : ℕ) (z : Row × ℕ) (xs : Pat) (r : Row × ℕ) :
    rel c ((z :: xs) ++ [r]) = xs.map (relRow c false) ++ [relRow c true r] := by
  simp [rel]

theorem rel_cons_append_two (c : ℕ) (z : Row × ℕ) (xs : Pat)
    (u v : Row × ℕ) :
    rel c ((z :: xs) ++ [u,v]) =
      xs.map (relRow c false) ++ [relRow c false u,relRow c true v] := by
  simpa [List.append_assoc] using rel_cons_append c z (xs ++ [u]) v

theorem rel_tail_first (a c : ℕ) :
    relRow c false ([a,a+1,a+2,a+3,a+4,a+5],3) =
      ([a+c,a+c+1,a+c+2,a+c+3,a+c+4,a+c+5],3) := by
  simp [relRow_false, Nat.add_right_comm]

theorem rel_tail_last (a c : ℕ) :
    relRow c true ([0,1,2,a+4,a+5,a+6],3) =
      ([0,1,2,a+c+4,a+c+5,a+c+6],3) := by
  simp [relRow, show ¬ a+4<3 by omega, show ¬ a+5<3 by omega,
    show ¬ a+6<3 by omega, Nat.add_right_comm]

/-- Relative relocation preserves the two-row tail and shifts its parameter. -/
theorem rel_base_tailPair (c a : ℕ) (xs : Pat) :
    rel c (base ++ xs ++ tailPair a) =
      (([([0,1,2,3],1)] ++ xs).map (relRow c false)) ++ tailPair (a+c) := by
  have h := rel_cons_append_two c ([0,1,2],1) (([([0,1,2,3],1)] ++ xs))
    ([a,a+1,a+2,a+3,a+4,a+5],3) ([0,1,2,a+4,a+5,a+6],3)
  simpa [base,tailPair,List.append_assoc,rel_tail_first,rel_tail_last,Nat.add_right_comm] using h

theorem rel_length (c : ℕ) (p : Pat) : (rel c p).length = p.length-1 := by
  by_cases h : p.drop 1 = []
  · have hlen := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at hlen
    simpa [rel,h] using hlen.symm
  · have hlen : 0 < (p.drop 1).length := List.length_pos_iff.mpr h
    rw [rel,List.getLast?_eq_getLast_of_ne_nil h]
    simp only [Option.map_some,Option.toList_some,List.length_append,List.length_map,
      List.length_singleton,List.length_dropLast,List.length_drop]
    simp only [List.length_drop] at hlen
    omega

theorem paired_length (n : ℕ) : (paired n).length = 2*n+4 := by
  have h := (PairMoves.history_info n).1
  rw [← paired_history n] at h
  omega

theorem head_length (n : ℕ) : (head n).length = 2*n+6 := by
  simp only [head,List.length_append,List.length_cons,List.length_nil,paired_length]

theorem L_next (n : ℕ) :
    L (n+2) = head (n+1) ++ rel (2*(n+1)+5) (L (n+1)) := by
  rw [L]
  congr 2

/-- Every positive recursive limit has the original base and the exact terminal pair. -/
theorem L_base_tail (n : ℕ) :
    ∃ xs : Pat, L (n+1) = base ++ xs ++ lastTwo (n+1) := by
  induction n with
  | zero =>
      refine ⟨[([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
        ([0,1,2,5,6,7],3),([5,6,7,8],1),([5,6,7,8,9],2)],?_⟩
      decide
  | succ n ih =>
      obtain ⟨xs,hxs⟩ := ih
      let c := 2*(n+1)+5
      refine ⟨PairMoves.history (n+1) ++
        [nodeRow 0 c,nodeRow c (c+1)] ++
        (([([0,1,2,3],1)] ++ xs).map (relRow c false)),?_⟩
      have he : (n+1)*(n+1+4)+c = (n+2)*(n+2+4) := by dsimp [c]; ring
      rw [show n+1+1=n+2 by omega,L_next,hxs,lastTwo_eq_tailPair,
        rel_base_tailPair,lastTwo_eq_tailPair]
      rw [show (n+1)*(n+1+4)+(2*(n+1)+5) = (n+2)*(n+2+4) from he]
      simp only [head,paired_history,List.append_assoc]
      dsimp [c]

/-- The first-limit family's length formula is uniform in the positive index. -/
theorem L_length (n : ℕ) : (L (n+1)).length = (n+1)*(n+1+4)+5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show n+1+1=n+2 by omega,L_next,List.length_append,head_length,rel_length,ih]
      have he : (n+2)*(n+2+4) = (n+1)*(n+1+4)+2*(n+1)+5 := by ring
      rw [he]
      omega

theorem L_drop_lastTwo (n : ℕ) :
    (L (n+1)).drop ((n+1)*(n+1+4)+3) = lastTwo (n+1) := by
  obtain ⟨xs,hxs⟩ := L_base_tail n
  have hlen := L_length n
  rw [hxs] at hlen
  simp only [List.length_append] at hlen
  have hbase : base.length = 2 := rfl
  have htwo : (lastTwo (n+1)).length = 2 := rfl
  rw [hbase,htwo] at hlen
  have hpre : (base ++ xs).length = (n+1)*(n+1+4)+3 := by
    simp only [List.length_append,hbase]
    omega
  rw [hxs,← hpre,List.drop_left]

theorem L_node_tail (n : ℕ) :
    ∃ xs : Pat, L (n+1) = base ++ xs ++
      [nodeRow ((n+1)*(n+1+4)+4) ((n+1)*(n+1+4)+5)] := by
  obtain ⟨xs,hxs⟩ := L_base_tail n
  refine ⟨xs ++ [((List.range' ((n+1)*(n+1+4)) 6),3)],?_⟩
  rw [hxs]
  simp [lastTwo,nodeRow,List.append_assoc]

/-- Every positive member is copyable, independently of the normalization conjecture. -/
theorem L_copyable (n : ℕ) : copied (L (n+1)) ≠ none := by
  obtain ⟨xs,hxs⟩ := L_node_tail n
  rw [hxs]
  exact copied_node_ne_none _ _ _

/-- Every positive member of the recursive family is genuinely a limit case. -/
theorem L_case (n : ℕ) : Raw.case (L (n+1)) = .limit := by
  obtain ⟨xs,hxs⟩ := L_node_tail n
  rw [hxs,case_node]
  simp

/-- Uniform replacement for the finite `OpusA6.L_shape` check. -/
theorem L_shape_all {n : ℕ} (hn : 0<n) :
    Raw.case (L n) = .limit ∧ (L n).length = n*(n+4)+5 ∧
      (L n).drop (n*(n+4)+3) = lastTwo n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨L_case m,L_length m,L_drop_lastTwo m⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.L_base_tail
#print axioms LogicUnity.Lanes.AstraA6.L_shape_all
#print axioms LogicUnity.Lanes.AstraA6.L_copyable

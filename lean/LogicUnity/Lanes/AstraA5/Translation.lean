import LogicUnity.Lanes.AstraA5.Ternary

/-! A uniform executable closing rule, literal anchors, and the effect of moving
children from after the K to before it. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

/-- The final exponent is separate so every input represents a nonempty high part.
x counts the trailing a's after the finite gadget adjustment. -/
def translated (pre : List ℕ) (last x : ℕ) : Pat :=
  match last,x with
  | e+1,0 => openRows (pre ++ [e+1])
  | e,n => closedRows (pre ++ [e]) n

theorem raw_translated (pre : List ℕ) (last x : ℕ) :
    HasRankRaw (translated pre last x) (ternary (shapeOrd (pre ++ [last])) x 0) := by
  cases last with
  | zero =>
    have e : shapeOrd (pre ++ [0]) = shapeOrd pre + 1 := by rw [shapeOrd_append]; simp
    have h := raw_mixed_successor (pre ++ [0]) (e ▸ not_limit_succ _) x
    simpa only [translated,e,ternary_succ] using h
  | succ e =>
    have hl : IsSuccLimit (shapeOrd (pre ++ [e+1])) := by
      rw [shapeOrd_append]
      apply isSuccLimit_add
      apply isSuccLimit_opow_left isSuccLimit_omega0
      exact_mod_cast Nat.succ_ne_zero e
    cases x with
    | zero =>
      rw [ternary_limit hl,Nat.cast_zero,veblenWith_zero]
      exact raw_mixed_limit _ hl
    | succ x =>
      rw [ternary_limit hl]
      exact raw_mixed_limit_tail _ hl x

/-- Unfold the four focal encodings including the parent and step of every added row. -/
theorem literal_witnesses :
    openRows [2] = beforeMarker ++ [([3,4,5,6,7],2),([3,4,5,6,7,8],3),
      nodeRow 6 8,nodeRow 6 9] ∧
    closedRows [1] 1 = beforeMarker ++ [([3,4,5,6,7],2),([3,4,5,6,7,8],3),
      nodeRow 6 8,([3,4,5,9,10],2),nodeRow 5 10] ∧
    closedRows [1,0] 0 = beforeMarker ++ [([3,4,5,6,7],2),([3,4,5,6,7,8],3),
      nodeRow 6 8,([3,4,5,9,10],2),([3,4,5,9,10,11],3),nodeRow 5 11] ∧
    secondRows = beforeMarker ++ [([3,4,5,6,7],2),([3,4,5,6,7,8],3),
      ([3,4,5,6,8,9],3),nodeRow 5 9] := by decide

def ordinaryBody (n : ℕ) : Body := Term.rep (fun b => .node b .nil) n .nil
def reversedRows (n : ℕ) := (atUnit .nil .nil (.mark .nil (.copy (ordinaryBody n)))).rows

/-- A terminal K after an arbitrary preceding body copies the owner's entire
item history into a new ordinary sibling. Its children are preserved in that copy. -/
theorem M_after_children (r : Roots) (i : Items) (l : Forest) (b : Body) :
    let p := (atUnit r i (.mark l (.copy b))).rows
    Raw.case p = .M ∧ M p = some (atUnit r i (.mark l (.node b i))).rows := by
  have h : Term.Move .nil (atUnit r i (.mark l (.copy b))) (atUnit r i (.mark l (.node b i))) :=
    .node (.node (.unit (.mark .copy)))
  exact h.raw Placed.root (stable_of_local (by decide))

theorem raw_reversed (e : ℕ) :
    HasRankRaw (reversedRows e) (veblen (ω^((e+1 : ℕ) : O)) 0) := by
  have hM := M_after_children .nil .nil .nil (ordinaryBody e)
  apply HasRankRaw.trans hM.1 hM.2
  have h := (atUnit .nil .nil (.mark .nil (.node (ordinaryBody e) .nil))).rank
  have val : (ordinaryBody e).eval.val = e := by
    simp only [ordinaryBody,Term.rep_node_val,Term.eval,opow_zero,one_mul,zero_add]
  have stem : (ordinaryBody e).eval.stem = Delta := Term.rep_node_stem ..
  rw [atUnit_val] at h
  change HasRankRaw _ ((0 : O)+ω^ω^(it (ordinaryBody e).eval.stem
    (ω^((ordinaryBody e).eval.val + ω^(0 : O))) (action 0) 0)) at h
  rw [zero_add,stem,val,opow_zero,← Nat.cast_succ] at h
  let a : O := ω^((e+1 : ℕ) : O)
  change HasRankRaw _ (ω^ω^(MH (fun s : O => s+ω^s) a 0)) at h
  have lim : IsSuccLimit a := isSuccLimit_opow_left isSuccLimit_omega0 (by exact_mod_cast Nat.succ_ne_zero e)
  have eps := eps_of_veblen (pos_iff_ne_zero.2 lim.ne_bot) 0
  rwa [MH_start,DD_limit_zero lim,eps,eps] at h

theorem reversed_below_gamma (e : ℕ) : veblen (ω^((e+1 : ℕ) : O)) 0 < Γ₀ := by
  have hp := (isNormal_opow one_lt_omega0).strictMono (natCast_lt_gamma (o := 0) (e+1))
  rw [opow_gam] at hp
  exact (isNormal_veblen_zero.strictMono hp).trans_eq (veblen_gamma_zero _)

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.raw_translated
#print axioms LogicUnity.Lanes.AstraA5.literal_witnesses
#print axioms LogicUnity.Lanes.AstraA5.M_after_children
#print axioms LogicUnity.Lanes.AstraA5.raw_reversed
#print axioms LogicUnity.Lanes.AstraA5.reversed_below_gamma

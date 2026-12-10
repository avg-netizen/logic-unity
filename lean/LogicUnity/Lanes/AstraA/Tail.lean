import LogicUnity.Lanes.AstraA.Sibling

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

/-- Placement of a unit after earlier roots r and earlier items i of its owner. -/
def atSite (r i l : U5) : U5 := .child r (.child .nil (.unit i l))

theorem atSite_top {r i l : U5} (hr : Top5 r) (hi : Wf5 i) (hl : WfF5 l) :
    Top5 (atSite r i l) := .child hr (.child .nil (.unit hi hl))

theorem atSite_val (r i l : U5) : t5 (atSite r i l) = t5 r + ω ^ ω ^ op5 l (t5 i) := by
  change t5 r + ω ^ ((0 : O) + ω ^ op5 l (t5 i)) = _
  rw [zero_add]

def repPending (k : U5) : ℕ → U5 → U5
  | 0,l => l
  | n+1,l => .trc (repPending k n l) k

theorem repPending_wf {l k : U5} (hl : WfF5 l) (hk : Kids5 k) :
    ∀ n, WfF5 (repPending k n l)
  | 0 => hl
  | n+1 => .trc (repPending_wf hl hk n) hk

theorem app_repPending (k l : U5) : ∀ n, app5 l (repPending k n .nil) = repPending k n l
  | 0 => rfl
  | n+1 => by change U5.trc (app5 l _) k = .trc _ k; rw [app_repPending k l n]

theorem add_repPending (k : U5) (j : ℕ) : ∀ n l, repPending k n (repPending k j l) =
    repPending k (j+n) l
  | 0,_ => rfl
  | n+1,l => congrArg (U5.trc · k) (add_repPending k j n l)

theorem dbl_repPending (k : U5) : ∀ m n, dbl5 m (repPending k n .nil) =
    repPending k (n*2^m) .nil
  | 0,n => by simp [dbl5]
  | m+1,n => by
    rw [dbl5, app_repPending, add_repPending, dbl_repPending]
    congr 1
    ring

/-- The operator associated to the preceding children k and the owner's pending child. -/
noncomputable def extendMarker (k : U5) (g : O → O) (s : O) :=
  MH g (ω ^ (t5 k + ω ^ s)) s

theorem op_repPending (k l : U5) : ∀ n, op5 (repPending k n l) =
    (extendMarker k)^[n] (op5 l)
  | 0 => rfl
  | n+1 => by
    rw [Function.iterate_succ_apply']
    change extendMarker k (op5 (repPending k n l)) = _
    rw [op_repPending]

/-- First index of the final marker. -/
def markerIndex (r i l : U5) := 6 + size5 r + size5 i + size5 l

theorem site_split (r i l h : U5) :
    pat5 (atSite r i (app5 l h)) = pat5 (atSite r i l) ++
      enc5 h (5+size5 r+size5 i) (3+size5 r) (4+size5 r) (markerIndex r i l) := by
  simp [pat5,atSite,enc5,enc5_app5,size5,markerIndex,List.append_assoc,Nat.add_assoc,
    Nat.add_comm]
  congr 1 <;> omega

theorem site_length (r i l : U5) : (pat5 (atSite r i l)).length+1 = markerIndex r i l := by
  simp [pat5,atSite,length_enc5,size5,markerIndex,base]
  omega

/-- A final ordinary leaf under the marker, after its k and K. -/
def tailPat (r i l k : U5) : Pat :=
  let p := pat5 (atSite r i (.trc l k))
  p ++ [nodeRow (markerIndex r i l) (p.length+1)]

theorem E_tail (r i l k : U5) (m : ℕ) :
    E (tailPat r i l k) m = some (pat5 (atSite r i (repPending k (2^m) l))) := by
  unfold tailPat
  rw [E_concat, fromEnd_nodeRow (by unfold markerIndex; omega)]
  have e : U5.trc l k = app5 l (repPending k 1 .nil) := rfl
  rw [e,site_split, Eiter_block5 (a0 := markerIndex r i l) (site_length r i l)
    (by unfold markerIndex; omega) (by unfold markerIndex; omega)
    (by unfold markerIndex; omega) (by unfold markerIndex; omega),
    dbl_repPending, one_mul, ← site_split, app_repPending]

noncomputable def tailValue (r i l k : U5) : O :=
  t5 r + ω ^ ω ^ (⨆ n : ℕ, ((extendMarker k)^[n] (op5 l)) (t5 i))

theorem raw_rank_tail {r i l k : U5} (hr : Top5 r) (hi : Wf5 i) (hl : WfF5 l) (hk : Kids5 k) :
    HasRankRaw (tailPat r i l k) (tailValue r i l k) := by
  let a := fun n => ((extendMarker k)^[n] (op5 l)) (t5 i)
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    change ((extendMarker k)^[n] (op5 l)) _ < ((extendMarker k)^[n+1] (op5 l)) _
    rw [Function.iterate_succ_apply', ← op_repPending]
    have h := MH_strict (lt_op5 (repPending k n l)) (t5 i) (opow_pos (t5 k + ω ^ t5 i) omega0_pos)
    rwa [MH_zero] at h
  have sup : (⨆ n : ℕ, a n) = ⨆ m : ℕ, a (2^(m+1)) := by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      have hn : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      exact (inc.monotone hn).trans (Ordinal.le_iSup (fun m : ℕ => a (2^(m+1))) n)
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup a _
  change HasRankRaw _ (t5 r + ω ^ ω ^ (⨆ n : ℕ, a n))
  rw [sup, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
    (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
    (isNormal_add_right (t5 r)).map_iSup Ordinal.bddAbove_of_small]
  apply HasRankRaw.lim _ (fun m => pat5 (atSite r i (repPending k (2^(m+1)) l)))
  · unfold tailPat pat5
    rw [case_node, if_neg (by unfold markerIndex; omega)]
  · exact fun m => E_tail r i l k (m+1)
  · intro m
    have H := raw_theorem_J5 (atSite_top hr hi (repPending_wf hl hk (2^(m+1))))
    rwa [atSite_val,op_repPending] at H

/-- A conservative extension of whole U5 terms by this terminal position. -/
inductive TailTerm
  | core (x : U5) (h : Top5 x)
  | tail (r i l k : U5) (hr : Top5 r) (hi : Wf5 i) (hl : WfF5 l) (hk : Kids5 k)

def TailTerm.rows : TailTerm → Pat
  | .core x _ => pat5 x
  | .tail r i l k .. => tailPat r i l k

noncomputable def TailTerm.value : TailTerm → O
  | .core x _ => t5 x
  | .tail r i l k .. => tailValue r i l k

theorem TailTerm.rank_iff (x : TailTerm) (α : O) : HasRankRaw x.rows α ↔ α = x.value := by
  cases x with
  | core x h => exact raw_rank5 h α
  | tail r i l k hr hi hl hk =>
    have H := raw_rank_tail hr hi hl hk
    exact ⟨fun h => hasRankRaw_unique h H, fun h => h ▸ H⟩

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.E_tail
#print axioms LogicUnity.Lanes.AstraA.TailTerm.rank_iff

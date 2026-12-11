import LogicUnity.Lanes.OpusA7.Split
import LogicUnity.Lanes.AstraA6.BlockRowBounds

/-! The first shifted root in the copied history of every positive BO pair (A-R51 §3). -/

namespace LogicUnity.Lanes.AstraA6.PairGainCut
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3 PairMoves

def pairAddress (n : ℕ) := 5 + 2*n

def gadgetPrefix (n : ℕ) : Pat :=
  (paired n ++ flatStart (pairAddress n)) ++ [Foreign.foreign (pairAddress n)]

def shiftedRoot (a : ℕ) : Row × ℕ := ([a,a+1,a+2,a+5,a+6],2)

def pairCut (n : ℕ) : Pat := gadgetPrefix n ++ [shiftedRoot (pairAddress n)]

def shiftedLimit (n : ℕ) : Pat :=
  gadgetPrefix n ++ [nodeRow (pairAddress n+2) (pairAddress n+5)]

theorem pairAddress_length (n : ℕ) : (paired n).length+1 = pairAddress n := by
  rw [paired_history]
  exact (history_info n).1

theorem gadget_stable (n : ℕ) : Stable (gadgetPrefix n) := by
  unfold gadgetPrefix
  rw [paired_history]
  exact stable_append_unsuitable
    (Foreign.flat_stable (history_info n).1 (paired_history n ▸ paired_stable n))
    (by simp [Foreign.foreign,suitable])

private theorem first_pair_root {n : ℕ} (hn : 1 ≤ n) :
    [nodeRow 0 5] <+: Named.pairs 5 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => exact (ih (by omega)).trans (List.prefix_append ..)

theorem cut_prefix (n : ℕ) (hn : 1 ≤ n) :
    pairCut n <+: Relocation.copiedPrefix (pairAddress n) (history n) ++
      (history n).map (Relocation.shift (pairAddress n)) := by
  obtain ⟨tail,ht⟩ := first_pair_root hn
  refine ⟨tail.map (Relocation.shift (pairAddress n)),?_⟩
  rw [pairCut,gadgetPrefix,paired_history]
  simp [Relocation.copiedPrefix,Relocation.anchor,Relocation.owner,Relocation.root,Relocation.child,
    Relocation.unitRow,Relocation.shift,flatStart,Foreign.foreign,history,Named.fourth,nodeRow,
    pairAddress,shiftedRoot,← ht,List.append_assoc,Nat.add_assoc]

theorem cut_stable (n : ℕ) : Stable (pairCut n) := by
  let a := pairAddress n
  have hl : (paired n).length+1 = a := pairAddress_length n
  intro tail r hr hs
  rcases List.mem_append.mp hr with hr | hr
  · unfold pairCut
    rw [List.append_assoc]
    exact gadget_stable n _ r hr hs
  · obtain rfl := List.mem_singleton.mp hr
    apply triv_T _ (by omega)
    have h := getD_len (paired n ++ [nodeRow 0 a,nodeRow a (a+1)]) (Foreign.C a)
      ([Foreign.T a,Foreign.foreign a,shiftedRoot a] ++ tail) ([],0)
      (n := a+2-1) (by simp; omega)
    simpa [pairCut,gadgetPrefix,a,flatStart,Foreign.C,Foreign.T,List.append_assoc] using h

private theorem ap_shiftedRoot {a : ℕ} (ha : 3 ≤ a) :
    ap (nodeRow a (a+1)).1 (shiftedRoot a).1 2 = some (nodeRow (a+2) (a+5)).1 := by
  simp (disch := omega) [nodeRow,shiftedRoot,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,
    show a ≠ 0 by omega,Nat.add_assoc]
  simp [show 0 < a by omega,show 1 < a by omega,show 2 < a by omega]
  omega

theorem cut_copied (n : ℕ) : copied (pairCut n) = some (shiftedLimit n) := by
  let a := pairAddress n
  have hl : (paired n).length+1 = a := pairAddress_length n
  have ha : 3 ≤ a := by dsimp [a,pairAddress]; omega
  have H := copied_block (pre := paired n ++ [nodeRow 0 a]) (blk := [nodeRow a (a+1)])
    (mid := [Foreign.C a, Foreign.T a, Foreign.foreign a])
    (blk' := [nodeRow (a+2) (a+5)]) (t := (shiftedRoot a).1) (l := 2)
    (by change 4 ≤ 5; decide) (by change _ = a+1; simp; omega)
    (by change 1 = a+2-(a+1); omega) (by simp)
    (by simp only [optMap,ap_shiftedRoot ha,Option.map_some]; simp [nodeRow,show a ≠ 0 by omega])
  simpa only [pairCut,shiftedLimit,gadgetPrefix,a,flatStart,Foreign.C,Foreign.T,List.append_assoc,
    List.singleton_append,List.cons_append,List.nil_append,shiftedRoot] using H

theorem cut_move (n : ℕ) : Raw.case (pairCut n) = .M ∧ M (pairCut n) = some (shiftedLimit n) := by
  have hc := cut_copied n
  have hs : Stable (shiftedLimit n) := stable_append_unsuitable (gadget_stable n)
    (by simp [nodeRow,suitable])
  refine ⟨?_,M_of_triv hc (fun r hr su => by simpa using hs [] r hr su)⟩
  have cp : copied (pairCut n) ≠ none := by rw [hc]; simp
  have hg : 2 ≤ (gadgetPrefix n).length := by simp [gadgetPrefix,flatStart]
  rw [Raw.case,if_neg (show (pairCut n).length ≠ 2 by simp [pairCut]; omega),if_neg cp]
  unfold pairCut
  rw [kind_concat (by omega)]
  simp [shiftedRoot,pairAddress]

theorem pair_shifted_below (n : ℕ) (hn : 1 ≤ n) : Below (shiftedLimit n) (paired (n+1)) := by
  obtain ⟨k₀,m₀,k₁,m₁⟩ := pair_moves n
  have ht := cut_move n
  apply Below.comp (below_M ht.1 ht.2)
  apply Below.comp (below_prefix (cut_stable n) (by simp [pairCut,gadgetPrefix,flatStart]) (cut_prefix n hn))
  exact Below.comp (below_M k₁ m₁) (below_M k₀ m₀)

theorem paired_bounded (n : ℕ) : BlockRowsBounded (paired n) := by
  induction n with
  | zero =>
    intro i hi
    change i < 4 at hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp [BlockRowBounded,paired,Named.pairs,Named.prefix4,Named.fourth,base,nodeRow,suitable]
  | succ n ih =>
    let a := pairAddress n
    have hl : (paired n).length+1 = a := pairAddress_length n
    have ha : 3 ≤ a := by dsimp [a,pairAddress]; omega
    have he : paired (n+1) = paired n ++ Named.pair a := by
      simp [paired,Named.pairs,a,pairAddress,List.append_assoc]
    rw [he,blockRowsBounded_append_iff]
    refine ⟨ih,?_⟩
    intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals (simp [BlockRowBounded,Named.pair,nodeRow,suitable]; omega)

theorem gadget_bounded (n : ℕ) : BlockRowsBounded (gadgetPrefix n) := by
  let a := pairAddress n
  have hl : (paired n).length+1 = a := pairAddress_length n
  have ha : 3 ≤ a := by dsimp [a,pairAddress]; omega
  change BlockRowsBounded ((paired n ++ flatStart a) ++ [Foreign.foreign a])
  rw [List.append_assoc,blockRowsBounded_append_iff]
  refine ⟨paired_bounded n,?_⟩
  intro i hi
  change i < 5 at hi
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals (simp [BlockRowBounded,flatStart,Foreign.foreign,nodeRow,suitable,show a ≠ 0 by omega]; omega)

theorem shiftedLimit_case (n : ℕ) : Raw.case (shiftedLimit n) = .limit := by
  unfold shiftedLimit gadgetPrefix
  rw [paired_history,List.append_assoc base,List.append_assoc base,case_node]
  simp

theorem shiftedLimit_one : shiftedLimit 1 = LogicUnity.Lanes.OpusA6.X5lim := by decide

end LogicUnity.Lanes.AstraA6.PairGainCut

#print axioms LogicUnity.Lanes.AstraA6.PairGainCut.pair_shifted_below

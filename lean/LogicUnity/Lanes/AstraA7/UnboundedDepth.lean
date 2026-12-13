import LogicUnity.Lanes.AstraA7.DeepCopy

/-! Literal depth growth at one fixed saved frame.  The grammar failure at
 the third B cut is a separate assertion from unbounded minimum levels. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree

/-- A single reachable frame supports every subsequent depth witness. -/
theorem literal_two_letters :
    ∃ U h b, Fit U h b twoLetters ∧
      Calls (showAt U h b twoLetters) (Stages.startTape 2) := by
  obtain ⟨U,h,b,e⟩ := inhabited_cut
  let X : Config := ⟨savedB U h b,slotB b,slotB b+1,entryWord 0⟩
  have f : OK X := (enter_branch e).2 0
  obtain ⟨Y,r,eq⟩ := (two_letters f (by
    exact ⟨List.replicate (count 0+1) (.pair 7 8),rfl⟩)).1
  have g := (Saved.along f r).1
  have p := (Saved.calls f r).trans
    (((enter_branch e).1.call 0).to_reflTransGen.trans (cut_path e))
  change Calls (showAt Y.U Y.h Y.b Y.w) (Stages.startTape 2) at p
  change Fit Y.U Y.h Y.b Y.w at g
  rw [eq] at g p
  exact ⟨Y.U,Y.h,Y.b,g,p⟩

/-- The context and both addresses precede the quantifier over depth.
Each witness has exact minimum level n, and is a finite literal branch. -/
theorem literal_unbounded_depth :
    ∃ U h b, 3<h ∧ h<b ∧ U.length+1=b ∧
      ∀ N, ∃ n, N<n ∧
        Calls (U++chain h b n) (Stages.startTape 2) ∧
        Valid (U++chain h b n) ∧ Stable (U++chain h b n) ∧
        Level n h b (chain h b n) ∧
        ∀ k, Level k h b (chain h b n) → n≤k := by
  obtain ⟨U,h,b,f,p⟩ := literal_two_letters
  refine ⟨U,h,b,f.pos,f.lt,f.atU,?_⟩
  intro N
  have grow : ∀ n : ℕ, n<2^(n+1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  obtain ⟨q,v,s⟩ := (spread f 0).1 N
  exact ⟨depth N,grow N,q.trans p,v,s,chain_level h b (depth N),
    fun k a=>minimum f.lt a⟩

/-- Ordinary Has trees cannot parse the designated suffix either. -/
theorem outside_has {U V : Pat} {h b : ℕ} (a : Back U h b V) (g : ℕ) (t : Tree) :
    ¬Has t g (slotB b) (V.drop (slotB b-1)) := by
  intro r
  obtain ⟨n,e⟩ := r.level
  exact outside_all a g n (e n le_rfl)

#print axioms literal_two_letters
#print axioms literal_unbounded_depth
#print axioms outside_has
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest

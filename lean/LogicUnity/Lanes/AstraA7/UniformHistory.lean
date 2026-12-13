import LogicUnity.Lanes.AstraA7.UniformShift
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


theorem seen_floor {X : Frames.State} (x : Seen X) : Floor.F <+: X.U := by
  induction x using Relation.ReflTransGen.head_induction_on with
  | refl => exact List.prefix_append ..
  | head d _ ih =>
    cases d with
    | pop => exact ih
    | point => exact ih
    | close => exact ih.trans ((List.prefix_append ..).trans (List.prefix_append ..))
    | jump => exact ih.trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans
        ((List.prefix_append ..).trans (List.prefix_append ..))))

theorem source_floor (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W) :
    Floor.F <+: (showAt W (b+4) (W.length+1) []).dropLast := by
  obtain ⟨E,t,e⟩ := source_good x a
  rw [e]
  exact (show Floor.F <+: U from seen_floor x.1).trans (List.prefix_of_prefix_length_le (List.prefix_append ..)
    (List.dropLast_prefix _) (by rw [List.length_dropLast,List.length_append];have := t.1;omega))

theorem prefix_bo (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W)
    (r : Ranked (showAt W (b+4) (W.length+1) []).dropLast) : Ranked AstraA.Named.bo := by
  obtain ⟨_,rk⟩ := r
  obtain ⟨β,_,w⟩ := below_prefix (stable_of_local (by decide)) (by decide) (source_floor x a) rk
  exact ⟨β,(Floor.floor_bo β).mp w⟩

def Assumed (N : ℕ) := ∀ U h b Z,Source U h b Z →
  Repeated N (beforeRow U h b) h b (b+4) Z → ∀ m A,
  Restored Z (b+4) (recallOutput Z b m) A →
  Ranked (showAt A (b+4) (A.length+1) []).dropLast →
  Ranked (showAt A (b+4) (A.length+1) [])

theorem assumed_bo_iff (N) :
    (Assumed N → Ranked AstraA.Named.bo) ↔ Ranked AstraA.Named.bo := by
  refine ⟨fun k=>?_,fun r _=>r⟩
  by_contra bad
  exact bad (k fun _ _ _ _ x _ _ _ a r=>False.elim (bad (prefix_bo x a r)))

def HistoryTest (N : ℕ) := ∀ U h b Z,Source U h b Z →
  Repeated N (beforeRow U h b) h b (b+4) Z → ∀ m A,
  Restored Z (b+4) (recallOutput Z b m) A →
  Ranked U ∧ BaseRead (showAt A (b+4) (A.length+1) []) U h

theorem history_iff (N) : CofinalTest N ↔ HistoryTest N := by
  have test {U h b V m W} (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W) :
      Ranked (showAt W (b+4) (W.length+1) []) ↔
        Ranked U ∧ BaseRead (showAt W (b+4) (W.length+1) []) U h := by
    obtain ⟨E,t,e⟩ := source_good x a
    have f : Frames.Ready U h b mixed 1 := x.1.ready
    have v := a.2.1.v
    have s := a.2.1.s
    rw [e] at v s ⊢
    have p := seen_floor x.1
    have iff (k : Ranked U) := exits_iff t f.low f.lt f.addr v s k
    constructor
    · intro r
      obtain ⟨α,g⟩ := r
      obtain ⟨β,_,z⟩ := below_prefix (stable_prefix v s (List.prefix_append U E))
        (le_trans (by decide : 2≤Floor.F.length) p.length_le) (List.prefix_append U E) g
      exact ⟨⟨β,z⟩,(iff ⟨β,z⟩).mp ⟨α,g⟩⟩
    exact fun r=>(iff r.1).mpr r.2
  exact ⟨fun t _ _ _ _ x r _ _ a=>(test x a).mp (t _ _ _ _ x r _ _ a),
    fun t _ _ _ _ x r _ _ a=>(test x a).mpr (t _ _ _ _ x r _ _ a)⟩

theorem terminal_ranked (hh : 3<h) (ad : U.length+1=h) (len : h+P.length=b)
    (hc : 7≤c) (cut : b+D.length=c) (parent : Strong h P)
    (z : Good h b D) (x : Archive h b c (U++P++D++[face h b c]) V) (a : History c V W)
    (v : Valid (showAt W c (W.length+1) [])) (s : Stable (showAt W c (W.length+1) []))
    (r : Ranked U) : Ranked (showAt W c (W.length+1) []) := by
  obtain ⟨E,t,e⟩ := terminal_good (by rw [List.length_append];omega) hc cut z x a
  rw [e,List.append_assoc] at v s ⊢
  exact (parent.child t hh len).apply ad v s r

#print axioms seen_floor
#print axioms source_floor
#print axioms prefix_bo
#print axioms assumed_bo_iff
#print axioms history_iff
#print axioms terminal_ranked

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation

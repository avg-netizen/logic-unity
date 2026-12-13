import LogicUnity.Lanes.AstraA7.OrbitWitness
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

def secondPair := Stages.pair 2 3 5

theorem row_no_second (a : RawPairWords.L) (h b c i) : row h b c i a≠secondPair := by
  cases a <;> simp [row,secondPair,Stages.pair]

theorem rows_no_second (h b c i) (w : RawPairWords.Word) :
    secondPair ∉ rows h b c i w := by
  induction w generalizing i with
  | nil => simp [rows]
  | cons x w ih =>
    rw [rows,List.mem_cons]
    exact fun m=>m.elim (Ne.symm (row_no_second _ _ _ _ _)) (ih _)

theorem Script.no_second {a : Role} (p : Script a S) : secondPair ∉ S := by
  induction p with
  | extend _ _ s t | child _ _ s t | seq _ _ s t | nest _ _ s t => simp [s,t]
  | replay hi ij _ _ s _ =>
    intro m
    obtain ⟨⟨u,k⟩,_,e⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_left s)
    cases u with
    | nil => simp [mapRow,secondPair,Stages.pair] at e
    | cons x xs =>
      have a : substAt .start _ _ _ x=2 := (List.cons.inj (congrArg Prod.fst e)).1
      simp [substAt,Site.h,Site.b,Site.c] at a
      split_ifs at a <;> omega
  | read _ _ t => exact t
  | ribbon _ _ _ t =>
    simp only [List.mem_append,not_or]
    exact ⟨t,by simp [secondPair,Stages.pair,rowNode,pointRow,faceRow],rows_no_second _ _ _ _ _⟩
  | cap _ t | face _ t =>
    rw [List.mem_append,not_or]
    exact ⟨t,by simp [secondPair,Stages.pair,capRow,faceRow]⟩
  | seed | node | root | pair =>
    simp [secondPair,Stages.pair,rowNode,pointRow,rowRoot,duo,translated,row] <;> omega

theorem start_direct_iff (k) : Direct (Stages.startTape k) ↔ k≤2 := by
  constructor
  · intro h
    by_contra! u
    have len : (Stages.startTape k).length=3+k := by simp [Stages.startTape,base,Stages.pairs];omega
    rcases h with ⟨S,e,q⟩|e|e|d
    · have m : secondPair∈Stages.startTape k := by
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨5,by simp;omega,rfl⟩
      rw [e] at m
      exact q.no_second ((List.mem_append.mp m).resolve_left (by decide))
    · rw [e] at len;change 5=_ at len;omega
    · have e' := congrArg (fun P=>P.take 4) e
      cases k with
      | zero => omega
      | succ k =>
        simp [Stages.startTape,Stages.pairs,List.range'_succ,base,Named.bo,
          Named.prefix4,Named.fourth,Stages.pair] at e'
    · have m : (nodeRow 0 3)∈(Stages.startTape k).dropLast := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2,by rw [List.length_dropLast,len];omega,by rw [List.getElem_dropLast];rfl⟩
      exact absurd (d _ m) (by decide)
  intro l
  interval_cases k
  · exact .inl ⟨_,rfl,show Script .book ([Stages.pair 0 1 2]++[rowRoot .start 3])
        from .extend .seed .root⟩
  · exact .inl ⟨_,rfl,bare_script 1⟩
  · exact .inr (.inl rfl)

#print axioms row_no_second
#print axioms rows_no_second
#print axioms Script.no_second
#print axioms start_direct_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

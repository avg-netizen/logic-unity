import LogicUnity.Lanes.AstraA7.OrbitScope
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

def BandRow (r : R) : Prop :=
  4≤r.1.length ∧ r.1.length≤8 ∧ ((r.1.length=6 → r.2=3) ∧ (8≤r.1.length → r.1.length≤2*r.2+1))
def BandRows (S : Pat) := ∀ r∈S,BandRow r

theorem BandRows.cat (a : BandRows S) (b : BandRows T) : BandRows (S++T) :=
  fun r m=>(List.mem_append.mp m).elim (a r) (b r)

theorem BandRows.tr (a : BandRows S) (f) : BandRows (Uniform.tr f S) := by
  intro r m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  simpa [BandRow,mapRow] using a x u

theorem rows_band (h b c i) (w : RawPairWords.Word) : BandRows (rows h b c i w) := by
  induction w generalizing i with
  | nil => simp [rows,BandRows]
  | cons x w ih =>
    intro t a
    rcases List.mem_cons.mp a with rfl|m
    · cases x <;> simp [BandRow,row]
    exact ih _ _ m

theorem Script.band {a : Role} (p : Script a S) : BandRows S := by
  induction p with
  | extend _ _ s t | child _ _ s t | seq _ _ s t | nest _ _ s t => exact s.cat t
  | replay _ _ _ _ s t => exact s.cat (t.tr _)
  | read _ _ t => exact t
  | ribbon _ _ _ t => exact t.cat (BandRows.cat (by
      simp [BandRows,BandRow,rowNode,pointRow,faceRow]) (rows_band _ _ _ _ _))
  | cap _ t | face _ t => exact t.cat (by simp [BandRows,BandRow,capRow,faceRow])
  | seed | node | root | pair =>
    simp [BandRows,BandRow,rowNode,pointRow,rowRoot,duo,translated,row,Stages.pair]

theorem direct_band (d : Direct P) (long : ¬∀ r∈P.dropLast,r.1.length≤4)
    (bo : P≠Named.bo) : BandRows (P.drop 1) := by
  rcases d with ⟨S,rfl,h⟩|rfl|rfl|h
  · exact h.band
  · exact show BandRows [([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,3,5,6],1)]
      from by simp [BandRows,BandRow]
  · contradiction
  · contradiction

#print axioms BandRows.cat
#print axioms BandRows.tr
#print axioms rows_band
#print axioms Script.band
#print axioms direct_band
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

import LogicUnity.Lanes.AstraA8.HistoryPayment
import LogicUnity.Lanes.AstraA8.HistoryExamples

namespace LogicUnity.Lanes.AstraA8.Transform.History.PaymentExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient

def H₄ := H₃++[nodeRow 3 4]
def H₅ := H₄++[nodeRow 0 5]
def H₆ := H₅++[nodeRow 3 6]
def interior : R := ([3,6,7,8],1)
def W := H₆++[interior]
def top : R := ([3,4,5,6,8,9],3)

theorem built4 : Built [4,3] H₄ :=
  Built.line three (by exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩) (by unfold Clear;decide) (by decide)
theorem built5 : Built [5,4,3] H₅ :=
  Built.line built4 (by exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩) (by unfold Clear;decide) (by decide)
theorem built6 : Built [6,5,4,3] H₆ :=
  Built.line built5 (by exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩) (by unfold Clear;decide) (by decide)

theorem world : Real [4,3] W := by
  have x : Ready [6,5,4,3] H₆ interior :=
    ⟨valid_iff_syntax.mpr (by decide),by decide,
      fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide),
      by unfold Simple;decide,by decide⟩
  have rank := built6.terminal x
  let D : Pat := [nodeRow 3 4,nodeRow 0 5,nodeRow 3 6,interior]
  change Real [4,3] (H₃++D)
  exact reclaim (Γ:=[3]) (H:=H₃) (D:=D) three.real.1
    (by exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩) rank (by unfold Simple;decide) (by unfold Tight OnRows;decide) (by decide)

theorem next_ranked : Ranked (W++[top]) := by
  have s : Six (W++[top]) := by exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have save : Saved [4,3] top := by unfold Saved; decide
  have high : 3≤hd top := by decide
  have len : top.1.length=6 := by decide
  have kind : Raw.case (W++[top])=.M := by decide
  have need : needsTarget [4,3] W top := by unfold needsTarget;decide
  have recv := certified_of_internal_moves world s save high len kind need
    (by unfold Simple;decide) (by unfold Tight OnRows;decide)
  exact fresh_paid world s save high len kind need recv (by unfold Simple;decide)

theorem not_simple_stem : ¬ SimpleStem W top [4,3] := by
  rintro ⟨K,D,e,u,s,_,ease,_,_,cover⟩
  have hit := cover (nodeRow 3 4) (e ▸ (by decide : nodeRow 3 4∈spanRows W top))
    3 (by decide) (by decide) (by decide)
  change 6∈[4,3] ∨ K.length<6 at hit
  have len : K.length<6 := hit.resolve_left (by decide)
  have hm : interior∈W := by decide
  rw [e,List.mem_append] at hm
  rcases hm with m|m
  · have b : Raw.base<+:K :=
      List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..)
        (by simpa [Raw.base] using u.base.1)
    have kv := s.1.prefix b (List.prefix_append ..)
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem m
    have r := kv.rows i hi
    have o := r.own
    rw [eq] at o
    change 7=i+1 at o
    omega
  exact (by decide : ¬ (hd interior<3 ∨ hd interior=src interior)) (ease _ m)

theorem strictly_broader :
    Real [4,3] W ∧ Saved [4,3] top ∧ Horizon [4,3] top ∧ needsTarget [4,3] W top ∧
    ¬ SimpleStem W top [4,3] ∧ Ranked (W++[top]) :=
  ⟨world,by unfold Saved;decide,by unfold Horizon;decide,by unfold needsTarget;decide,
    not_simple_stem,next_ranked⟩

#print axioms world
#print axioms next_ranked
#print axioms not_simple_stem
#print axioms strictly_broader
end LogicUnity.Lanes.AstraA8.Transform.History.PaymentExample


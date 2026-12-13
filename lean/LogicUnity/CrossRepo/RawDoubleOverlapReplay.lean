import LogicUnity.CrossRepo.RawColumnModes

/-! The unseparated column mode can actually replay a
whole older interval, with both cuts supplied by existing
recipient names. No native-starter reachability premise
occurs. The real receiver must already admit a rooted
interpretation; this theorem does not manufacture it. -/
namespace LogicUnity.CrossRepo.RawDoubleOverlapReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy RawMacroLeaves
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open RawColumnModes

variable {l o : Site} {V S U K : Pat} {H B C : List ℕ} {p n : ℕ}

theorem columns_parts (L J R : Row) (p : ℕ) (len : L.length=R.length) :
    leftCol (coreColumns L J R p)=L ∧ separator (coreColumns L J R p)=J ∧
    rightCol (coreColumns L J R p)=R := by
  have atC : leftCount (coreColumns L J R p)=L.length := by
    unfold leftCount
    simp only [coreColumns,List.length_append,List.length_cons,List.length_nil]
    omega
  have tail : (coreColumns L J R p).1.drop L.length=J++R++[p,p+1] := by
    unfold coreColumns
    rw [List.append_assoc L J R,List.append_assoc L,List.drop_left]
  have tailR : (coreColumns L J R p).1.drop (L.length+J.length)=R++[p,p+1] := by
    rw [←List.drop_drop,tail,List.append_assoc,List.drop_left]
  refine ⟨?_,?_,?_⟩
  · unfold leftCol
    rw [atC,coreColumns,List.append_assoc L J R,List.append_assoc L,List.take_left]
  · unfold separator
    rw [atC,tail]
    change (J++R++[p,p+1]).take (L.length+J.length-L.length)=J
    rw [Nat.add_sub_cancel_left,List.append_assoc,List.take_left]
  · unfold rightCol
    rw [atC,show (coreColumns L J R p).2=L.length+J.length from rfl,tailR,len,List.take_left]

/-- Wide even rows with two overlapping cut/receiver
names have the same rank-neutral exact replay once
the actual receiver already has a rooted program. -/
theorem double_overlap_replay
    (donor : rooted n l (H++o.b::o.h::B) S)
    (recipient : rooted C.length o C K)
    (inPrefix : V++S<+:U++K) (oldPin : V.length+1=l.c) (newPin : U.length+1=o.c)
    (size : B.length=C.length)
    (r : Row×ℕ) (eq : r=coreColumns (columnNames l B) [] (columnNames o C) p)
    (v : Valid (U++K++[r])) (s : Stable (U++K))
    (earlier : ∀ g : ℕ→ℕ,(∀ z,z < l.h → g z=z) → Prior l o g) :
    ∃ D, spanRows (U++K) r=D ∧
      Branch (U++K++[r]) (fun _=>U++K++tr (CapMap r) D) ∧
      rooted (B.length+1) o (CapMap r o.h::C) (K++tr (CapMap r) D) := by
  have len : (columnNames l B).length=(columnNames o C).length := by simp [columnNames,size]
  obtain ⟨Lsep,mid,Rsep⟩ : leftCol r=columnNames l B ∧ separator r=[] ∧ rightCol r=columnNames o C := by
    rw [eq]
    exact columns_parts _ _ _ _ len
  have w := rowAt_last v
  have step : 2≤r.2 := by rw [eq];simp [coreColumns,columnNames]
  have ⟨_,lo,hi⟩ := unseparated_cuts w mid step
  rw [Rsep] at lo hi
  change cutLo r=o.h at lo
  change cutHi r=o.b at hi
  have hdEq : hd r=l.h := by rw [eq];rfl
  have image := columns_copy_names w
  rw [Lsep,Rsep] at image
  have wide : 7≤r.1.length := by rw [eq];simp [coreColumns,columnNames];omega
  have names : ∀ x∈columnNames l B,x∈r.1 := by
    intro x m
    rw [eq,coreColumns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))
  exact rooted_table_replay donor recipient inPrefix oldPin newPin size r v s wide lo hi hdEq image names earlier

#print axioms double_overlap_replay
end LogicUnity.CrossRepo.RawDoubleOverlapReplay

import LogicUnity.Lanes.AstraA7.OrbitExcessReady
import LogicUnity.Lanes.AstraA7.OrbitRootedGrowth

/-! Parse the native stage syntax as a single column
program at arbitrary arity. No recursion over sampled
raw calls is used in this syntactic identification. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {B H : List ℕ} {h i b a : ℕ}

private theorem range_columns (b n : ℕ) :
    [b,b+1]++List.range' (b+2) n++[b+n+2,b+n+3]=List.range' b (n+4) := by
  have left : [b,b+1]=List.range' b 2 := by simp [List.range'_succ]
  have right : [b+n+2,b+n+3]=List.range' (b+(2+n)) 2 := by
    simp [List.range'_succ,show b+n+2=b+(2+n) by omega,show b+n+3=b+(2+n)+1 by omega]
  rw [left,List.range'_append_1,right,List.range'_append_1]
  congr 1
  omega

private theorem prepared_even (oh : o.h=h) (ob : o.b=b) (oc : o.c=b+1) :
    balancedRibbon l o B (slotColumns o.c B.length) i a (o.c+B.length+1) =
      Stages.face (columnNames l B++[i,a]) h b (B.length+2) := by
  have ln : (columnNames l B++[i,a]).length=B.length+5 := by simp [columnNames]
  unfold balancedRibbon columns Stages.face
  rw [List.take_of_length_le (by omega)]
  have p0 : b+1+B.length+1=b+B.length+2 := by omega
  apply Prod.ext
  · simp only [columnNames,slotColumns,List.reverse_reverse,oh,ob,oc,p0,List.append_nil]
    have rr := range_columns b B.length
    rw [show B.length+2+2=B.length+4 by omega,←rr]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · simp [columnNames]

theorem evens_are_prepared (oh : o.h=h) (ob : o.b=b) (oc : o.c=b+1)
    (oldest : i::B=H++[a]) :
    Stages.evens (columnNames l B++[i]) h b (B.length+2) =
      [rowNode l h b,faceRow l a h b (b+1)]++prepareColumns l o B i := by
  induction B generalizing H i with
  | nil =>
    have ha : i=a := by
      have e := congrArg List.getLast? oldest
      simpa [List.getLast?_append] using e
    subst a
    rfl
  | cons x B ih =>
    have L : columnNames l (x::B)++[i]=(columnNames l B++[x])++[i] := by
      simp [columnNames,List.reverse_cons,List.append_assoc]
    have old : x::B=H.tail++[a] := by
      cases H with
      | nil => simp at oldest
      | cons y H => exact (List.cons.inj oldest).2
    have earlier : Stages.evens (columnNames l (x::B)++[i]) h b (B.length+2)=
        Stages.evens (columnNames l B++[x]) h b (B.length+2) := by
      unfold Stages.evens
      apply List.map_congr_left
      intro m mm
      have lt := List.mem_range.mp mm
      unfold Stages.face
      rw [L,List.take_append_of_le_length (by simp [columnNames];omega)]
    have atLast : (B.length+2)+1=(x::B).length+2 := by simp
    rw [←atLast,Stages.evens,List.range_succ,List.map_append,List.map_singleton,
      ←Stages.evens,earlier,ih old,prepareColumns,←List.append_assoc]
    have e : Stages.face (columnNames l (x::B)++[i]) h b (B.length+2) =
        balancedRibbon l o B (slotColumns o.c B.length) x i (o.c+B.length+1) := by
      rw [L,List.append_assoc]
      exact (prepared_even oh ob oc).symm
    rw [e]

theorem excess_is_native_cap (oh : o.h=h) (ob : o.b=b) (oc : o.c=b+1) :
    excessRibbon l o B i (o.c+B.length+1) =
      Stages.cap (columnNames l B++[i]) h b (B.length+2) := by
  unfold excessRibbon columns Stages.cap
  have p0 : b+1+B.length+1=b+B.length+2 := by omega
  apply Prod.ext
  · simp only [columnNames,slotColumns,List.reverse_reverse,oh,ob,oc,p0,List.append_nil]
    have rr := range_columns b B.length
    rw [show B.length+2+2=B.length+4 by omega,←rr]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · simp [columnNames]

theorem excess_stage_shape (oh : o.h=h) (ob : o.b=b) (oc : o.c=b+1)
    (oldest : i::B=H++[a]) :
    proposedStage l (h::i::B) b 0 =
      [rowNode l h b]++([faceRow l a h b (b+1)]++
        (prepareColumns l o B i ++ [excessRibbon l o B i (o.c+B.length+1)])) := by
  have names : stageNames l (h::i::B)=columnNames l B++[i] := by
    unfold stageNames columnNames
    rw [List.reverse_cons,←List.cons_append,List.dropLast_concat]
    simp [List.reverse_cons]
  unfold proposedStage
  rw [names]
  change Stages.evens (columnNames l B++[i]) h b (B.length+2) ++
    [Stages.cap (columnNames l B++[i]) h b (B.length+2)]=_
  rw [evens_are_prepared oh ob oc oldest,←excess_is_native_cap oh ob oc]
  simp only [List.cons_append,List.nil_append]

#print axioms excess_stage_shape
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

import LogicUnity.Lanes.AstraA7.OrbitBalancedRibbon

/-! Build all receiver frames, oldest to newest, in one
induction. The old actions may have arbitrary contents;
only the saved chain is transferred. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {X : StackMark} {H B : List ℕ} {j h b c : ℕ} {F : R}

def slotColumns (c n : ℕ) : List ℕ := (List.range' (c+1) n).reverse

@[simp] theorem slotColumns_len (c n : ℕ) : (slotColumns c n).length=n := by
  simp [slotColumns]

theorem slotColumns_step (c n : ℕ) : slotColumns c (n+1)=(c+n+1)::slotColumns c n := by
  simp [slotColumns,List.range'_1_concat,Nat.add_right_comm]

def prepareColumns (l o : Site) : List ℕ → ℕ → Pat
  | [],_ => []
  | i::L,j => prepareColumns l o L i ++
      [balancedRibbon l o L (slotColumns o.c L.length) i j (o.c+L.length+1)]

@[simp] theorem prepareColumns_len (l o : Site) (L : List ℕ) (j : ℕ) :
    (prepareColumns l o L j).length=L.length := by
  induction L generalizing j with
  | nil => rfl
  | cons i L ih => simp [prepareColumns,ih]

theorem slotColumns_below {c n x : ℕ} (m : x∈slotColumns c n) : x < c+n+1 := by
  simp only [slotColumns,List.mem_reverse,List.mem_range'] at m
  omega

private theorem balanced_head (l o : Site) (B C : List ℕ) (i j p : ℕ) :
    RootHead (C.headD o.c) [balancedRibbon l o B C i j p] := by
  refine ⟨_,[],rfl,?_,?_⟩
  · simp [balancedRibbon,columns,columnNames]
  · have terminal (U : Row) (x : ℕ) : fromEnd (U++[x,p,p+1]) 3=x := by
      unfold fromEnd
      rw [show (U++[x,p,p+1]).length-3=U.length by simp,
        List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      rfl
    cases C with
    | nil =>
      have eq : (balancedRibbon l o B [] i j p).1 =
          (columnNames l B++[i,j,o.h,o.b])++[o.c,p,p+1] := by
        simp [balancedRibbon,columns,columnNames,List.append_assoc]
      rw [eq]
      exact terminal _ _
    | cons x C =>
      have eq : (balancedRibbon l o B (x::C) i j p).1 =
          (columnNames l B++[i,j,o.h,o.b,o.c]++C.reverse)++[x,p,p+1] := by
        simp [balancedRibbon,columns,columnNames,List.reverse_cons,List.append_assoc]
      rw [eq]
      exact terminal _ _

/-- Every balanced prefix before the final excess read
installs its full rooted frame list. -/
theorem prepared_columns {hh : rootStackWorld.top X < h} {hb : h < b} {bc : b < c}
    (shape : X.aims=H++j::B)
    (seed : AnchorRich (.up (rootStackDeck X hh hb bc)) [F]) :
    let o := Site.up (rootStackDeck X hh hb bc)
    rooted B.length o (slotColumns o.c B.length) ([F]++prepareColumns X.site o B j) := by
  let o := Site.up (rootStackDeck X hh hb bc)
  induction B generalizing H j with
  | nil => exact ⟨rfl,seed⟩
  | cons i B ih =>
    have shape' : X.aims=(H++[j])++i::B := by simpa [List.append_assoc] using shape
    have q := ih shape'
    let C := slotColumns o.c B.length
    let p := o.c+B.length+1
    let S := [F]++prepareColumns X.site o B i
    let r := balancedRibbon X.site o B C i j p
    have action : Allows (rooted B.length) o C p [r] := by
      have w := balanced_ribbon_allows (hh:=hh) (hb:=hb) (bc:=bc) (p:=p) (C:=C) shape
        (by simp [C])
      rwa [show C.length=B.length by simp [C]] at w
    change rooted (B.length+1) o (slotColumns o.c (B.length+1))
      ([F]++(prepareColumns X.site o B i++[r]))
    rw [slotColumns_step,←List.append_assoc]
    exact ⟨by omega,fun _ m=>slotColumns_below m,S,[r],rfl,
      by simp [S];omega,q,action,balanced_head ..⟩

theorem slotColumns_map (f : ℕ→ℕ) (c n : ℕ) (t : Tail c f) :
    (slotColumns c n).map f=slotColumns (f c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slotColumns_step,slotColumns_step,List.map_cons,ih]
    rw [show c+n+1=c+(n+1) by omega,t.add,Nat.add_assoc]

theorem prepareColumns_map {l l' o o' : Site} {f : ℕ→ℕ} (a : Across l l' f)
    (bh : f o.h=o'.h) (bb : f o.b=o'.b) (bc : f o.c=o'.c)
    (t : Tail o.c f) (L : List ℕ) (j : ℕ) :
    tr f (prepareColumns l o L j)=prepareColumns l' o' (L.map f) (f j) := by
  induction L generalizing j with
  | nil => rfl
  | cons i L ih =>
    have tp : Tail (o.c+L.length+1) f := t.after (by omega)
    have q : f (o.c+L.length+1)=o'.c+L.length+1 := by
      rw [show o.c+L.length+1=o.c+(L.length+1) by omega,t.add,bc,Nat.add_assoc]
    rw [prepareColumns,List.map_cons,prepareColumns,tr_add,ih]
    unfold balancedRibbon
    rw [columns_translate _ _ _ _ _ _ tp,columnNames_move a,show (columnNames o (slotColumns o.c L.length)).map f=
      columnNames o' ((slotColumns o.c L.length).map f) from by simp [columnNames,List.map_reverse,bh,bb,bc],
      slotColumns_map _ _ _ t,bc,List.length_map,q]
    rfl

#print axioms prepared_columns
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

import LogicUnity.Lanes.AstraA7.OrbitRootedTwelve

/-! Both balanced and excess caps are column transfers.
The optional separate stop is present in the balanced
case; in the excess case it is also the first receiver
name. The two cases share one calculation at every
finite arity. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def columns (L R : Row) (i : ℕ) (J : Row) (p : ℕ) : Row×ℕ :=
  (L++[i]++J++R++[p,p+1],L.length+1+J.length)

theorem columns_translate (f : ℕ→ℕ) (L R J : Row) (i p : ℕ) (t : Tail p f) :
    tr f [columns L R i J p]=[columns (L.map f) (R.map f) (f i) (J.map f) (f p)] := by
  simp [tr,mapRow,columns,t.add]

theorem columns_width (L R J : Row) (i p : ℕ) (eq : L.length=R.length) :
    (columns L R i J p).1.length=2*L.length+3+J.length := by
  simp only [columns,List.length_append,List.length_cons,List.length_nil]
  omega

theorem columns_cutLo (L R J : Row) (i p : ℕ) (eq : L.length=R.length) :
    cutLo (columns L R i J p)=i := by
  unfold cutLo fromEnd
  rw [columns_width _ _ _ _ _ eq]
  simp only [columns]
  rw [show 2*L.length+3+J.length-(L.length+1+J.length+2)=L.length by omega]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

theorem columns_cutHi (L R J : Row) (i p : ℕ) (eq : L.length=R.length) (pos : R≠[]) :
    cutHi (columns L R i J p)=J.headD (R.headD 0) := by
  unfold cutHi fromEnd
  rw [columns_width _ _ _ _ _ eq]
  simp only [columns]
  rw [show 2*L.length+3+J.length-(L.length+1+J.length+1)=(L++[i]).length by simp;omega]
  rw [List.append_assoc (L++[i]) J R,List.append_assoc (L++[i]),List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  cases J with
  | nil => cases R with
    | nil => contradiction
    | cons => rfl
  | cons => rfl

theorem columns_head (L R J : Row) (i p : ℕ) (pos : L≠[]) :
    hd (columns L R i J p)=L.headD 0 := by
  cases L with
  | nil => contradiction
  | cons => rfl

theorem columns_image (L R J : Row) (i p : ℕ) (eq : L.length=R.length)
    (inc : Increasing (columns L R i J p).1) :
    L.map (CapMap (columns L R i J p))=R := by
  let t := columns L R i J p
  apply List.ext_getElem (by simpa using eq)
  intro k mk nk
  have kl : k < L.length := by simpa using mk
  have kt : k < t.1.length := by rw [columns_width _ _ _ _ _ eq];omega
  have has : t.1[k]=L[k] := by
    have eqt : t.1=L++([i]++J++R++[p,p+1]) := by simp [t,columns,List.append_assoc]
    simp only [eqt,List.getElem_append_left kl]
  have loc : t.1.idxOf L[k]=k := by rw [←has]; exact inc.nodup.idxOf_getElem _ _
  have ci : L.length < t.1.length := by rw [columns_width _ _ _ _ _ eq];omega
  have e : t.1[L.length]=i := by
    have eqt : t.1=L++(i::(J++R++[p,p+1])) := by simp [t,columns,List.append_assoc]
    simp [eqt,List.getElem_append_right]
  have lt : L[k] < i := by
    rw [←has,←e]
    exact (List.pairwise_iff_getElem.mp inc) _ _ kt ci kl
  have notlo : ¬ L[k] < hd t := by
    have pos : L≠[] := by intro no; simp [no] at kl
    rw [columns_head _ _ _ _ _ pos]
    cases L with
    | nil => contradiction
    | cons u U =>
      cases k with
      | zero => exact lt_irrefl _
      | succ k =>
        have h : 0 < t.1.length := by omega
        have r := (List.pairwise_iff_getElem.mp inc) 0 (k+1) h kt (by omega)
        have head : t.1[0]=u := rfl
        rw [head,has] at r
        exact r.le.not_gt
  rw [List.getElem_map]
  change CapMap t (getElem L k kl)=getElem R k nk
  unfold CapMap
  have cut : cutLo t=i := columns_cutLo _ _ _ _ _ eq
  rw [if_neg notlo,cut,if_pos lt,loc]
  change (L++[i]++J++R++[p,p+1]).getD (k+(L.length+1+J.length)) 0=R[k]
  have left : (L++[i]++J).length=L.length+1+J.length := by simp;omega
  rw [List.append_assoc (L++[i]++J),List.getD_append_right _ _ _ _ (by omega)]
  rw [show k+(L.length+1+J.length)-(L++[i]++J).length=k by omega,
    List.getD_append _ _ _ _ nk,List.getD_eq_getElem _ _ nk]

theorem columns_balanced_even (L R : Row) (i j p : ℕ) (eq : L.length=R.length) :
    suitable (columns L R i [j] p).1=false := by
  rw [suitable,columns_width _ _ _ _ _ eq]
  have h : (2*L.length+3+1)%2=0 := by omega
  simp [h]

theorem columns_excess_odd (L R : Row) (i p : ℕ) (eq : L.length=R.length)
    (pos : 0 < L.length) :
    suitable (columns L R i [] p).1=true := by
  rw [suitable,columns_width _ _ _ _ _ eq]
  simp [show 3 < 2*L.length+3 by omega]

/-- The previously proved W12 is one balanced column
transfer; the native reopening W11 is one excess transfer. -/
theorem w12_columns (l : Site) (a i j h b c p q : ℕ) :
    capTwelve l a i j h b c p q=columns [l.h,l.b,l.c,a] [h,b,c,p] i [j] q := rfl

#print axioms columns_image
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

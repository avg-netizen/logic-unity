import LogicUnity.Lanes.AstraA7.OrbitColumnReplay

/-! Every valid native row is two equal columns with zero,
one, or two separating entries. The unseparated mode
puts the cuts in the receiver column itself. This is
not the same world geometry as the two modes already
closed by the native starter proof. -/
namespace LogicUnity.CrossRepo.RawColumnModes
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

def coreColumns (L J R : Row) (p : ℕ) : Row×ℕ :=
  (L++J++R++[p,p+1],L.length+J.length)

def leftCount (r : Row×ℕ) : ℕ := r.1.length-(r.2+2)
def leftCol (r : Row×ℕ) : Row := r.1.take (leftCount r)
def separator (r : Row×ℕ) : Row := (r.1.drop (leftCount r)).take (r.2-leftCount r)
def rightCol (r : Row×ℕ) : Row := (r.1.drop r.2).take (leftCount r)

theorem counts {r : Row×ℕ} {p : ℕ} (u : RowAt p r) :
    leftCount r ≤ r.2 ∧ r.2 ≤ leftCount r+2 ∧ leftCount r+r.2+2=r.1.length := by
  have fit := u.step_fits
  rcases u.step with o|s|b
  · unfold leftCount;omega
  · unfold leftCount;omega
  · rcases b.2.2 with h|h <;> unfold leftCount <;> omega

theorem columns_lengths {r : Row×ℕ} {p : ℕ} (u : RowAt p r) :
    (leftCol r).length=leftCount r ∧ (rightCol r).length=leftCount r ∧
    (separator r).length=r.2-leftCount r := by
  have e := counts u
  simp only [leftCol,rightCol,separator,List.length_take,List.length_drop]
  omega

theorem all_rows_columns {r : Row×ℕ} {p : ℕ} (u : RowAt p r) :
    r=coreColumns (leftCol r) (separator r) (rightCol r) p ∧ (separator r).length≤2 := by
  have ⟨lo,hi,ln⟩ := counts u
  have ⟨lL,rL,cL⟩ := columns_lengths u
  refine ⟨?_,by rw [cL];omega⟩
  have own : r.1.drop (r.2+leftCount r)=[p,p+1] := by
    have fl : r.1.length-2 < r.1.length := by omega
    have gl : r.1.length-1 < r.1.length := by omega
    have ofirst : r.1[r.1.length-2]=p := by
      have e := u.own
      change r.1.getD (r.1.length-2) 0=p at e
      rwa [List.getD_eq_getElem _ _ fl] at e
    have osecond : r.1[r.1.length-1]=p+1 := by
      have e := u.next
      change r.1.getD (r.1.length-1) 0=p+1 at e
      rwa [List.getD_eq_getElem _ _ gl] at e
    have e : r.2+leftCount r=r.1.length-2 := by omega
    rw [e]
    apply List.ext_getElem (by simp;omega)
    intro i h i'
    have tiny : i < 2 := i'
    rw [List.getElem_drop]
    interval_cases i
    · simpa using ofirst
    · simpa [show r.1.length-2+1=r.1.length-1 by omega] using osecond
  refine Prod.ext ?_ (by simp [coreColumns,lL,cL];omega)
  change r.1=leftCol r++separator r++rightCol r++[p,p+1]
  rw [←own,List.append_assoc (leftCol r++separator r)]
  have e : rightCol r++r.1.drop (r.2+leftCount r)=r.1.drop r.2 := by
    rw [rightCol,show r.1.drop (r.2+leftCount r)=(r.1.drop r.2).drop (leftCount r) by rw [List.drop_drop],
      List.take_append_drop]
  rw [e,List.append_assoc]
  have f : separator r++r.1.drop r.2=r.1.drop (leftCount r) := by
    unfold separator
    rw [show r.1.drop r.2=(r.1.drop (leftCount r)).drop (r.2-leftCount r) by rw [List.drop_drop];congr 1;omega,
      List.take_append_drop]
  rw [f,leftCol,List.take_append_drop]

theorem columns_copy_names {r : Row×ℕ} {p : ℕ} (u : RowAt p r) :
    (leftCol r).map (CapMap r)=rightCol r := by
  have ⟨lo,hi,ln⟩ := counts u
  have ⟨lL,rL,cL⟩ := columns_lengths u
  have idx : leftCount r < r.1.length := by have := u.step_pos;omega
  apply List.ext_getElem (by simp [lL,rL])
  intro k mk nk
  have kL : k < leftCount r := by simpa [lL] using mk
  have kR : k < r.1.length := by omega
  rw [List.getElem_map]
  change CapMap r (getElem (leftCol r) k (by omega))=getElem (rightCol r) k nk
  have gL : getElem (leftCol r) k (by omega)=r.1[k]'(kR) := by
    unfold leftCol
    exact List.getElem_take
  have gR : getElem (rightCol r) k nk=r.1[r.2+k]'(by omega) := by
    unfold rightCol
    rw [List.getElem_take,List.getElem_drop]
  rw [gL,gR]
  have cz : cutLo r=r.1[leftCount r] := by
    change r.1.getD (leftCount r) 0=r.1[leftCount r]
    exact List.getD_eq_getElem _ _ idx
  have lt : r.1[k] < cutLo r := by
    rw [cz]
    exact (List.pairwise_iff_getElem.mp u.increasing) _ _ kR idx kL
  have head : ¬r.1[k] < hd r := by
    have p0 : 0 < r.1.length := by omega
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ p0]
    rcases Nat.eq_zero_or_pos k with rfl|p
    · exact lt_irrefl _
    · exact (List.pairwise_iff_getElem.mp u.increasing _ _ p0 kR p).le.not_gt
  unfold CapMap
  rw [if_neg head,if_pos lt,u.increasing.nodup.idxOf_getElem _ _]
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [Nat.add_comm k r.2]

/-- Zero separators means the donor starts precisely
at the first receiver name. With step at least two,
both cut addresses are already in that column. -/
theorem unseparated_cuts {r : Row×ℕ} {p : ℕ} (u : RowAt p r)
    (mode : separator r=[]) (step : 2≤r.2) :
    r.1.length=2*r.2+2 ∧ cutLo r=(rightCol r).getD 0 0 ∧ cutHi r=(rightCol r).getD 1 0 := by
  have ⟨lo,hi,ln⟩ := counts u
  have ⟨lL,rL,cL⟩ := columns_lengths u
  rw [mode,List.length_nil] at cL
  have e : leftCount r=r.2 := by omega
  refine ⟨by omega,?_,?_⟩
  · have j : r.2 < r.1.length := by omega
    have j' : 0 < (rightCol r).length := by omega
    rw [List.getD_eq_getElem _ _ j']
    unfold rightCol cutLo fromEnd
    rw [List.getElem_take,List.getElem_drop,show r.1.length-(r.2+2)=r.2+0 by omega,
      List.getD_eq_getElem _ _ (by omega)]
  · have j : r.2+1 < r.1.length := by omega
    have j' : 1 < (rightCol r).length := by omega
    rw [List.getD_eq_getElem _ _ j']
    unfold rightCol cutHi fromEnd
    rw [List.getElem_take,List.getElem_drop,show r.1.length-(r.2+1)=r.2+1 by omega,
      List.getD_eq_getElem _ _ (by omega)]

#print axioms all_rows_columns
#print axioms columns_copy_names
#print axioms unseparated_cuts
end LogicUnity.CrossRepo.RawColumnModes

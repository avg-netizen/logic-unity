import LogicUnity.Lanes.AstraA8.HistoryRootPaddedWorlds

/-! Decide the exact geometric prerequisite for promoting
an unowned caller. Its owner and successor are rebuilt.
Every *other* position must already belong to the native
archive. The rank certificate is a separate obligation. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {g : ℕ→ℕ} {n b : ℕ} {s t : R} {P Q : Pat}

def olderRefs (s : R) : Row := s.1.take (s.1.length-2)

def NativeRefs (g : ℕ→ℕ) (n : ℕ) (s : R) : Prop :=
  ∀ x∈olderRefs s, ∃ i≤n,g i=x

def retractOwner (g : ℕ→ℕ) (n x : ℕ) : ℕ :=
  Nat.findGreatest (fun i=>g i≤x) n

theorem retract_exact (m : StrictMono g) {i x : ℕ} (bound : i≤n) (eq : g i=x) :
    retractOwner g n x=i := by
  have e : g i≤x := eq.le
  have q : i≤retractOwner g n x := Nat.le_findGreatest bound e
  have r : g (retractOwner g n x)≤x := Nat.findGreatest_spec (P:=fun j=>g j≤x) bound e
  have upper : g (retractOwner g n x)≤g i := r.trans_eq eq.symm
  exact (m.le_iff_le.mp upper).antisymm q

def projectedCaller (g : ℕ→ℕ) (n : ℕ) (s : R) : R :=
  ((olderRefs s).map (retractOwner g n)++[n+1,n+1+1],s.2)

private theorem target_retract {x : ℕ} (m : StrictMono g)
    (inG : ∃ i≤n,g i=x) : retractOwner g n x≤n ∧ g (retractOwner g n x)=x := by
  obtain ⟨i,il,e⟩ := inG
  simpa only [retract_exact m il e] using And.intro il e

private theorem refs_length {i : ℕ} (row : RowAt i s) : (olderRefs s).length+2=s.1.length := by
  have sz := row.nontrivial
  unfold olderRefs
  rw [List.length_take,Nat.min_eq_left (by omega)]
  omega

private theorem refs_law (xs : Row) (x y st : ℕ) :
    olderRefs (xs++[x,y],st)=xs := by simp [olderRefs]

private theorem ref_core_eq {i : ℕ} (row : RowAt i s) :
    s.1.dropLast=olderRefs s++[i] := by
  conv_lhs => rw [row_split_last row]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  rfl

theorem projected_caller_row (m : StrictMono g) (row : RowAt b s) (cover : NativeRefs g n s) :
    RowAt (n+1) (projectedCaller g n s) := by
  have sz : (projectedCaller g n s).1.length=s.1.length := by
    change ((olderRefs s).map (retractOwner g n)++[n+1,n+1+1]).length=s.1.length
    simp only [List.length_append,List.length_map]
    exact refs_length row
  have asc : List.Pairwise (·<·) (olderRefs s) :=
    row.increasing.sublist (List.take_sublist _ _)
  have mapped : List.Pairwise (·<·) ((olderRefs s).map (retractOwner g n)) := by
    rw [List.pairwise_map]
    apply asc.imp_of_mem
    intro x y mx my lt
    apply m.lt_iff_lt.mp
    rwa [(target_retract m (cover x mx)).2,(target_retract m (cover y my)).2]
  have corners := fromEnd_pair ((olderRefs s).map (retractOwner g n)) (n+1) (n+1+1)
  refine ⟨?_,sz.symm ▸ row.nontrivial,corners.1,corners.2,?_⟩
  · change List.Pairwise (·<·) ((olderRefs s).map (retractOwner g n)++[n+1,n+1+1])
    refine List.pairwise_append.mpr ⟨mapped,by simp,?_⟩
    intro x mx y my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
    have bound := (target_retract m (cover z mz)).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at my
    rcases my with rfl|rfl <;> omega
  change StepAllowed (projectedCaller g n s).1.length s.2
  rw [sz]
  exact row.step

theorem projected_caller_exact (m : StrictMono g) (row : RowAt b s) (_gap : g n<b)
    (cover : NativeRefs g n s) :
    roleRow (retargetOwner g n b) (projectedCaller g n s)=s := by
  let r := projectedCaller g n s
  let h := retargetOwner g n b
  have nr := projected_caller_row m row cover
  have e : (olderRefs r).map h=olderRefs s := by
    unfold r projectedCaller
    rw [refs_law,List.map_map]
    conv_rhs => rw [←List.map_id (olderRefs s)]
    exact List.map_congr_left (fun x mx=>by
      obtain ⟨lo,eq⟩ := target_retract m (cover x mx)
      exact (retarget_old lo).trans eq)
  have atNext : h (n+1)=b := retarget_next ..
  apply Prod.ext
  · change r.1.dropLast.map h++[h (fromEnd r.1 2)+1]=s.1
    rw [ref_core_eq nr,List.map_append,List.map_singleton,nr.own,e,atNext,List.append_assoc]
    exact (row_split_last row).symm
  rfl

theorem caller_width_exact (_m : StrictMono g) (row : RowAt b s) (_cover : NativeRefs g n s) :
    (projectedCaller g n s).1.length=s.1.length := by
  change ((olderRefs s).map (retractOwner g n)++[n+1,n+1+1]).length=s.1.length
  simp only [List.length_append,List.length_map]
  exact refs_length row

/-- All and only the old references whose owners exist
in the native tape admit a role-correct lift of the
actual caller. A successor marker never blocks a lift. -/
theorem padded_caller_iff (m : StrictMono g) (row : RowAt b s) (gap : g n<b) :
    NativeRefs g n s ↔ ∃ r, RowAt (n+1) r ∧ roleRow (retargetOwner g n b) r=s := by
  refine ⟨fun c=>⟨_,projected_caller_row m row c,projected_caller_exact m row gap c⟩,?_⟩
  rintro ⟨r,rr,rfl⟩ x mx
  have e : olderRefs (roleRow (retargetOwner g n b) r)=(olderRefs r).map (retargetOwner g n b) := by
    have shape : (roleRow (retargetOwner g n b) r).1=
        (olderRefs r).map (retargetOwner g n b)++[b,b+1] := by
      change r.1.dropLast.map (retargetOwner g n b)++[_]=_
      rw [ref_core_eq rr,List.map_append,List.map_singleton,rr.own,retarget_next,List.append_assoc]
      rfl
    have same : roleRow (retargetOwner g n b) r=
        ((olderRefs r).map (retargetOwner g n b)++[b,b+1],r.2) := Prod.ext shape rfl
    exact (congrArg olderRefs same).trans (refs_law ..)
  rw [e] at mx
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mx
  have old : i≤n := by
    have inR : i∈r.1.dropLast := by rw [ref_core_eq rr];exact List.mem_append_left _ mi
    have li := role_core_le_owner rr inR
    have ne : i≠n+1 := by
      intro eq
      subst i
      have ord := rr.increasing
      change List.Pairwise (·<·) r.1 at ord
      rw [row_split_last rr] at ord
      exact (Nat.lt_irrefl _) ((List.pairwise_append.mp ord).2.2 _ mi _ (by simp))
    omega
  exact ⟨i,old,(retarget_old old).symm⟩

/-- In the high-head case the lifted caller is Clean
with exactly its old width and step. If the actual copy
fits, so does the projected copy even when the actual span
crosses any number of root gaps. -/
theorem projected_high_caller
    (h : RoleShadow g P Q) (v : Unbounded.Tape P) (w : Unbounded.Tape (Q++[s]))
    (big : 3≤hd s) (cover : NativeRefs g P.length s) (fit : Fits s (spanRows Q s)) :
    let r := projectedCaller g P.length s
    let f := retargetOwner g P.length (Q.length+1)
    Unbounded.Tape (P++[r]) ∧ 3≤hd r ∧ Fits r (spanRows P r) ∧
      r.1.length=s.1.length ∧ r.2=s.2 ∧ roleRow f r=s := by
  intro r f
  have vlen := v.1.base_len
  have gLast : g P.length≤Q.length := by
    have row := (h.atRow (P.length-1) (by omega)).1
    rwa [Nat.sub_add_cancel (by omega : 1≤P.length)] at row
  have win := rowAt_last w.1
  have row := projected_caller_row h.mono win cover
  have same : roleRow f r=s := projected_caller_exact h.mono win (by omega : g P.length<Q.length+1) cover
  have head : 3≤hd r := by
    by_contra! small
    have fix : f (hd r)=hd r := (retarget_old ((show hd r≤P.length by omega))).trans (h.fix _ (by omega))
    have eqH : hd (roleRow f r)=f (hd r) := role_head row
    rw [←same,eqH,fix] at big
    omega
  have wid : r.1.length=s.1.length := caller_width_exact h.mono win cover
  have neat : Nice r := by
    have nice :=  clean_tail w.1 w.2 (by
      have hb : P.length≤g P.length := h.mono.id_le _
      omega) s (by simp)
    rcases nice with ⟨a,b,e⟩|⟨p,a,b,lo,e⟩|hi
    · rw [e] at big
      change 3≤0 at big
      omega
    · rw [e] at big
      change 3≤0 at big
      omega
    exact .inr (.inr ⟨head,by simpa only [suitable,wid] using hi.2⟩)
  have vr : Unbounded.Tape (P++[r]) := ⟨valid_snoc v.1 row,clean_app v.2 (fun _ m=>List.mem_singleton.mp m ▸ neat)⟩
  have full := h.extend_owner v.1 same.symm
  have endAt : f (P.length+1)=Q.length+1 := retarget_next ..
  have wt : Valid (Q++[roleRow f r]) := same.symm ▸ w.1
  have ft : Fits (roleRow f r) (spanRows Q (roleRow f r)) := by rw [same];exact fit
  have pulled := shadow_read_fits (full.drop_terminal endAt).2 vr.1 wt head ft
  exact ⟨vr,head,pulled,wid,rfl,same⟩

#print axioms padded_caller_iff
#print axioms projected_high_caller
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

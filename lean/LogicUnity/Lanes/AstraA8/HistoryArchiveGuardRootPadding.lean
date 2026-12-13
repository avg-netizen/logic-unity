import LogicUnity.Lanes.AstraA8.HistoryArchiveCutThreshold

/-! Pure root padding preserves the archive check.
A padded owner and its rebuilt successor marker
are above the queried head, so they cannot create
a dormant old role. The physical safe cutoff may
still move into a gap in the mapped addresses. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Δ : List ℕ} {L : Finset ℕ} {P Q : Pat} {r : R} {g : ℕ→ℕ}
variable {b x i : ℕ}

theorem dormantBelow_rename (strict : StrictMono g) (fixed : ∀ x≤2,g x=x) :
    dormantBelow (Δ.map g) (L.image g) (g b) (g x) ↔ dormantBelow Δ L b x := by
  have high : 3≤g x ↔ 3≤x := by
    constructor
    · intro hx
      by_contra! no
      rw [fixed _ (by omega)] at hx
      omega
    · intro hx
      exact hx.trans (strict.id_le _)
  have paid : g x∈Δ.map g ↔ x∈Δ := by
    constructor
    · intro m
      obtain ⟨y,my,e⟩ := List.mem_map.mp m
      exact strict.injective e ▸ my
    exact List.mem_map_of_mem
  have live : g x∈L.image g ↔ x∈L := by
    constructor
    · intro m
      obtain ⟨y,my,e⟩ := Finset.mem_image.mp m
      exact strict.injective e ▸ my
    exact Finset.mem_image_of_mem _
  simp only [dormantBelow,high,strict.lt_iff_lt,paid,live]

private theorem role_core_read_below {s : R} (row : RowAt i s)
    (bound : y < g i+1) (used : y∈(roleRow g s).1) :
    ∃ x∈s.1.dropLast,g x=y := by
  change y∈s.1.dropLast.map g++[g (fromEnd s.1 2)+1] at used
  rw [row.own] at used
  rcases List.mem_append.mp used with found|last
  · exact List.mem_map.mp found
  have e := List.mem_singleton.mp last
  omega

/-- The query result is invariant under arbitrary
order-preserving role placement with canonical root
rows in unowned gaps. Markers are interpreted by
their owner, never by a global pointwise mapping. -/
theorem root_padding_preserves_dormant_archive_guard
    (sh : RoleShadow g P Q) (root : RootPadding g P Q) (vp : Valid P) (vq : Valid Q)
    (tag : RowAt i r) (pos : 0 < cutLo r) :
    archiveDormantGuard (Δ.map g) (L.image g) (g b) Q (roleRow g r)=
      archiveDormantGuard Δ L b P r := by
  obtain ⟨cutL,cutH⟩ := role_cuts (g:=g) tag
  have headEq := role_head (g:=g) tag
  have headCut := head_le_cut tag.increasing tag.step_fits
  have posQ : 0 < cutLo (roleRow g r) := by rw [cutL];exact pos.trans_le (sh.mono.id_le _)
  apply Bool.eq_iff_iff.mpr
  rw [archiveDormantGuard_iff,archiveDormantGuard_iff]
  apply Iff.not
  constructor
  · rintro ⟨s,sp,y,ys,dorm,lt⟩
    obtain ⟨j,hj,jEq,lower,upper⟩ := (span_member_iff_index posQ).mp sp
    have yOwner : y < j+1 := by
      rw [headEq] at lt
      rw [cutL] at lower
      exact (lt.trans_le (sh.mono.monotone headCut)).trans_le lower
    by_cases native : ∃ a,0 < a∧ a≤P.length ∧ g a=j+1
    · obtain ⟨a,a0,al,ja⟩ := native
      have ak : a-1 < P.length := by omega
      obtain ⟨qBound,same⟩ := sh.atRow (a-1) ak
      have eq : g (a-1+1)=j+1 := by rwa [show a-1+1=a by omega]
      rw [eq,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj,jEq] at same
      have tagP := vp.rows (a-1) ak
      have own : RowAt a P[a-1] := by
        convert tagP using 1; omega
      have lowerP : cutLo r≤a := by
        rw [cutL,←ja] at lower
        exact sh.mono.le_iff_le.mp lower
      have upperP : a < cutHi r := by
        rw [cutH,←ja] at upper
        exact sh.mono.lt_iff_lt.mp upper
      have ps : P[a-1]∈spanRows P r := (span_member_iff_index pos).mpr
        ⟨a-1,ak,rfl,by omega,by omega⟩
      rw [same] at ys
      obtain ⟨x,mx,xy⟩ := role_core_read_below own (by omega) ys
      refine ⟨P[a-1],ps,x,List.mem_of_mem_dropLast mx,?_ ,?_⟩
      · rw [←xy] at dorm
        exact (dormantBelow_rename sh.mono sh.fix).mp dorm
      exact sh.mono.lt_iff_lt.mp (by rwa [headEq,←xy] at lt)
    have ghost : Unowned g P.length (j+1) :=
      fun a a0 cap eq=>native ⟨a,a0,cap,eq⟩
    obtain ⟨a,z,e⟩ := root j hj ghost
    have validS : RowAt (j+1) s := jEq ▸ vq.rows j hj
    have eqs : s=([0,1,2,a,z],2) := jEq.symm.trans e
    have jOwn := validS.own
    rw [eqs] at jOwn ys
    change a=j+1 at jOwn
    have jNext := validS.next
    rw [eqs] at jNext
    change z=j+1+1 at jNext
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ys
    have high := dorm.1
    rcases ys with rfl|rfl|rfl|rfl|rfl <;> omega
  rintro ⟨s,sp,x,mx,dorm,lt⟩
  obtain ⟨j,hj,eq,lower,upper⟩ := (span_member_iff_index pos).mp sp
  obtain ⟨bound,same⟩ := sh.atRow j hj
  have gOwner : 0 < g (j+1) := by
    have h := sh.mono (show 0 < j+1 by omega)
    rw [sh.fix _ (by decide : (0:ℕ)≤2)] at h
    exact h
  have idx : g (j+1)-1 < Q.length := by omega
  have tagS : RowAt (j+1) s := eq ▸ vp.rows j hj
  have below : x < j+1 := lt.trans_le (headCut.trans lower)
  have core : x∈s.1.dropLast := by
    have e := row_split_last tagS
    have split : x∈s.1.dropLast++[j+1+1] := by
      have e' : s.1=(s.1.take (s.1.length-2)++[j+1])++[j+1+1] :=
        e.trans (List.append_assoc _ [j+1] [j+1+1]).symm
      have d := congrArg List.dropLast e'
      rw [List.dropLast_concat] at d
      exact (show s.1=s.1.dropLast++[j+1+1] by rw [d]; exact e') ▸ mx
    exact (List.mem_append.mp split).resolve_right (fun h=>by have ex := List.mem_singleton.mp h; omega)
  have mapped : g x∈(roleRow g s).1 := List.mem_append_left _ (List.mem_map_of_mem core)
  have eQ : Q[g (j+1)-1]=roleRow g s := by rwa [List.getD_eq_getElem _ _ idx,eq] at same
  refine ⟨_,(span_member_iff_index posQ).mpr ⟨_,idx,rfl,?_,?_⟩,g x,eQ.symm ▸ mapped,
    (dormantBelow_rename sh.mono sh.fix).mpr dorm,(sh.mono lt).trans_eq headEq.symm⟩
  · rw [cutL,Nat.sub_add_cancel (by omega)]
    exact sh.mono.monotone lower
  rw [cutH,Nat.sub_add_cancel (by omega)]
  exact sh.mono upper

#print axioms dormantBelow_rename
#print axioms root_padding_preserves_dormant_archive_guard
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

import LogicUnity.Lanes.AstraA8.HistoryReflectPaddedWorlds

/-! Erase an unsaved canonical root that is absent from
every genuine old reference. A preceding row's literal
successor marker is deliberately not a reference. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Q : Pat} {y : ℕ}

def gapInsert (y i : ℕ) : ℕ := if i < y then i else i+1
def gapErase (y x : ℕ) : ℕ := if x < y then x else x-1

theorem gapInsert_strict (y : ℕ) : StrictMono (gapInsert y) := by
  intro a b lt
  unfold gapInsert
  split_ifs <;> omega

theorem gapInsert_fixed (lo : 3≤y) {a : ℕ} (small : a≤2) : gapInsert y a=a :=
  if_pos (by omega)

theorem gapInsert_misses (i : ℕ) : gapInsert y i≠y := by unfold gapInsert;split_ifs <;> omega

theorem gap_roundtrip {x : ℕ} (no : x≠y) : gapInsert y (gapErase y x)=x := by
  unfold gapInsert gapErase
  by_cases low : x < y
  · rw [if_pos low,if_pos low]
  rw [if_neg low,if_neg (by omega)]
  omega

theorem older_ref_lt {i : ℕ} {r : R} (row : RowAt i r) {x : ℕ} (m : x∈olderRefs r) : x < i := by
  have inc : List.Pairwise (·<·) r.1 := row.increasing
  rw [row_split_last row] at inc
  exact (List.pairwise_append.mp inc).2.2 _ m _ (by simp)

theorem gap_covers_caller {r : R} {i : ℕ} (row : RowAt (gapInsert y (i+1)) r)
    (avoid : y∉olderRefs r) : NativeRefs (gapInsert y) i r := by
  intro x mx
  have lt := older_ref_lt row mx
  have e : gapInsert y (gapErase y x)=x := gap_roundtrip (fun e=>avoid (e ▸ mx))
  have old := (gapInsert_strict y).lt_iff_lt.mp (show gapInsert y (gapErase y x)<gapInsert y (i+1) by rwa [e])
  exact ⟨_,by omega,e⟩

def erasedRow (Q : Pat) (y j : ℕ) : R :=
  projectedCaller (gapInsert y) j (Q.getD (gapInsert y (j+1)-1) ([],0))

def eraseRoot (Q : Pat) (y : ℕ) : Pat :=
  List.ofFn (fun j : Fin (Q.length-1)=>erasedRow Q y j)

@[simp] theorem erase_length : (eraseRoot Q y).length=Q.length-1 := List.length_ofFn

private theorem erase_row_geometry
    (v : Valid Q) (_lo : 3≤y) (inQ : y≤Q.length)
    (avoid : ∀ t∈Q,y∉olderRefs t) {j : ℕ} (hj : j<(eraseRoot Q y).length) :
    RowAt (j+1) (eraseRoot Q y)[j] ∧
      Q.getD (gapInsert y (j+1)-1) ([],0)=roleRow (gapInsert y) (eraseRoot Q y)[j] := by
  rw [erase_length] at hj
  have actualPos : 0<gapInsert y (j+1) := (by omega : 0<j+1).trans_le ((gapInsert_strict y).id_le _)
  have actual : gapInsert y (j+1)-1<Q.length := by
    unfold gapInsert
    split_ifs <;> omega
  let t := Q[gapInsert y (j+1)-1]
  have row := v.rows _ actual
  rw [Nat.sub_add_cancel (by omega)] at row
  have cover := gap_covers_caller (y:=y) row (avoid _ (List.getElem_mem actual))
  have r := projected_caller_row (gapInsert_strict y) row cover
  have before := gapInsert_strict y (show j < j+1 by omega)
  have eq := projected_caller_exact (gapInsert_strict y) row before cover
  have rt : retargetOwner (gapInsert y) j (gapInsert y (j+1)) (j+1)=gapInsert y (j+1) :=
    retarget_next ..
  have identical : ∀ x≤j+1,retargetOwner (gapInsert y) j (gapInsert y (j+1)) x=gapInsert y x := by
    intro x le
    rcases le.eq_or_lt with e|l
    · rwa [e]
    exact retarget_old (by omega)
  have fixed := role_eq_of_core r identical
  rw [fixed] at eq
  simp only [eraseRoot,List.getElem_ofFn,erasedRow,List.getD_eq_getElem _ _ actual]
  exact ⟨r,eq.symm⟩

theorem erase_root_shadow
    (v : Valid Q) (lo : 3≤y) (inQ : y≤Q.length)
    (avoid : ∀ t∈Q,y∉olderRefs t) :
    RoleShadow (gapInsert y) (eraseRoot Q y) Q := by
  refine ⟨gapInsert_strict y,fun _ a=>gapInsert_fixed lo a,?_⟩
  intro j hj
  have lt := hj
  rw [erase_length] at lt
  refine ⟨?_,(erase_row_geometry v lo inQ avoid hj).2⟩
  unfold gapInsert
  split_ifs <;> omega

theorem erase_root_padding
    (lo : 3≤y) {z : ℕ} (inQ : z<Q.length) (pos : z+1=y)
    (root : ∃ a b,Q[z]=([0,1,2,a,b],2)) :
    RootPadding (gapInsert y) (eraseRoot Q y) Q := by
  intro j hj no
  have eq : j+1=y := by
    by_contra other
    have e := gap_roundtrip other
    have nz : 0<gapErase y (j+1) := by
      unfold gapErase
      split_ifs <;> omega
    have bound : gapErase y (j+1)≤(eraseRoot Q y).length := by
      rw [erase_length]
      unfold gapErase
      split_ifs <;> omega
    exact no _ nz bound e
  have e : j=z := by omega
  subst j
  exact root

private theorem erase_nice {t : R} {j : ℕ} (lo : 3≤y) (low : 2≤j)
    (row : RowAt (gapInsert y (j+1)) t) (nice : Nice t) (avoid : y∉olderRefs t) :
    Nice (projectedCaller (gapInsert y) j t) := by
  have c := gap_covers_caller row avoid
  have m := gapInsert_strict y
  have r := projected_caller_row m row c
  have width := caller_width_exact m row c
  have gap := m (show j < j+1 by omega)
  have eq := projected_caller_exact m row gap c
  have id0 : retractOwner (gapInsert y) j 0=0 :=
    retract_exact m (by omega) (gapInsert_fixed lo (by decide))
  have id1 : retractOwner (gapInsert y) j 1=1 :=
    retract_exact m (by omega) (gapInsert_fixed lo (by decide))
  have id2 : retractOwner (gapInsert y) j 2=2 :=
    retract_exact m low (gapInsert_fixed lo (by decide))
  rcases nice with ⟨a,b,rfl⟩|⟨p,a,b,big,rfl⟩|⟨big,simple⟩
  · exact .inl ⟨j+1,j+1+1,by simp [projectedCaller,olderRefs,id0,id1,id2]⟩
  · have range : ∃ q≤j,gapInsert y q=p := c p (by simp [olderRefs])
    obtain ⟨q,qj,gq⟩ := range
    have qb : 3≤q := by
      by_contra! small
      rw [gapInsert_fixed lo (by omega)] at gq
      omega
    exact .inr (.inl ⟨q,j+1,j+1+1,qb,
      by simp [projectedCaller,olderRefs,id0,id1,id2,retract_exact m qj gq]⟩)
  · have head : 3≤hd (projectedCaller (gapInsert y) j t) := by
      by_contra! small
      rw [←eq,role_head r,retarget_old (by omega),gapInsert_fixed lo (by omega)] at big
      omega
    exact .inr (.inr ⟨head,by simpa only [suitable,width] using simple⟩)

theorem erase_root_tape
    (v : Unbounded.Tape Q) (lo : 3≤y) (inQ : y≤Q.length)
    (avoid : ∀ t∈Q,y∉olderRefs t) :
    Unbounded.Tape (eraseRoot Q y) := by
  have len : 2≤(eraseRoot Q y).length := by rw [erase_length];omega
  have valid : Valid (eraseRoot Q y) := by
    refine ⟨List.prefix_iff_getElem.mpr ⟨len,?_⟩,
      fun _ a=>(erase_row_geometry v.1 lo inQ avoid a).1⟩
    intro j j0
    have small : j<2 := j0
    have old : j<Q.length := by omega
    have p := v.1.starts.getElem j0
    have pos : gapInsert y (j+1)=j+1 := gapInsert_fixed lo (by omega)
    simp only [eraseRoot,List.getElem_ofFn,erasedRow]
    rw [pos,Nat.add_sub_cancel,List.getD_eq_getElem _ _ old]
    refine Eq.trans ?_ (congrArg (projectedCaller (gapInsert y) j) p)
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · have q : retractOwner (gapInsert y) 0 0=0 :=
        retract_exact (gapInsert_strict y) (by decide) (gapInsert_fixed lo (by decide))
      change base[0]=projectedCaller (gapInsert y) 0 ([0,1,2],1)
      simp only [projectedCaller,olderRefs]
      change ([0,1,2],1)=([retractOwner (gapInsert y) 0 0,1,2],1)
      rw [q]
    · have e0 : retractOwner (gapInsert y) 1 0=0 :=
        retract_exact (gapInsert_strict y) (by decide) (gapInsert_fixed lo (by decide))
      have e1 : retractOwner (gapInsert y) 1 1=1 :=
        retract_exact (gapInsert_strict y) (by decide) (gapInsert_fixed lo (by decide))
      change ([0,1,2,3],1)=([retractOwner (gapInsert y) 1 0,retractOwner (gapInsert y) 1 1,2,3],1)
      rw [e0,e1]
  refine ⟨valid,?_⟩
  intro r m ge
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  have own := (valid.rows j hj).own
  rw [own] at ge
  have hi : 2≤j := by omega
  have old := hj
  rw [erase_length] at old
  have ig : 0<gapInsert y (j+1) := (by omega : 0<j+1).trans_le ((gapInsert_strict y).id_le _)
  have atQ : gapInsert y (j+1)-1<Q.length := by unfold gapInsert;split_ifs <;> omega
  have ar := v.1.rows _ atQ
  rw [Nat.sub_add_cancel (by omega)] at ar
  have nice := v.2 _ (List.getElem_mem atQ) (ar.own.symm ▸ ge.trans ((gapInsert_strict y).id_le _))
  simpa only [eraseRoot,List.getElem_ofFn,erasedRow,List.getD_eq_getElem _ _ atQ] using
    erase_nice lo hi ar nice (avoid _ (List.getElem_mem atQ))

theorem erase_root_width
    (v : Valid Q) (width : Width Q) (lo : 3≤y) (inQ : y≤Q.length)
    (avoid : ∀ t∈Q,y∉olderRefs t) : Width (eraseRoot Q y) := by
  intro t m
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  have eq := (erase_root_shadow v lo inQ avoid).atRow j jl
  have p : 0<gapInsert y (j+1) := (by omega : 0<j+1).trans_le ((gapInsert_strict y).id_le _)
  have ok : gapInsert y (j+1)-1<Q.length := by have := eq.1;omega
  have same := eq.2
  rw [List.getD_eq_getElem _ _ ok] at same
  have limit := width _ (List.getElem_mem ok)
  rw [same,role_length (by
    have l := (erase_row_geometry v lo inQ avoid jl).1.nontrivial
    omega)] at limit
  exact limit

/-- Width-six Fresh is kept distinct from a failed
donor-placement test or a finite copy calculation. -/
structure CleanFreshFailure (Γ : List ℕ) (Q : Pat) (q : R) : Prop where
  world : Unbounded.Real Γ Q
  tape : Six (Q++[q])
  saved : Saved Γ q
  horizon : Horizon Γ q
  high : 3≤hd q
  width : q.1.length=6
  clause : Raw.case (Q++[q])=.M
  fresh : History.needsTarget Γ Q q
  failure : ¬ Ranked (Q++[q])

/-- Deleting an unreferenced unsaved root reduces the
physical archive length of any actual Clean width-six
Fresh failure, while keeping all of its exact tests.
This rules out such roots in a least-length failure;
it does not assume there is a failure. -/
theorem erase_root_fresh_failure {Γ : List ℕ} {q : R}
    (bad : CleanFreshFailure Γ Q q) (lo : 3≤y) (inQ : y≤Q.length)
    (root : ∃ a b,Q[y-1]'(by omega)=([0,1,2,a,b],2))
    (unsaved : y∉Γ) (avoid : ∀ t∈Q++[q],y∉olderRefs t) :
    ∃ Δ P r,CleanFreshFailure Δ P r ∧ P.length+1=Q.length := by
  let P := eraseRoot Q y
  let g := gapInsert y
  let Δ := Γ.map (gapErase y)
  have w : Unbounded.Tape (Q++[q]) := ⟨bad.tape.1,bad.tape.2.1⟩
  have prefixQ : base<+:Q := List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..)
    (by change 2≤Q.length;omega)
  have qv := Unbounded.closed.pre w (List.prefix_append ..) prefixQ
  have avoidQ : ∀ t∈Q,y∉olderRefs t := fun t m=>avoid t (List.mem_append_left _ m)
  have vv := erase_root_tape qv lo inQ avoidQ
  have sh := erase_root_shadow qv.1 lo inQ avoidQ
  have pads := erase_root_padding lo (by omega : y-1<Q.length) (by omega) root
  have pl : P.length+1=Q.length := by unfold P;rw [erase_length];omega
  have endAt : g (P.length+1)=Q.length+1 := by
    rw [pl];unfold g gapInsert;rw [if_neg (by omega)]
  have inv : Δ.map g=Γ := by
    unfold Δ g
    rw [List.map_map]
    conv_rhs => rw [←List.map_id Γ]
    exact List.map_congr_left (fun x mx=>gap_roundtrip (fun e=>unsaved (e ▸ mx)))
  have inside : ∀ x∈Δ,x≤P.length := by
    intro x mx
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mx
    have c := all_saved_bound bad.world i mi
    unfold P
    rw [erase_length]
    unfold gapErase
    split_ifs <;> omega
  have native : Unbounded.Real Δ P :=
    (root_padded_worlds_iff sh pads vv qv inside).mp (inv.symm ▸ bad.world)
  have qrow0 := rowAt_last w.1
  have qrow : RowAt (g (P.length+1)) q := endAt.symm ▸ qrow0
  have support := gap_covers_caller qrow (avoid _ (by simp))
  have qFit := History.copyFits bad.tape bad.high bad.clause
  obtain ⟨vp,high,fit,width,step,same⟩ := projected_high_caller sh vv w bad.high support qFit
  let r := projectedCaller g P.length q
  have rr := rowAt_last vp.1
  have agree : ∀ x≤P.length+1,retargetOwner g P.length (Q.length+1) x=g x := by
    intro x b
    rcases b.eq_or_lt with eq|ls
    · rw [eq,retarget_next,endAt]
    exact retarget_old (by omega)
  have actual : roleRow g r=q := (role_eq_of_core rr agree).symm.trans same
  have w' : Unbounded.Tape (Q++[roleRow g r]) := actual.symm ▸ w
  have saved' : Saved (Δ.map g) (roleRow g r) := by rw [inv,actual];exact bad.saved
  have horizon' : Horizon (Δ.map g) (roleRow g r) := by rw [inv,actual];exact bad.horizon
  have fresh' : History.needsTarget (Δ.map g) Q (roleRow g r) := by rw [inv,actual];exact bad.fresh
  have actualFit : Fits (roleRow g r) (spanRows Q (roleRow g r)) := by rw [actual];exact qFit
  have oldLt : ∀ a∈Δ,a<P.length+1 := fun a m=>Nat.lt_succ_of_le (inside a m)
  have frontier := padded_fresh_frontier (P:=P) (Γ:=Δ) sh endAt pads vp w' high
    oldLt actualFit saved' horizon' fresh'
  have wd : Width Q := fun t m=>bad.tape.2.2 _ (List.mem_append_left _ m)
  have pw : Width P := erase_root_width qv.1 wd lo inQ avoidQ
  have rWidth : r.1.length=6 := width.trans bad.width
  have pSix : Six (P++[r]) := by
    refine ⟨vp.1,vp.2,?_⟩
    intro t m
    rcases List.mem_append.mp m with p|p
    · exact pw _ p
    obtain rfl := List.mem_singleton.mp p
    omega
  refine ⟨Δ,P,r,⟨native,pSix,frontier.1,frontier.2.1,high,rWidth,
    frontier.2.2.1,frontier.2.2.2.1,?_⟩,pl⟩
  intro rank
  exact bad.failure (actual ▸ frontier.2.2.2.2 rank)

theorem shortest_fresh_failure_no_removable_root
    {Γ : List ℕ} {q : R} (bad : CleanFreshFailure Γ Q q)
    (least : ∀ Δ P r, CleanFreshFailure Δ P r → Q.length≤P.length)
    (lo : 3≤y) (inQ : y≤Q.length)
    (root : ∃ a b,Q[y-1]'(by omega)=([0,1,2,a,b],2)) :
    y∈Γ ∨ ∃ t∈Q++[q],y∈olderRefs t := by
  classical
  by_contra! none
  obtain ⟨Δ,P,r,z,e⟩ := erase_root_fresh_failure bad lo inQ root none.1 none.2
  have b := least Δ P r z
  omega

def NoRemovableRoots (Γ : List ℕ) (Q : Pat) (q : R) : Prop :=
  ∀ y (lo : 3≤y) (inQ : y≤Q.length),
    (∃ a b,Q[y-1]'(by omega)=([0,1,2,a,b],2)) →
    y∈Γ ∨ ∃ t∈Q++[q],y∈olderRefs t

/-- The reduction can be used as an exact proof
obligation: it is enough to rule out Clean width-six
Fresh failures whose root rows are all genuinely live. -/
theorem fresh_failures_iff_root_pruned :
    (∃ Γ Q q, CleanFreshFailure Γ Q q) ↔
      ∃ Γ Q q, CleanFreshFailure Γ Q q ∧ NoRemovableRoots Γ Q q := by
  classical
  constructor
  · rintro ⟨Γ,Q,q,bad⟩
    let Has := fun n=>∃ Δ P r, P.length=n ∧ CleanFreshFailure Δ P r
    have witness : ∃ n,Has n := ⟨Q.length,Γ,Q,q,rfl,bad⟩
    obtain ⟨Δ,P,r,len,small⟩ := Nat.find_spec witness
    have least : ∀ Λ R s, CleanFreshFailure Λ R s → P.length≤R.length := by
      intro Λ R s z
      rw [len]
      exact Nat.find_min' witness (show Has R.length from ⟨Λ,R,s,rfl,z⟩)
    exact ⟨Δ,P,r,small,fun _ lo hi z=>shortest_fresh_failure_no_removable_root small least lo hi z⟩
  rintro ⟨Γ,Q,q,z,_⟩
  exact ⟨Γ,Q,q,z⟩

#print axioms erase_root_shadow
#print axioms erase_root_fresh_failure
#print axioms shortest_fresh_failure_no_removable_root
#print axioms fresh_failures_iff_root_pruned
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

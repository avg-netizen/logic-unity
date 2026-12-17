import LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection
import LogicUnity.CrossRepo.Wilken2021W52TrackingChain

namespace LogicUnity.CrossRepo.Wilken2021W94FirstBandGridTermination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture (D_inside)
open LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand (D_eq_phi20 D_epsilon_fixed)
open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand
open LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent
open LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection
noncomputable section

private theorem Fi : F < infOp 1 := by change veblen 2 0 < infOp 1; rw [← D_eq_phi20]; exact D_inside
private theorem Fix : ε_ F=F := by change ε_ (veblen 2 0)=veblen 2 0; rw [← D_eq_phi20]; exact D_epsilon_fixed
private theorem eps_index {z : O} (E : IsEps z) (zF : z < F) : ∃ i : O, i < F ∧ ε_ i=z := by
  have h : z∈range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro j hj
    rw [Order.lt_one_iff.mp hj,veblen_zero_apply]
    exact E
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(veblen_right_strictMono 1).lt_iff_lt.1 (zF.trans_eq Fix.symm),rfl⟩

private theorem bounded_eps_mu {z : O} (e : IsEps z) (cap : z < F) : segmentMu z=ω := by
  obtain ⟨i,hi,rfl⟩ := eps_index e cap
  exact (segmentMu_one_of (one_lt_of_eps e) (cap.trans Fi)).trans (mu_full_band hi)

def RowMatch (r : List O) : Tail → Prop
  | .head z _ _ => ∃ u, r=[u] ∧ tEnd u=z
  | .pair i _ w => ∃ u v, r=[u,v] ∧ tEnd u=ε_ i ∧ tEnd v=(if w then ω else 1)

def Projects (g : Grid) (s : BandState) : Prop :=
  ∃ before r, g=before++[r] ∧ s.earlier=history before ∧
    (∀ row∈before, row.length ≤ 2) ∧ firstVal g < infOp 1 ∧ RowMatch r s.tail

private theorem last_row (g : Grid) (r : List O) :
    rowAt (g++[r]) (g.length+1)=r := by
  unfold rowAt
  rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem at_end_head (g : Grid) (u v : O) :
    endpoint (g++[[u,v]]) (g.length+1) 1=tEnd u := by
  unfold endpoint nth entryAt
  rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem projected_choice {g : Grid} {s : BandState} (H : Projects g s) :
    nextRows g=(literalChoice s).map (append g) := by
  obtain ⟨p,r,rfl,earlier,narrow,core,M⟩ := H
  have L : (initialSegment (p++[r])).1=0 := by
    change (upsilonSeg (firstVal (p++[r]))).1=0
    rw [upsilonSeg_eq_zero_iff.2 (core.trans_eq upsilon_one.symm)]
  have E : (p++[r]).length=p.length+1 := by simp
  unfold nextRows
  dsimp only
  rw [E,last_row]
  rcases s with ⟨prev,h,t⟩
  cases t with
  | head z zp small =>
    obtain ⟨u,rfl,eq⟩ := M
    have B : (maxBase (p++[[u]]) (p.length+1)).value=(unit (p++[[u]]) (p.length+1)).value := by
      unfold maxBase
      change (baseAt _ _ (rowAt (p++[[u]]) (p.length+1)).length).value=_
      rw [last_row]
      rfl
    have T : lastEnd (p++[[u]]) (p.length+1)=z := by rw [lastEnd,last_row]; exact eq
    rw [B,unit_projection p [u] L narrow,T]
    change (choose 1 (latestUnit (tEnd u) (history p)) z).map _ = _
    rw [eq,← earlier]
    rfl
  | pair i small w =>
    obtain ⟨u,v,rfl,eq,V⟩ := M
    have B : (maxBase (p++[[u,v]]) (p.length+1)).value=tEnd u := by
      unfold maxBase
      change (baseAt _ _ (rowAt (p++[[u,v]]) (p.length+1)).length).value=_
      rw [last_row]
      change endpoint _ _ 1=_
      exact at_end_head p u v
    have T : lastEnd (p++[[u,v]]) (p.length+1)=(if w then ω else 1) := by rw [lastEnd,last_row]; exact V
    rw [B,eq,T]
    rfl

private theorem core_append {g : Grid} (g0 : g≠[]) (x : O) :
    firstVal (g++[[x]])=firstVal g := by
  cases g with
  | nil => contradiction
  | cons r rs => rfl

private theorem core_nu (p : Grid) (u x : O) :
    firstVal (p++[[u,x]])=firstVal (p++[[u]]) := by cases p <;> rfl

theorem project_append {g : Grid} {s t : BandState} {a : Next}
    (P : Projects g s) (M : Moves s a t) : Projects (append g a) t := by
  obtain ⟨p,row,rfl,H,w,core,RM⟩ := P
  cases M with
  | logarithm r rp z zp small lt no =>
    obtain ⟨u,rfl,eq⟩ := RM
    let v := log ω (z/latestUnit z r)
    refine ⟨p++[[u]],[v],rfl,?_,?_,?_,?_⟩
    · rw [history_append]
      simpa [afterLog] using H
    · intro a ha
      rcases List.mem_append.1 ha with q|q
      · exact w a q
      · simp at q; simp [q]
    · change firstVal ((p++[[u]])++[[v]]) < infOp 1
      rwa [core_append (by simp)]
    · exact ⟨v,rfl,rfl⟩
  | epsilon r rp i small lt =>
    obtain ⟨u,rfl,eq⟩ := RM
    have A : append (p++[[u]]) (.nu ω)=p++[[u,ω]] := by
      simp [append]
    rw [A]
    refine ⟨p,[u,ω],rfl,H,w,?_,⟨u,ω,rfl,eq,?_⟩⟩
    · rwa [core_nu]
    · exact tEnd_of_principal isPrincipal_add_omega0 omega0_ne_zero
  | lambda r rp i small =>
    obtain ⟨u,v,rfl,eq,V⟩ := RM
    let x := ε_ i+logend i
    refine ⟨p++[[u,v]],[x],rfl,?_,?_,?_,?_⟩
    · rw [history_append]
      have Eq : tEnd u=ε_ i := eq
      simpa [afterLambda,headVal,Eq] using congrArg (List.cons (ε_ i)) H
    · intro a ha
      rcases List.mem_append.1 ha with q|q
      · exact w a q
      · simp at q; simp [q]
    · change firstVal ((p++[[u,v]])++[[x]]) < infOp 1
      rwa [core_append (by simp)]
    · exact ⟨x,rfl,rfl⟩

theorem terminate_projected {s : BandState} {g : Grid} (P : Projects g s) :
    ∃ n t, run n g=some t ∧ nextRows t=none := by
  induction s using wf_maximal.induction generalizing g with
  | _ s ih =>
    have Q := projected_choice P
    cases h : literalChoice s with
    | none => exact ⟨0,g,rfl,by simpa [h] using Q⟩
    | some a =>
      obtain ⟨s',step⟩ := moves_complete h
      obtain ⟨n,t,R,T⟩ := ih s' ⟨a,step⟩ (project_append P step)
      refine ⟨n+1,t,?_,T⟩
      rw [run,Q,h,Option.map_some,Option.bind_some]
      exact R

private theorem narrow_row {r : List O} (nu : r.IsChain NuEdge)
    (sm : ∀ a∈r, 0 < a ∧ a < F) : r.length ≤ 2 := by
  cases r with
  | nil => simp
  | cons u s =>
    cases s with
    | nil => simp
    | cons v s =>
      cases s with
      | nil => simp
      | cons w s =>
        obtain ⟨⟨U,B⟩,⟨V,_⟩,_⟩ := List.isChain_cons_cons.1 nu
          |>.imp_right List.isChain_cons_cons.1
        have uF := (tEnd_le (sm u (by simp)).1.ne').trans_lt (sm u (by simp)).2
        rw [bounded_eps_mu U uF] at B
        have vB : tEnd v ≤ ω := (tEnd_le (sm v (by simp)).1.ne').trans B
        have vF := (tEnd_le (sm v (by simp)).1.ne').trans_lt (sm v (by simp)).2
        obtain ⟨i,hi,eq⟩ := eps_index V vF
        exact ((omega0_lt_epsilon i).not_ge (eq.symm ▸ vB)).elim

private theorem principal_one_or_omega {a : O} (p : IsAddPrincipal a) (h : a ≤ ω) :
    a=1 ∨ a=ω := by
  obtain ⟨e,rfl⟩ := principal_eq_opow p.1 p.2
  have eq : (ω:O)^(1:O)=ω := opow_one _
  have B := (opow_le_opow_iff_right one_lt_omega0).1 (h.trans_eq eq.symm)
  rcases B.eq_or_lt with he | hl
  · right; rw [he,opow_one]
  · left; rw [Order.lt_one_iff.mp hl,opow_zero]

theorem project_initial (c : IndexChain) (nu : NuRegularRows c.rows)
    (sm : ∀ r∈c.rows, ∀ a∈r, 0 < a ∧ a < F) : ∃ s, Projects c.rows s := by
  have N : ∀ r∈c.rows, r.length ≤ 2 := fun r rm => narrow_row (nu r rm).2 (sm r rm)
  have core : firstVal c.rows < infOp 1 := by
    rcases c with ⟨g,gne,rne⟩
    cases g with
    | nil => contradiction
    | cons r g =>
      cases r with
      | nil => exact (rne [] (by simp) rfl).elim
      | cons a s => exact (sm (a::s) (by simp) a (by simp)).2.trans Fi
  rcases List.eq_nil_or_concat c.rows with e|⟨p,r,e⟩
  · exact (c.nonempty e).elim
  rw [List.concat_eq_append] at e
  have mr : r∈c.rows := by rw [e]; simp
  have pN : ∀ row∈p, row.length ≤ 2 := by intro row rm; apply N row; rw [e]; exact List.mem_append.2 (.inl rm)
  have H : ∀ a∈history p, IsAddPrincipal a := by
    intro a ha
    obtain ⟨⟨i,y⟩,m,rfl⟩ := List.mem_map.1 ha
    obtain ⟨_,w,eq,width,ew⟩ := history_lookup.1 m
    have wp := List.mem_of_getElem? eq
    have wc : w∈c.rows := by rw [e]; exact List.mem_append.2 (.inl wp)
    rw [ew]
    cases w with
    | nil => simp at width
    | cons u w => exact tEnd_spec ((sm _ wc u (by simp)).1.ne')
  have rn := c.nonemptyRow r mr
  have S := sm r mr
  cases r with
  | nil => contradiction
  | cons u r =>
    have U := S u (by simp)
    cases r with
    | nil =>
      let s : BandState := ⟨history p,H,.head (tEnd u) (tEnd_spec U.1.ne') ((tEnd_le U.1.ne').trans_lt U.2)⟩
      exact ⟨s,p,[u],e,rfl,pN,core,⟨u,rfl,rfl⟩⟩
    | cons v r =>
      have V := S v (by simp)
      have length := N (u::v::r) mr
      have emp : r=[] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at length; omega)
      subst r
      have edge := (List.isChain_cons_cons.1 (nu _ mr).2).1
      obtain ⟨i,hi,eq⟩ := eps_index edge.1 ((tEnd_le U.1.ne').trans_lt U.2)
      have pV : tEnd v ≤ ω :=
        (tEnd_le V.1.ne').trans (edge.2.trans_eq (bounded_eps_mu edge.1 ((tEnd_le U.1.ne').trans_lt U.2)))
      rcases principal_one_or_omega (tEnd_spec V.1.ne') pV with W|W
      · exact ⟨⟨history p,H,.pair i hi false⟩,p,[u,v],e,rfl,pN,core,⟨u,v,rfl,eq.symm,W⟩⟩
      · exact ⟨⟨history p,H,.pair i hi true⟩,p,[u,v],e,rfl,pN,core,⟨u,v,rfl,eq.symm,W⟩⟩

theorem first_band_grid_termination (c : IndexChain) (nu : NuRegularRows c.rows)
    (sm : ∀ r∈c.rows, ∀ a∈r, 0 < a ∧ a < F) : ∃ n t, run n c.rows=some t ∧ nextRows t=none := by
  obtain ⟨_,P⟩ := project_initial c nu sm
  exact terminate_projected P

end
end LogicUnity.CrossRepo.Wilken2021W94FirstBandGridTermination
open LogicUnity.CrossRepo.Wilken2021W94FirstBandGridTermination
#print axioms projected_choice
#print axioms project_append
#print axioms terminate_projected
#print axioms project_initial
#print axioms first_band_grid_termination

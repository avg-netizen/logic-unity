import LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
import LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary

namespace LogicUnity.CrossRepo.Wilken2021W113FirstCoreStartState
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
noncomputable section

theorem first_floor {C : Block} {r : Stack C} (L : r.Legal) (hi : r.base < infOp 1) :
    C.floor=1 ∧ C.limit=0 ∧ C.width=0 := by
  have f := (r.floor_le L).trans_lt hi
  have u : upsilon (C.limit+(C.width:O)) < upsilon 1 := by
    rw [upsilon_one]
    exact (le_max_left _ _).trans_lt f
  have z : C.limit+(C.width:O)=0 :=
    Order.lt_one_iff.1 (upsilon_strictMono.lt_iff_lt.1 u)
  have a : C.limit=0 := le_antisymm ((le_self_add : C.limit ≤ C.limit+(C.width:O)).trans_eq z) zero_le
  have b : C.width=0 := by simpa [a] using z
  exact ⟨by simp [Block.floor,a,b,upsilon_zero],a,b⟩

theorem first_anchor {r : List O} {a : O} (A : LegalAnchor r a) (hi : a < infOp 1) :
    ∃ C : Block, C.floor=1 ∧ ∃ s : Stack C,
      s.Legal ∧ s.refs=r ∧ s.base=a ∧ s.cap=ceiling a := by
  obtain ⟨l,L,U⟩ := A
  obtain ⟨C,s,S,R,B,K⟩ := realize_anchor L U (hi.trans (infOp_lt_omega1 (.inl rfl) (one_lt_omega0.trans omega0_lt_omega_one)))
  obtain ⟨f,h,w⟩ := first_floor S (B.symm ▸ hi)
  exact ⟨C,f,s,S,by simpa [Stack.fullRefs,h,w,segPrefix] using R,B,K⟩

theorem singleton_start (c : IndexChain) (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (p : Grid) (u : O) (shape : c.rows=p++[[u]])
    (core : (initialSegment c.rows).1=0)
    (nz : u≠0) (inside : tEnd u < infOp 1) :
    ∃ C : Block, C.floor=1 ∧ ∃ f : Frame C, f.grid=c.rows := by
  let i := p.length+1
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by simp [shape,i]
  have E : endpoint c.rows i 1=tEnd u := by simp [shape,i,endpoint,nth,entryAt]
  have le : (unit c.rows i).value ≤ tEnd u := by
    rw [← E]
    exact core_unit_le_endpoint core i (by rw [E]; exact (tEnd_spec nz).2.bot_lt)
  obtain ⟨A,cap⟩ := (refs_admissibility c κ md i il ih).1
  obtain ⟨C,f,s,L,R,B,S⟩ := first_anchor A (le.trans_lt inside)
  let t : State C := ⟨s,tEnd u,L,by simpa [E,S] using cap,
    by simpa [s.shared_inf L,f] using inside⟩
  refine ⟨C,f,.singleton p u t rfl nz (shape ▸ κ.1) (shape ▸ core) ?_,shape.symm⟩
  exact shape ▸ R

theorem singleton_boundary (p : Grid) (u : O) (core : (initialSegment (p++[[u]])).1=0)
    (E : tEnd u=infOp 1) :
    nextRows (p++[[u]])=none := by
  have end1 : endpoint (p++[[u]]) (p.length+1) 1=tEnd u := by simp [endpoint,nth,entryAt]
  have le : (unit (p++[[u]]) (p.length+1)).value ≤ tEnd u := by
    rw [←end1]
    exact core_unit_le_endpoint core _ (by rw [end1,E]; exact zero_lt_one.trans (lt_infOp (.inl rfl)))
  rw [choose_singleton]
  change _ = (none : Option Next).map (append (p++[[u]]))
  apply congrArg (Option.map (append (p++[[u]])))
  apply (choose_none_iff _ _ _).2
  rcases le.eq_or_lt with h | h
  · exact .inr (.inl ⟨rfl,h⟩)
  · exact .inl ⟨h,⟨1,upsilon_one.trans E.symm⟩⟩

theorem first_singleton_termination (c : IndexChain) (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (p : Grid) (u : O) (shape : c.rows=p++[[u]]) (core : (initialSegment c.rows).1=0)
    (nz : u≠0) (inside : tEnd u ≤ infOp 1) : Terminates c.rows := by
  rcases inside.lt_or_eq with h | h
  · obtain ⟨C,f,t,T⟩ := singleton_start c κ md p u shape core nz h
    rw [← T]
    exact frame_termination f t
  · exact ⟨0,c.rows,rfl,shape.symm ▸ singleton_boundary p u (shape ▸ core) h⟩

end
end LogicUnity.CrossRepo.Wilken2021W113FirstCoreStartState
open LogicUnity.CrossRepo.Wilken2021W113FirstCoreStartState
#print axioms first_anchor
#print axioms singleton_start
#print axioms singleton_boundary
#print axioms first_singleton_termination

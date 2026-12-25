import LogicUnity.CrossRepo.DotIClosurePositiveRepairRoofSplice

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {p q r a b x y z d c:Ω}
variable {l n:ℕ} {W:List Ω} {F G:Finset Ω} {f:Ω→Ω}

include reg in
/-- Refined failure alternatives: an old-core splice loss needs a
SINGLE genuinely wide pivot. The terminal-gain alternative needs
an actual proper row crossing of the original relative root by an
old core of unbounded finite width (possibly varying pivots).
This is stronger than a merely global unbounded-width dichotomy. -/
theorem first_positive_failure_wide_loss_or_unbounded_crossing
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    (∃ p y,a<p∧p<b∧PosCoreI p∧Wide reg p y) ∨
    (∃ r p V m z,RelativeRoot r∧a<p∧p<b∧p<r∧PosCoreI p∧
      V.head?=some p∧Fact V m∧m+2≤V.length∧z∈V.dropLast∧r<z∧
      ∀ n,∃ y,Width reg (n+1) p y) := by
  classical
  obtain ⟨G,subFG,guard⟩:=roof_splice_hull reg (b:=b) (F:=F)
  obtain ⟨Dnc,root,U,c,W,l,p,q,v,bc,cD,notG,gap,split,hd,pc,Dq,T,loss,alt⟩:=
    actual_cap_residual_avoiding reg small N A ab C Bad subFG
  rcases alt with ⟨P,ap,pb,nsp,_⟩|⟨Np,bB,BD,lo,gain⟩
  · left
    have len:l+1≤W.length:=by have :=split.len;simp at this;omega
    let y:=W[l]'(by omega)
    refine ⟨p,y,ap,pb,P,?_⟩
    have tr:Fact [p,y,q] 1:=by
      have K:=pivot_triple (c:=q) T split.len (by simp)
      have hf:(W++[q]).head?=some p:=by
        obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
        rw [e];simp
      have hp:(W++[q])[0]'(by simp <;> omega)=p:=by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at hf
        exact hf
      have hy:(W++[q])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
      rwa [hp,hy] at K
    intro n
    refine ⟨q,lt_of_not_ge (fun le=>?_ ),tr⟩
    obtain ⟨k,kn,E⟩:=run_index (triple_shape tr).2 le
    have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
      refine (eventually_all_finset F).mpr fun z hz=>?_
      by_cases H:c≤z
      · have Dz:posNext b≤z:=le_of_not_gt (fun L=>(gap z (subFG hz) L).not_ge H)
        exact (v.external_at_posNext reg small cD Dz).mono fun _ J _=>J.le
      exact Eventually.of_forall (fun _ J=>(H J).elim)
    obtain ⟨f,⟨K,_⟩,H,L⟩:=((v G).and (FH.and loss)).exists
    exact finite_roof_loss_impossible reg K subFG H guard split hd pb (cD.le.trans Dq) notG L ⟨k,E.symm⟩
  obtain ⟨r,R,rp,pB,rD,p',V,m,z,pr,pb,P,nsp,hd',TV,len,zm,rz,wide⟩:=
    actual_cap_gain_requires_unbounded_crossing reg small Dnc Np bB (pc.trans cD)
      hd lo split.len Dq T gain
  have ap:a<p:=by
    by_contra! H
    rcases H.eq_or_lt with e|e
    · exact Np (e.symm ▸ Ac)
    exact (bound_strictly_before_core reg Np e Ac).not_ge (ab.trans bB.le)
  have ar:a<r:=lt_of_not_ge fun H=>by
    have J:Reach r p:=(global_reach_iff reg R.1).mpr ⟨rp.le,pB⟩
    exact R.1 (core_of_reach_core (J.trim H ap.le) Ac)
  have ap':a<p':=lt_of_not_ge fun H=>by
    rcases H.eq_or_lt with e|e
    · exact nsp (e.symm ▸ A.sparse)
    exact (A TV len ⟨p',List.mem_of_head? hd',e⟩ z zm).not_ge (ar.trans rz).le
  exact .inr ⟨r,p',V,m,z,R,ap',pb,pr,P,hd',TV,len,zm,rz,wide⟩

#print axioms first_positive_failure_wide_loss_or_unbounded_crossing
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

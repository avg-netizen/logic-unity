
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeNonlink

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a d r B : Ω}

/-- Directed closure of actual reach in the reached coordinate. -/
theorem reach_cofinal_right (rd : r≤d)
    (H : ∀ t<d,∃ b,t<b ∧ Reach r b) : Reach r d := by
  classical
  refine ⟨rd,?_⟩
  intro F low
  rcases F.eq_empty_or_nonempty with e|ne
  · subst F
    exact ⟨id,posCopy_id _ _,by simp⟩
  obtain ⟨b,mb,R⟩:=H _ (low _ (F.max'_mem ne))
  exact R.2 F (fun z hz=>(F.le_max' _ hz).trans_lt mb)

/-- All far-reaching witnesses can have their first heads bounded
by B; the reached coordinate is not required to remain bounded. -/
def HeadBound (a d B : Ω) : Prop :=
  ∀ t<d,∃ r b,a<r ∧ First r ∧ r≤B ∧ b<d ∧ t<b ∧ Reach r b

/-- If arbitrarily late reached points all admit first heads strictly
above a, then either first heads themselves are cofinal or a single
new first head reaches the entire limit. This uses a genuine minimal
bound and cofinal closure, not arbitrarily long finite arrays. -/
theorem first_head_dichotomy (ad : a<d)
    (H : ∀ t<d,∃ r b,a<r ∧ First r ∧ b<d ∧ t<b ∧ Reach r b) :
    (∀ t<d,∃ r,t<r ∧ r<d ∧ First r) ∨
      (∃ r,a<r ∧ r<d ∧ First r ∧ Reach r d) := by
  classical
  by_cases co : ∀ t<d,∃ r,t<r ∧ r<d ∧ First r
  · exact .inl co
  right
  push Not at co
  obtain ⟨s,sd,cap⟩:=co
  have HB : HeadBound a d s := by
    intro t td
    obtain ⟨r,b,ar,F,bd,tb,R⟩:=H t td
    have rd := R.1.trans_lt bd
    have rs : r≤s := le_of_not_gt fun sr=>cap r sr rd F
    exact ⟨r,b,ar,F,rs,bd,tb,R⟩
  let X : Set Ω := {B|HeadBound a d B}
  let B := wellFounded_lt.min X ⟨s,HB⟩
  have Q : HeadBound a d B := wellFounded_lt.min_mem X ⟨s,HB⟩
  have Bd : B<d := (wellFounded_lt.min_le (s:=X) HB).trans_lt sd
  obtain ⟨r,b,ar,F,rB,bd,tb,R⟩:=Q a ad
  have aB := ar.trans_le rB
  by_cases atB : ∀ t<d,∃ b,t<b ∧ Reach B b ∧ First B
  · obtain ⟨b,_,_,FB⟩:=atB a ad
    exact ⟨B,aB,Bd,FB,reach_cofinal_right Bd.le
      (fun t td=>by obtain ⟨b,h,R,_⟩:=atB t td;exact ⟨b,h,R⟩)⟩
  push Not at atB
  obtain ⟨v,vd,stop⟩:=atB
  have near (t z : Ω) (tB : t<B) (zd : z<d) :
      ∃ r b,a<r ∧ First r ∧ t<r ∧ r<B ∧ z<b ∧ b<d ∧ Reach r b := by
    have bad : ¬HeadBound a d t := fun j=>wellFounded_lt.not_lt_min X j tB
    unfold HeadBound at bad
    push Not at bad
    obtain ⟨w,wd,deny⟩:=bad
    obtain ⟨r,b,ar,Fr,rB,bd,high,R⟩:=Q (max z (max v w)) (max_lt zd (max_lt vd wd))
    have zb := (le_max_left z (max v w)).trans_lt high
    have vb := ((le_max_left v w).trans (le_max_right z (max v w))).trans_lt high
    have wb := ((le_max_right v w).trans (le_max_right z (max v w))).trans_lt high
    have tr : t<r := lt_of_not_ge fun rt=>deny r b ar Fr rt bd wb R
    have rB' : r<B := rB.lt_of_ne (fun eq=>by subst r;exact stop b vb R Fr)
    exact ⟨r,b,ar,Fr,tr,rB',zb,bd,R⟩
  have FB : First B := by
    intro x P
    have xB := P.lt
    obtain ⟨r,b,ar,Fr,xr,rB,Bb,bd,R⟩:=near x B xB Bd
    exact Fr _ (P.ancestor xr (R.trim rB.le Bb.le))
  have RB (z) (Bz : B≤z) (zd : z<d) : Reach B z :=
    reach_of_heads aB Bz (fun t tB=>by
      obtain ⟨r,b,_,_,tr,rB,zb,_,R⟩:=near t z tB zd
      exact ⟨r,tr,rB,R.trim (rB.le.trans Bz) zb.le⟩)
  refine ⟨B,aB,Bd,FB,reach_cofinal_right Bd.le ?_⟩
  intro t td
  obtain ⟨r,b,_,_,_,_,hb,bd,_⟩:=near a (max t B) aB (max_lt td Bd)
  exact ⟨b,(le_max_left t B).trans_lt hb,RB b ((le_max_right t B).trans hb.le) bd⟩

#print axioms reach_cofinal_right
#print axioms first_head_dichotomy
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime

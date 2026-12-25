import LogicUnity.CrossRepo.DotWalls3TransfiniteNextComponent

/-! Finite comparison past the first epsilon root, into all
finite root-blocks. The proof works by genuine descent of the
upper coordinate, and stops exactly at the first fixed point
of left translation by L. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

noncomputable def epsilonRoot (T:O):O:=T*boostLimit

inductive ComponentRead (T:O):O→O→RowAnswer→Prop where
  | old {x y:O} {v:RowAnswer}:y<epsilonRoot T→GlobalRead T x y v→ComponentRead T x y v
  | cut {x y:O}:x<epsilonRoot T→epsilonRoot T≤y→ComponentRead T x y .none
  | root {y:O}:epsilonRoot T<y→y<epsilonRoot T*ω→ComponentRead T (epsilonRoot T) y .one
  | shift {x y:O} {v:RowAnswer}:0<x→x<y→ComponentRead T x y v→
    ComponentRead T (epsilonRoot T+x) (epsilonRoot T+y) v

theorem left_translation_fixed_ge_omega {L y:O} (lp:0<L) (eq:L+y=y):L*ω≤y := by
  have all:∀ n:ℕ,L*(n:O)+y=y:=by
    intro n; induction n with
    | zero=>simp
    | succ n ih=>rw [Nat.cast_succ,mul_add,mul_one,add_assoc,eq,ih]
  rw [←Ordinal.iSup_natCast,(Ordinal.isNormal_mul_right lp).map_iSup
    (show BddAbove (Set.range fun n:ℕ=>(n:O)) from ⟨ω,by rintro _ ⟨n,rfl⟩;exact (Ordinal.natCast_lt_omega0 n).le⟩)]
  exact Ordinal.iSup_le fun n=>le_self_add.trans_eq (all n)

theorem ComponentRead.total {T:O} (tp:0<T):
    ∀ y < epsilonRoot T*ω,∀ x<y,
      (∀ b<epsilonRoot T,∀ a<b,∃ v,GlobalRead T a b v)→
      ∃ v,ComponentRead T x y v := by
  let L:=epsilonRoot T
  have lp:0<L:=mul_pos tp boostLimit_isSuccLimit.bot_lt
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih=>
    intro yb x xy old
    by_cases yl:y<L
    · obtain ⟨v,tr⟩:=old y yl x xy
      exact ⟨v,.old yl tr⟩
    rcases lt_trichotomy x L with xl|eq|lx
    · exact ⟨_,.cut xl (not_lt.mp yl)⟩
    · subst x;exact ⟨_,.root xy yb⟩
    · have ex:L+(x-L)=x:=Ordinal.add_sub_cancel_of_le lx.le
      have ey:L+(y-L)=y:=Ordinal.add_sub_cancel_of_le (lx.trans xy).le
      have xp:0<x-L:=by
        apply pos_iff_ne_zero.2
        intro zero
        rw [zero,add_zero] at ex
        exact lx.ne ex
      have xy':x-L<y-L:=(add_lt_add_iff_left L).1 (by rwa [ex,ey])
      have yr:y-L<y:=by
        apply lt_of_le_of_ne
        · exact le_add_self.trans_eq ey
        · intro eq
          rw [eq] at ey
          exact yb.not_ge (left_translation_fixed_ge_omega lp ey)
      obtain ⟨v,tr⟩:=ih _ yr (yr.trans yb) _ xy' old
      have out : ComponentRead T (L+(x-L)) (L+(y-L)) v := ComponentRead.shift xp xy' tr
      exact ⟨v,by rwa [ex,ey] at out⟩

theorem ComponentRead.sound {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    {k:ℕ} (hk1:1≤k) (hk3:k≤3) {v:RowAnswer} (tr:ComponentRead T x y v):
    R k x y ↔ v.holds R k := by
  let L:=epsilonRoot T
  have m:Min1 (R 1) L:=boost_frontier_min1 hR first zt edge
  induction tr with
  | old _ tr=>exact tr.sound hR first zt edge hk1 hk3
  | cut xl ly=>
    exact iff_false_intro fun e=>m _ xl (rowOne_between hR (by decide) xl.le ly
      (presented_row_down hR (by decide) hk3 hk1 e))
  | root ly yb=>
    have idx:=boost_frontier_in_domain hR first zt edge
    have spec:=(kappaB_spec hR (by decide) idx).2
    rw [boost_frontier_kappa_unconditional hR first zt edge] at spec
    have r:=rowOne_between hR (by decide) ly.le
      (yb.le.trans (boost_first_roof_ge_root_omega hR first zt edge)) spec.1
    change R k _ _ ↔ k=1
    constructor
    · intro e
      by_contra ne
      exact Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) ly
        (presented_row_down hR (by decide) hk3 (by omega:2≤k) e) m
    · rintro rfl;exact r
  | shift xp xy _ ih=>
    exact (min1_shift_iff_N_all hR (by decide) m hk1 hk3 xp (xp.trans xy)).trans ih

theorem ComponentRead.output_bounded {T x y:O} {v:RowAnswer} (tr:ComponentRead T x y v):
    ∀ a b,v=.base a b→a < b∧b≤T := by
  induction tr with
  | old _ tr=>exact tr.output_bounded
  | cut _ _=>simp
  | root _ _=>simp
  | shift _ _ _ ih=>exact ih

theorem R3_compare_through_epsilon_root_omega {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (xy:x < y) (yb:y < epsilonRoot T*ω):
    ∃ v,ComponentRead T x y v ∧
      (∀ k,1≤k→k≤3→(R k x y↔v.baseHolds z T k)) := by
  obtain ⟨v,tr⟩:=ComponentRead.total (zero_le.trans_lt zt) y yb x xy
    (GlobalRead.total hR first zt edge)
  refine ⟨v,tr,fun k hk1 hk3=>(tr.sound hR first zt edge hk1 hk3).trans ?_⟩
  cases v with
  | none=>rfl
  | one=>rfl
  | base u w=>
    obtain ⟨uw,wt⟩:=tr.output_bounded u w rfl
    change R k u w ↔ if k≤2 then R3FirstBound.S2 k u w else u=z∧w=T
    split
    · exact R3FirstReduct.lower_two_agreement_of_rowTargets hR first w wt k (by assumption) u
    · have eq:k=3:=by omega
      subst k
      exact first_row3_base_iff hR first zt edge uw wt

#print axioms ComponentRead.total
#print axioms ComponentRead.sound
#print axioms R3_compare_through_epsilon_root_omega
end LogicUnity.CrossRepo.DotWalls3Transfinite

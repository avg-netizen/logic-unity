-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkIndex; 56 of 89 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkDepth

/-! # DotWalls3EpsilonRoofMarkIndex

3 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof:
`mark_index_gap`, `mark_self_fixed`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralCarlsonRecurrence

open scoped Ordinal

variable {M:O→Prop} {f:O→O}

theorem mark_index_cofinal (norm:Order.IsNormal f) (range:∀ i,M i↔∃ a,f a=i)
    {d e a b:O} (H:MarkDepth M d (f a)) (ed:e < d) (ba:b < a):
    ∃ c,b < c∧c < a∧MarkDepth M e (f c) := by
  obtain ⟨j,bj,ja,D⟩:=markDepth_cofinal H ed (norm.strictMono ba)
  obtain ⟨c,rfl⟩:=(range j).1 (markDepth_mark D)
  exact ⟨c,norm.strictMono.lt_iff_lt.mp bj,norm.strictMono.lt_iff_lt.mp ja,D⟩

/-- A derivative of depth d at epsilon enumeration index a
forces at least ω^d room starting at EVERY smaller index b.
The proof uses cofinality at successors and continuity at
limits, not a particular CNF or a finite-depth argument. -/
theorem mark_index_gap (norm:Order.IsNormal f) (range:∀ i,M i↔∃ a,f a=i) (d:O) {a b:O} (H:MarkDepth M d (f a)) (ba:b < a):
    b+ω^d≤a := by
  induction d using WellFoundedLT.induction generalizing a b with
  | ind d ih =>
    rcases eq_zero_or_pos d with rfl|dp
    · simpa using Order.add_one_le_of_lt ba
    by_cases suc:∃ e:O,d=e+1
    · obtain ⟨e,rfl⟩:=suc
      have each:∀ m:ℕ,b+ω^e*(m:O) < a:=by
        intro m
        induction m with
        | zero => simpa using ba
        | succ m hm =>
          obtain ⟨c,bc,ca,ent⟩:=mark_index_cofinal norm range H (lt_add_one e) hm
          have h:=ih e (lt_add_one e) ent bc
          rw [Nat.cast_succ,mul_add_one,←add_assoc]
          exact h.trans_lt ca
      calc
        b+ω^(e+1)=b+ω^e*ω:=by rw [opow_add,opow_one]
        _=b+ω^e*(⨆ m:ℕ,(m:O)):=by rw [Ordinal.iSup_natCast]
        _=⨆ m:ℕ,b+ω^e*(m:O):=by rw [Ordinal.mul_iSup,Ordinal.add_iSup]
        _≤a:=Ordinal.iSup_le fun m=>(each m).le
    have dl:Order.IsSuccLimit d:=by
      refine Ordinal.isSuccLimit_iff.2 ⟨dp.ne',fun e cov=>?_⟩
      have eq':Order.succ e=d:=cov.succ_eq
      exact suc ⟨e,by simpa [Order.succ_eq_add_one] using eq'.symm⟩
    letI : Nonempty (Set.Iio d):=⟨⟨0,dp⟩⟩
    conv_lhs=>rw [←dl.iSup_Iio,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,Ordinal.add_iSup]
    exact Ordinal.iSup_le fun e=>ih e.1 e.2 (markDepth_mono H e.2.le) ba

theorem mark_self_fixed (norm:Order.IsNormal f) (range:∀ i,M i↔∃ a,f a=i)
    {i:O} (eps:ω^i=i) (H:MarkDepth M i i):f i=i := by
  obtain ⟨a,ha⟩:=(range i).1 (markDepth_mark H)
  have ai : a ≤ i:=ha ▸ norm.strictMono.id_le a
  have ap:0 < a:=by
    by_contra! no
    have az:a=0:=le_antisymm no zero_le
    have j0:i=f 0:=by simpa [az] using ha.symm
    obtain ⟨j,_,ji,Dj⟩:=markDepth_cofinal H (eps_pos eps) (eps_pos eps)
    obtain ⟨c,hc⟩:=(range j).1 (markDepth_mark Dj)
    have l:f c < f 0:=by rwa [hc,←j0]
    exact not_lt_zero (norm.strictMono.lt_iff_lt.mp l)
  have H':MarkDepth M i (f a):=ha.symm ▸ H
  have low:=mark_index_gap norm range i H' ap
  have ia : i ≤ a:=by simpa [eps] using low
  have eq:a=i:=le_antisymm ai ia
  simpa [eq] using ha

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

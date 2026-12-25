import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTransExact
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence
open scoped Ordinal

theorem epsilon_surject_of_fixed {i:O} (e:ω^i=i):∃ a:O,ε_ a=i:=by
  have hmem:i∈Set.range (Ordinal.deriv (ω^·)):=
    (Ordinal.mem_range_deriv (isNormal_opow one_lt_omega0)).mpr e
  obtain ⟨a,ha⟩:=hmem
  exact ⟨a,by simpa [Ordinal.epsilon_eq_deriv] using ha⟩

theorem depth_index_cofinal {d e a b:O}
    (H:TransDepth d (ε_ a)) (ed:e < d) (ba:b < a):
    ∃ c,b < c∧c < a∧TransDepth e (ε_ c) := by
  have norm:Order.IsNormal (epsilon:O→O):=isNormal_veblen 1
  obtain ⟨j,bj,ja,D⟩:=transDepth_cofinal H ed (norm.strictMono ba)
  obtain ⟨c,rfl⟩:=epsilon_surject_of_fixed (transDepth_eps D)
  exact ⟨c,norm.strictMono.lt_iff_lt.mp bj,norm.strictMono.lt_iff_lt.mp ja,D⟩

/-- A derivative of depth d at epsilon enumeration index a
forces at least ω^d room starting at EVERY smaller index b.
The proof uses cofinality at successors and continuity at
limits, not a particular CNF or a finite-depth argument. -/
theorem transDepth_index_gap (d:O) {a b:O} (H:TransDepth d (ε_ a)) (ba:b < a):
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
          obtain ⟨c,bc,ca,ent⟩:=depth_index_cofinal H (lt_add_one e) hm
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
    exact Ordinal.iSup_le fun e=>ih e.1 e.2 (transDepth_mono H e.2.le) ba

/-- Self-depth is possible only at fixed points of the epsilon
enumeration itself (the zeta hierarchy). -/
theorem self_depth_epsilon_fixed {i:O} (H:TransDepth i i):ε_ i=i := by
  have e:=transDepth_eps H
  obtain ⟨a,ha⟩:=epsilon_surject_of_fixed e
  have norm:Order.IsNormal (epsilon:O→O):=isNormal_veblen 1
  have aI : a ≤ i:=ha ▸ norm.strictMono.id_le a
  have ap:0 < a:=by
    by_contra! no
    have az:a=0:=le_antisymm no zero_le
    have j0:i=ε_ (0:O):=by simpa [az] using ha.symm
    obtain ⟨j,_,ji,Dj⟩:=transDepth_cofinal H (eps_pos e) (eps_pos e)
    obtain ⟨c,hc⟩:=epsilon_surject_of_fixed (transDepth_eps Dj)
    have l:ε_ c < ε_ (0:O):=by rwa [hc,←j0]
    exact not_lt_zero (norm.strictMono.lt_iff_lt.mp l)
  have H':TransDepth i (ε_ a):=ha.symm ▸ H
  have low:=transDepth_index_gap i H' ap
  have ia : i ≤ a:=by simpa [e] using low
  have eq:a=i:=le_antisymm aI ia
  simpa [eq] using ha

theorem least_missing_index_epsilon_fixed (hn:2≤n) {H:O} (hH:H < coreBoundN n)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall (canon (·≤n) false) n H):
    ∃ i < thetaB (canon (·≤n) false) (coreBoundN n),
      lhB (canon (·≤n) false) (coreBoundN n) i=H∧ε_ i=i := by
  obtain ⟨i,hi,eq,D⟩:=least_missing_index_self_depth hn hH bad
  exact ⟨i,hi,eq,self_depth_epsilon_fixed D⟩

#print axioms transDepth_index_gap
#print axioms self_depth_epsilon_fixed
#print axioms least_missing_index_epsilon_fixed
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

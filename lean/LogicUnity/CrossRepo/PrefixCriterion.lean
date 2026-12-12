import LogicUnity.CrossRepo.ZetaExposure
import LogicUnity.CrossRepo.LiftSupport

/-! Exact boundary of the construction with moving post-double tails.
This is an obstruction to this construction only. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {p x r a : O} {H : O → O}

private theorem unique_tail {l k : O} (A : ShortAtom l a) (B : ShortAtom k a) : l=k := by
  obtain ⟨i,_,ia,il⟩ := A
  obtain ⟨j,_,ja,jk⟩ := B
  have e := (isNormal_veblen 1).strictMono.injective (ia.trans ja.symm)
  exact il.symm.trans ((congrArg trailingPower e).trans jk)

theorem MovingPrefix.avoids (D : MovingPrefix p x r H) (px : p<x)
    (j : EpsilonAtom) (jr : j.val ≤ r) : ¬ ExposesZetaLimit x (H j.val) := by
  suffices ∀ a, ExposesZetaLimit x a → ∀ i : EpsilonAtom, i.val ≤ r → H i.val=a → False from
    fun e => this _ e j jr rfl
  intro a e
  induction e with
  | @fixed a xa fa lim =>
    intro i ir eq
    have pi : p < i.val := by
      rcases lt_trichotomy i.val p with l|l|l
      · exact (xa.not_ge (eq.symm.trans_le ((D.low _ l).trans_le (l.trans px).le))).elim
      · exact (xa.ne (D.atp.symm.trans ((congrArg H l.symm).trans eq))).elim
      exact l
    rcases D.pairs _ i.property pi ir with ⟨l,li,_,dst⟩|iso
    · have lt := ((liftEps_mono D.mono D.eps) li).trans_eq (liftEps_atom _ i)
      rw [←eq] at fa
      have ep := D.eps i
      have tr : trailingPower (H i.val) = H i.val := by
        have h := trailingPower_of_pure_term (H i.val) (n:=1) Nat.one_pos
        change (ω:O)^H i.val = H i.val at ep
        simpa only [Nat.cast_one,mul_one,ep] using h
      exact lt.ne (unique_tail dst ⟨H i.val,epsilon_pos ep,fa,tr⟩)
    exact lim (eq ▸ iso.2)
  | @tail a l src la k hk sub ih =>
    intro i ir eq
    have xa := (zetaLimit_least x).1.1.trans_le (ExposesZetaLimit.bound (.tail src la k hk sub))
    have pi : p < i.val := by
      rcases lt_trichotomy i.val p with h|h|h
      · exact (xa.not_ge (eq.symm.trans_le ((D.low _ h).trans_le (h.trans px).le))).elim
      · exact (xa.ne (D.atp.symm.trans ((congrArg H h.symm).trans eq))).elim
      exact h
    have short : ∃ m < i.val, ShortAtom m i.val ∧
        ShortAtom (liftEps (atomMap H) m) (H i.val) := by
      rcases D.pairs _ i.property pi ir with h|iso
      · exact h
      have fa : ε_ a=a := by
        obtain ⟨b,hb⟩ := iso.2
        rw [←hb.trans eq]
        exact (nextZeta_least b).1.2
      have ep : (ω:O)^a=a := by simpa only [fa] using omega0_opow_epsilon a
      have tr : trailingPower a=a := by
        simpa only [Nat.cast_one,mul_one,ep] using trailingPower_of_pure_term a (n:=1) Nat.one_pos
      exact (la.ne (unique_tail src ⟨a,epsilon_pos ep,fa,tr⟩)).elim
    obtain ⟨m,mi,_,dst⟩ := short
    rw [eq] at dst
    have ml := unique_tail dst src
    rw [←ml] at hk
    obtain ⟨b,hb,eqb⟩ := liftEps_support D.mono D.eps m k hk
    have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hb
    rw [EpsTerm.val_code] at le
    exact ih b (le.trans (mi.le.trans ir)) eqb

theorem moving_prefix_iff (X : x ∈ incomingLimits) (S : Finset EpsilonAtom) :
    (∃ p<x, p ∈ allEpsLevels (canon (· ≤ 1) true) ∧
      ∃ r H, MovingPrefix p x r H ∧ r<x ∧ PrefixCovers r H S) ↔
    ∀ i ∈ S, ¬ExposesZetaLimit x i.val := by
  constructor
  · rintro ⟨p,px,_,r,H,D,_,cover⟩ i hi
    obtain ⟨j,jr,eq⟩ := cover i hi
    rw [←eq]
    exact D.avoids px j jr
  intro ok
  have hQ := presents_canon (· ≤ 1) true
  have co := incomingLimits_iff.mp X
  have J := all_levels_limit_closed (iv6_level_limit_closed hQ) x co.1 co.2
  obtain ⟨z,zx,W⟩ := prefix_cover_of_no_exposure J S ok
  obtain ⟨p,px,zp,P⟩ := co.2 z zx
  obtain ⟨r,H,D,rx,_,cover⟩ := W p (level_one_fixed_index hQ (P 1)) zp px
  exact ⟨p,px,P,r,H,D,rx,cover⟩

end LogicUnity.CrossRepo

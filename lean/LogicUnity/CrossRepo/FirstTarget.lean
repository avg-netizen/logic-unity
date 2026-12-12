import LogicUnity.CrossRepo.FirstAdditivePair
import Proofs.N61.TwoBlockReflection

/-! Finite strict first-row chains detect all the IV-6 levels.
The second-row extension spectrum carries their cofinality to the target. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {a b : O}

private def Steps (R : Rows) (n : ℕ) (x : ℕ → O) : Prop :=
  ∀ i < n, x i < x (i+1) ∧ R 1 (x i) (x (i+1))

private theorem steps_level (n : ℕ) (x : ℕ → O) (s : Steps Q (n+2) x) :
    x 0 ∈ level Q n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨lt,e⟩ := s 0 (by decide)
    obtain ⟨lt',e'⟩ := s 1 (by decide)
    have P := rowOne_strict_principal hQ le_rfl lt' e'
    exact (rowOne_double_iff hQ (positive_of_strict_rowOne hQ le_rfl lt e)).mp
      (rowOne_between hQ le_rfl le_self_add (P lt lt).le e)
  | succ n ih =>
    obtain ⟨lt,e⟩ := s 0 (by omega)
    have tail : Steps Q (n+2) (fun i => x (i+1)) := fun i hi => s (i+1) (by omega)
    exact reach_level_raises hQ n lt (ih _ tail) e

private theorem steps_below (cof : ∀ p<a, ∃ x<a, p<x ∧ x ∈ allEpsLevels Q)
    (n : ℕ) (p : O) (pa : p<a) :
    ∃ x : ℕ → O, p < x 0 ∧ (∀ i, x i<a) ∧ Steps Q n x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨y,ya,py,_⟩ := cof p pa
    exact ⟨fun _ => y,py,fun _ => ya,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨y,ya,py,hy⟩ := cof p pa
    obtain ⟨x,yx,bd,s⟩ := ih y ya
    have reach : y ∈ unboundedRowOne Q := (iv6_all_levels_eq_unbounded hQ) ▸ hy
    refine ⟨fun i => Nat.casesOn i y x,py,?_,?_⟩
    · rintro (_|i)
      · exact ya
      · exact bd i
    · rintro (_|i) hi
      · exact ⟨yx,reach _ yx.le⟩
      · exact s i (by omega)

private theorem steps_above (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b)
    (cof : ∀ p<a, ∃ x<a, p<x ∧ x ∈ allEpsLevels Q)
    (n : ℕ) (p : O) (pb : p<b) :
    ∃ y : ℕ → O, p < y 0 ∧ (∀ i ≤ n, y i<b) ∧ Steps Q n y := by
  let v : ℕ → O := fun _ => 0
  obtain ⟨f,fa,ext⟩ := rewitness₂_of_present_row hR le_rfl le_rfl P.2.1
    0 1 (n+1) v (fun _ => p) (fun i hi => (Nat.not_lt_zero i hi).elim) (fun _ => pb)
  obtain ⟨x,fx,xa,s⟩ := steps_below cof n (f 0) (fa 0)
  obtain ⟨g,gb,agr⟩ := ext (fun i => x i) (fun i => xa _)
  let y := push (n+1) g (push 1 (fun _ => p) v)
  let z := push (n+1) (fun i => x i) (push 1 f v)
  have zx (i : ℕ) (hi : i ≤ n) : z i = x i := dif_pos (Nat.lt_succ_of_le hi)
  have bound (i : ℕ) (hi : i ≤ n) : y i<b := by
    unfold y push
    rw [dif_pos (Nat.lt_succ_of_le hi)]
    exact gb _
  have mono (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) (h : z i < z j) : y i < y j :=
    lt_of_not_ge ((agr (.le j i) ⟨by omega,by omega⟩).not.mp h.not_ge)
  have zf : z (n+1) = f 0 := by simp [z,push]
  have yp : y (n+1) = p := by simp [y,push]
  refine ⟨y,?_,bound,?_⟩
  · rw [← yp]
    exact mono _ _ le_rfl (by omega) (by rw [zf,zx 0 (by omega)]; exact fx)
  intro i hi
  obtain ⟨lt,e⟩ := s i hi
  have r : R 1 (z i) (z (i+1)) := by
    rw [zx i hi.le,zx (i+1) hi]
    exact (additive_agreement_to_target hR P _ ((xa _).le.trans P.1.le) _).mpr e
  refine ⟨mono i (i+1) (by omega) (by omega) ?_,
    (additive_agreement_to_target hR P _ (bound _ hi).le _).mp ?_⟩
  · rwa [zx i hi.le,zx (i+1) hi]
  · exact ((agr (.row 1 i (i+1)) ⟨by omega,by omega⟩).mp ⟨by decide,r⟩).2

theorem first_additive_target_in_intersection (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) : b ∈ allEpsLevels (canon (· ≤ 1) true) := by
  have inc : a ∈ incomingLimits := by
    refine ⟨(additive_higher_source_epsilon_cofinal hR (by decide)
      le_rfl le_rfl P.1 P.2.1).1,?_⟩
    intro p pa
    obtain ⟨x,xa,px,hx⟩ := strict_higher_incoming_rowOne hR (by decide)
      le_rfl le_rfl P.1 P.2.1 p pa
    exact ⟨x,xa,px,(additive_agreement_to_target hR P _ P.1.le _).mp hx⟩
  intro n
  apply iv6_level_limit_closed hQ n b (zero_le.trans_lt P.1)
  intro p pb
  obtain ⟨y,py,bd,s⟩ := steps_above hR P (incomingLimits_iff.mp inc).2 (n+2) p pb
  exact ⟨_,bd 0 (by omega),py,steps_level n y s⟩

/-- Any intervening intersection point reaches b, so the respect law
would shorten the proper second-row edge. -/
theorem first_additive_target_isLeast (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    IsLeast (allEpsLevels (canon (· ≤ 1) true) ∩ Set.Ioi a) b := by
  refine ⟨⟨first_additive_target_in_intersection hR P,P.1⟩,?_⟩
  rintro x ⟨hx,ax⟩
  by_contra! xb
  have reach : x ∈ unboundedRowOne Q := (iv6_all_levels_eq_unbounded hQ) ▸ hx
  have e := (additive_agreement_to_target hR P b le_rfl x).mpr (reach b xb.le)
  have ax' : a < x := ax
  exact xb.not_ge (P.2.2 a x ax'
    (row_respects_previous hR (k:=1) (by decide) le_rfl ax'.le P.2.1 e)).2

theorem first_additive_pair_enumOrd (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    ∃ i : O, enumOrd (allEpsLevels (canon (· ≤ 1) true)) i = a ∧
      enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ i) = b := by
  have ub : ¬ BddAbove (allEpsLevels Q) := by
    rintro ⟨p,hp⟩
    obtain ⟨x,px,hx⟩ := iv6_intersection_unbounded hQ le_rfl p
    exact px.not_ge (hp hx)
  obtain ⟨i,hi⟩ := enumOrd_surjective ub (first_additive_source_in_intersection hR P)
  have L := first_additive_target_isLeast hR P
  exact ⟨i,hi,le_antisymm (enumOrd_succ_le ub L.1.1 (hi.trans_lt P.1))
    (L.2 ⟨enumOrd_mem ub _,hi.symm.trans_lt (enumOrd_strictMono ub (lt_succ i))⟩)⟩

end LogicUnity.CrossRepo

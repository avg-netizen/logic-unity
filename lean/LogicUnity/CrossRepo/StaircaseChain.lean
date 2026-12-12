import LogicUnity.CrossRepo.EarlierPartner
import Mathlib.Data.Fin.VecNotation

/-! Joint leastness for finite staircase diagrams. The fixed parameter
of each stage is the least base of the preceding stage; one can compare
all the bases and partners at once to any competing finite chain. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.Lanes.OpusA LogicUnity.Lanes.AstraA6
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- The seed epsilon has exactly its double as cap. Reflect the
addition and row-one witnesses below any putative longer reach. -/
theorem epsilonZero_exact_double (hR : presents (·≤1) true R) :
    RowOneExactCap R (ε_ 0) ((ε_ 0)+(ε_ 0)) := by
  let a : O := ε_ 0
  have ea : (ω:O)^a=a := omega0_opow_epsilon _
  have ap := epsilon_pos ea
  have edge := (rowOne_double_iff hR ap).2 ea
  refine ⟨le_self_add,fun z lo => ⟨?_,fun h => rowOne_between hR le_rfl lo h edge⟩⟩
  intro h
  by_contra! bad
  let M : Matrix := .conj (.neg (.le 0 2)) (.conj (.add 0 0 1) (.row 1 0 1))
  let v : Fin 2 → O := ![a,a+a]
  have both (i : Fin 2) : v i < z := by
    fin_cases i
    · exact le_self_add.trans_lt bad
    · exact bad
  have eval : M.eval R (·≤1) true (env 2 v (fun _ => 0)) := by
    simp [M,Matrix.eval,env,v,ap.ne',edge]
  obtain ⟨w,hw,data⟩ := pull hR le_rfl h 2 1 M (by simp [M,Matrix.inScope])
    (fun _ => 0) (fun _ _ => ap) v both eval
  have exactData : w 0 ≠ 0 ∧ w 0+w 0=w 1 ∧ R 1 (w 0) (w 1) := by
    simpa [M,Matrix.eval,env] using data
  obtain ⟨nz,sum,r⟩ := exactData
  have ge := epsilon_zero_le_of_reach_double hR le_rfl (pos_iff_ne_zero.2 nz) (sum.symm ▸ r)
  exact (hw 0).not_ge ge

theorem earlierNext_mono_le (R : Rows) (hR : presents (·≤1) true R)
    {p q : BelowLongEpsilon} (h : (p:O)≤q) :
    (earlierNext R hR p : O)≤earlierNext R hR q := by
  rcases h.eq_or_lt with eq | h
  · have ep : p=q := Subtype.ext eq
    rw [ep]
  · exact (earlierNext_strict R hR h).le

/-- Every witness for the whole tower of earlier-parameter
diagrams is bounded below at every base, simultaneously. -/
theorem earlierStaircase_chain_base_le (R : Rows) (hR : presents (·≤1) true R)
    (seed : BelowLongEpsilon) {x y : ℕ → O} {N : ℕ}
    (lo : (seed:O)≤x 0) (start : (ω:O)^(x 0)=x 0)
    (arcs : ∀ n<N, EarlierPartner R (x n) (x (n+1)) (y n)) :
    ∀ n≤N, (earlierStaircase R hR seed n : O)≤x n ∧ (ω:O)^(x n)=x n := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨lo,start⟩
  | succ n ih =>
    intro h
    obtain ⟨below,ex⟩ := ih (Nat.le_of_succ_le h)
    have hit := arcs n (Nat.lt_of_succ_le h)
    refine ⟨?_,(earlierPartner_bound hR ex hit).1⟩
    by_cases p : x n<longMinimum 1
    · let q : BelowLongEpsilon := ⟨x n,ex,p⟩
      exact (earlierNext_mono_le R hR (q:=q) below).trans
        ((earlierNext_spec R hR q).2.2 ⟨y n,hit⟩)
    · exact ((earlierStaircase R hR seed (n+1)).2.2.le.trans (le_of_not_gt p)).trans hit.1.le

theorem earlierStaircase_chain_le (R : Rows) (hR : presents (·≤1) true R)
    (seed : BelowLongEpsilon) {x y : ℕ → O} {N : ℕ}
    (lo : (seed:O)≤x 0) (start : (ω:O)^(x 0)=x 0)
    (arcs : ∀ n<N, EarlierPartner R (x n) (x (n+1)) (y n)) (n : ℕ) (h : n<N) :
    let r : O := earlierStaircase R hR seed n
    let a : O := earlierStaircase R hR seed (n+1)
    let b := a^r
    let c := b+(a+r)
    r≤x n ∧ a≤x (n+1) ∧ b≤y n ∧ c≤y n+(x (n+1)+x n) := by
  intro r a b c
  obtain ⟨er,ex⟩ := earlierStaircase_chain_base_le R hR seed lo start arcs n h.le
  obtain ⟨ea,_⟩ := earlierStaircase_chain_base_le R hR seed lo start arcs (n+1) h
  have ap : 0<x (n+1) := (epsilon_pos ex).trans (arcs n h).1
  have bp : b≤y n := by
    calc
      b ≤ (x (n+1))^r := opow_le_opow_left _ ea
      _ ≤ (x (n+1))^(x n) := opow_le_opow_right ap er
      _ ≤ y n := (earlierPartner_bound hR ex (arcs n h)).2.1
  exact ⟨er,ea,bp,add_le_add bp (add_le_add ea er)⟩

/-- An added decomposable coordinate has no outgoing proper first row.
This lemma applies to offsets and endpoints of the staircase. -/
theorem decomposable_rowOne_diag (hR : presents (·≤1) true R) {a b z : O}
    (lo : a<a+b) (hi : b<a+b) :
    R 1 (a+b) z ↔ z=a+b := by
  constructor
  · intro h
    have le := presented_row_le hR le_rfl h
    rcases le.eq_or_lt with eq | lt
    · exact eq.symm
    exact (lt_irrefl _ ((principal_of_reach hR le_rfl h lt) lo hi)).elim
  · rintro rfl
    exact row_reflexive hR Nat.one_pos le_rfl _

/-- Roles of the complete finite signed charts. A stage index can be
restricted to a finite prefix without changing its interpretation. -/
inductive StairPoint where
  | zero | one | seed | seedCap | seedAfter
  | base (n : ℕ) | offset (n : ℕ) | partner (n : ℕ) | cap (n : ℕ) | after (n : ℕ)
  deriving DecidableEq

namespace StairPoint
variable (R : Rows) (hR : presents (·≤1) true R)

noncomputable def old (n : ℕ) : O := earlierStaircase R hR epsilonStart n
noncomputable def next (n : ℕ) : O := earlierStaircase R hR epsilonStart (n+1)
noncomputable def top (n : ℕ) : O := next R hR n ^ old R hR n + (next R hR n+old R hR n)

noncomputable def value : StairPoint → O
  | .zero => 0
  | .one => 1
  | .seed => ε_ 0
  | .seedCap => ε_ 0+ε_ 0
  | .seedAfter => (ε_ 0+ε_ 0)+1
  | .base n => next R hR n
  | .offset n => next R hR n+old R hR n
  | .partner n => next R hR n ^ old R hR n
  | .cap n => top R hR n
  | .after n => top R hR n+1

noncomputable def last : StairPoint → O
  | .seed => ε_ 0+ε_ 0
  | .base n | .partner n => top R hR n
  | p => value R hR p

include hR in
private theorem exact_diag (x : O) (h : ∀ y>x, ¬ R 1 x y) : RowOneExactCap R x x := by
  refine ⟨le_rfl,fun y lo => ⟨?_,?_⟩⟩
  · intro hit
    exact le_of_not_gt (fun lt => h y lt hit)
  · intro hi
    obtain rfl : y=x := le_antisymm hi lo
    exact row_reflexive hR Nat.one_pos le_rfl _

include hR in
private theorem exact_succ (a : O) : RowOneExactCap R (a+1) (a+1) :=
  exact_diag R hR _ (fun _ lt h => not_succ_of_reach hR le_rfl h lt a rfl)

include hR in
private theorem exact_sum {a b : O} (h : a<a+b) (g : b<a+b) :
    RowOneExactCap R (a+b) (a+b) :=
  exact_diag R hR _ (fun _ lt p => lt.not_ge ((decomposable_rowOne_diag hR h g).1 p).le)

/-- A certified row-one answer on every staircase coordinate, even
for a target outside the finite chart used to name the source. -/
theorem last_exact (x : StairPoint) : RowOneExactCap R (value R hR x) (last R hR x) := by
  have e : (ω:O)^(ε_ 0)=ε_ 0 := omega0_opow_epsilon _
  have positive (n : ℕ) : 0<old R hR n :=
    epsilon_pos (earlierStaircase R hR epsilonStart n).2.1
  have lt (n : ℕ) : old R hR n < next R hR n :=
    earlierStaircase_strict R hR epsilonStart (Nat.lt_succ_self n)
  have main (n : ℕ) := earlierStaircase_caps R hR epsilonStart n
  cases x with
  | zero =>
    exact exact_diag R hR 0 (fun y h => zero_row_strict_impossible hR Nat.one_pos le_rfl h)
  | one => simpa [value,last] using exact_succ R hR 0
  | seed => exact epsilonZero_exact_double hR
  | seedCap =>
    exact exact_sum R hR (lt_add_of_pos_right _ (epsilon_pos e))
      (lt_add_of_pos_right _ (epsilon_pos e))
  | seedAfter => exact exact_succ R hR _
  | base n => exact (main n).2.1
  | offset n =>
    have up := lt_add_of_pos_right (next R hR n) (positive n)
    exact exact_sum R hR up ((lt n).trans up)
  | partner n => exact (main n).2.2
  | cap n =>
    let a := next R hR n
    let p := old R hR n
    let b := a^p
    have m : EarlierPartner R p a b := (main n).1
    have up : b<b+(a+p) := lt_add_of_pos_right _ ((positive n).trans_le le_add_self)
    have principal := principal_of_reach hR le_rfl m.2.2.2 up
    exact exact_sum R hR up ((principal m.2.1 (m.1.trans m.2.1)).trans up)
  | after n => exact exact_succ R hR _

theorem rowOne_iff (x : StairPoint) (y : O) :
    R 1 (value R hR x) y ↔ value R hR x≤y ∧ y≤last R hR x := by
  have cap := last_exact R hR x
  exact ⟨fun p => ⟨presented_row_le hR le_rfl p,(cap.2 _ (presented_row_le hR le_rfl p)).1 p⟩,
    fun ⟨lo,hi⟩ => (cap.2 _ lo).2 hi⟩

theorem seed_order :
    value R hR .zero < value R hR .one ∧ value R hR .one < value R hR .seed ∧
      value R hR .seed < value R hR .seedCap ∧ value R hR .seedCap < value R hR .seedAfter ∧
      value R hR .seedAfter < value R hR (.base 0) := by
  let a : O := ε_ 0
  let b := next R hR 0
  have e : (ω:O)^a=a := omega0_opow_epsilon _
  have h : (1:O)<a := one_lt_omega0.trans (omega_lt_of_epsilon e)
  have ab : a<b := (earlierNext_spec R hR epsilonStart).1
  have eb : (ω:O)^b=b := (earlierNext R hR epsilonStart).2.1
  have P : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  exact ⟨zero_lt_one,h,lt_add_of_pos_right _ (epsilon_pos e),lt_add_one _,
    P (P ab ab) (h.trans ab)⟩

theorem stage_order (n : ℕ) :
    value R hR (.base n) < value R hR (.offset n) ∧
    value R hR (.offset n) < value R hR (.partner n) ∧
    value R hR (.partner n) < value R hR (.cap n) ∧
    value R hR (.cap n) < value R hR (.after n) ∧
    value R hR (.after n) < value R hR (.base (n+1)) := by
  let p := old R hR n
  let a := next R hR n
  let b := a^p
  let c := top R hR n
  have ep : (ω:O)^p=p := (earlierStaircase R hR epsilonStart n).2.1
  have hit : EarlierPartner R p a b := (earlierStaircase_caps R hR epsilonStart n).1
  have d : a<a+p := lt_add_of_pos_right _ (epsilon_pos ep)
  have tc : b<c := lt_add_of_pos_right _ ((epsilon_pos ep).trans_le le_add_self)
  have bp := principal_of_reach hR le_rfl hit.2.2.2 tc
  have cN : c<next R hR (n+1) := earlierStaircase_endpoint_next R hR epsilonStart n
  have H : (ω:O)^(next R hR (n+1))=next R hR (n+1) :=
    (earlierStaircase R hR epsilonStart (n+2)).2.1
  exact ⟨d,bp hit.2.1 (hit.1.trans hit.2.1),tc,lt_add_one _,
    (epsilon_is_limit H).add_one_lt cN⟩

end StairPoint
end LogicUnity.CrossRepo

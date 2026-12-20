import LogicUnity.CrossRepo.RealizeTapeCostSearch

/-!
# A computable strict descent depending only on the pattern and input

Minimization is over all tables, all charts, and all acting words.
The assumption about Laver tables supplies an initial finite cutoff.
The descent from an individual minimum does not use that assumption.
-/

namespace LogicUnity.CrossRepo.RealizeTapeCost
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed RawCallOrder
open Proofs.III25 AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open AppFiniteLimitTransport AppSingleLevelPathBudget RealizeFiniteOrbits
open RealizeAdmittedChart RealizeTapeRecognition RealizeTapeMinimum
open AppMixedSuffix (valid_bounded)
set_option linter.unusedSectionVars false
variable {K N c m n t x y u : ℕ} {P Q : Pat} {xs : List ℕ} {w : LTerm}

theorem descent {p q : ℕ} (hp : IsLeast (Keys P m) p)
    (hq : IsLeast (Keys Q m) q) (e : Move m Q P) : q < p := by
  obtain ⟨K,C,rfl⟩ := hp.1
  obtain ⟨D,_,l⟩ := C.move e
  exact lt_of_le_of_lt (hq.2 ⟨K,D,rfl⟩) l

theorem width {p q : ℕ} (hp : IsLeast (Keys P m) p)
    (hq : IsLeast (Keys P n) q) (a : 0 < m) (l : m ≤ n) : p ≤ q := by
  obtain ⟨K,C,rfl⟩ := hq.1
  have t := shorten a l C.lined
    ((C.good.le (by have := C.valid.base_len; omega) le_rfl).trans_lt C.good.active)
  let D : Chart K m P := ⟨C.valid,C.theta,C.good,C.words,C.rows,C.word,C.last,t⟩
  exact hp.2 ⟨K,D,rfl⟩

theorem minimum_top {p : ℕ} (hp : IsLeast (Keys P m) p) (C : Chart K m P)
    (e : C.key = p) (D : Chart N m P) : C.top ≤ D.top := by
  by_contra! l
  have u := (hp.2 ⟨N,D,rfl⟩).trans_lt D.key_lt
  have d : 2^(D.top+1) ≤ (2:ℕ)^C.top := Nat.pow_le_pow_right (by decide) l
  exact lt_irrefl _ ((e.trans_lt u).trans_le (d.trans (Nat.le_add_right ..)))

open RealizeQiComparison (index residue residue_pure)
open OmegaLinedSeeds
variable (L : Leveled)

def limit (m : ℕ) (P : Pat) := index L (RealizeQiComparison.pure (uL (m+P.length)))

theorem enough (v : Valid P) (a : 0 < m) : entries m P (limit L m P) ≠ [] := by
  apply compiled_iff.mpr
  have z : evalL (limit L m P+1) (uL (m+P.length)) ≠ 2^(limit L m P+1) := by
    rw [← residue_pure,Ne,RealizeQiComparison.zero_iff L]
    exact Nat.not_succ_le_self _
  exact ⟨(AppSingleLevelPathBudget.initial v a z).choose⟩

def winner (v : Valid P) (a : 0 < m) := pick m P (limit L m P) (enough L v a)

def cost (m : ℕ) (P : Pat) :=
  if v : patternSyntax P then
    if a : 0 < m then value (winner L (valid_iff_syntax.mpr v) a) else 0
  else 0

theorem exact_cost (v : Valid P) (a : 0 < m) :
    IsLeast (Keys P m) (cost L m P) := by
  rw [cost,dif_pos (valid_iff_syntax.mp v),dif_pos a]
  exact least (enough L v a)

theorem strict_move (v : Valid P) (a : 0 < m) (e : Move m Q P) :
    cost L m Q < cost L m P := by
  obtain ⟨K,C,_⟩ := (exact_cost L v a).1
  obtain ⟨D,_⟩ := C.move e
  exact descent (exact_cost L v a) (exact_cost L D.valid a) e

theorem mono_cost (v : Valid P) (l : m ≤ n) : cost L m P ≤ cost L n P := by
  rcases Nat.eq_zero_or_pos m with rfl|a
  · rw [cost,dif_pos (valid_iff_syntax.mp v),dif_neg (by decide : ¬ 0 < 0)]
    exact Nat.zero_le _
  exact width (exact_cost L v a) (exact_cost L v (a.trans_le l)) a l


end LogicUnity.CrossRepo.RealizeTapeCost

#print axioms LogicUnity.CrossRepo.RealizeTapeCost.descent
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.width
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.minimum_top
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.enough
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.exact_cost
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.strict_move
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.mono_cost


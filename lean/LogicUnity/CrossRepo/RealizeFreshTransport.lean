import LogicUnity.CrossRepo.RealizeFreshActions

/-!
# Moving the ambiguity past any prescribed bounded observations

Translate all three input expressions by repeated application of j.
The first two are indistinguishable on the old orbit and on a growing
initial segment. Applying either one to the third tests the lost point.
-/

namespace LogicUnity.CrossRepo.RealizeFresh

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def rWord : Code := .app (.app .gen .gen) .gen
def aWord : Code := .app rWord (.app .gen .gen)
def bWord : Code := orbitWord 3

def translate : ℕ → Code → Code
  | 0, w => w
  | n+1, w => .app .gen (translate n w)

def delta (n : ℕ) := (E.act j)^[n] (gapPoint j)

theorem translate_crit (n : ℕ) (w : Code) :
    E.crit (eval C j (translate n w)) = (E.act j)^[n] (E.crit (eval C j w)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [translate,eval,E.crit_app,ih,Function.iterate_succ_apply'];rfl

theorem transport (n : ℕ) (w : Code) (x : α) :
    E.act (eval C j (translate n w)) ((E.act j)^[n] x) =
      (E.act j)^[n] (E.act (eval C j w) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [translate,eval,eval,Function.iterate_succ_apply',Function.iterate_succ_apply',E.act_app,ih]

theorem iter (n i : ℕ) : (E.act j)^[n] (κ i) = κ (n+i) := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.succ_add];rfl

theorem bounds (n : ℕ) : κ (n+2) < delta j n ∧ delta j n < κ (n+3) := by
  rw [←iter,←iter,delta]
  exact ⟨(E.act_strictMono j).iterate _ (gap j).1,(E.act_strictMono j).iterate _ (gap j).2⟩

theorem leaves (n : ℕ) : delta j n ∉ Set.range κ :=
  off (bounds j n).1 (bounds j n).2

local notation "W" => (fun n w => eval C j (translate n w))

theorem a_crit (n : ℕ) : E.crit (W n aWord) = delta j n :=
  (translate_crit C j n _).trans (congrArg (E.act j)^[n] (cut_a j))

theorem b_crit (n : ℕ) : E.crit (W n bWord) = κ (n+3) := by
  rw [translate_crit,bWord,eval_orbit,crit_uWord,iter]

theorem low (n : ℕ) {x : α} (l : x ≤ κ (n+2)) :
    E.act (W n aWord) x = x ∧ E.act (W n bWord) x = x := by
  have d := bounds j n
  exact ⟨E.crit_fix _ _ (by rw [a_crit];exact l.trans_lt d.1),
    E.crit_fix _ _ (by rw [b_crit];exact l.trans_lt (d.1.trans d.2))⟩

theorem invisible (n i : ℕ) :
    E.act (W n aWord) (κ i) = E.act (W n bWord) (κ i) := by
  rcases le_total i n with t|t
  · have q := low C j n ((kappa_strictMono E j).monotone (t.trans (Nat.le_add_right _ 2)))
    exact q.1.trans q.2.symm
  obtain ⟨k,rfl⟩ : ∃ k, i = n+k := ⟨i-n,(Nat.add_sub_of_le t).symm⟩
  rw [←iter,transport,transport,bWord,eval_orbit]
  exact congrArg (E.act j)^[n] (agree j k)

theorem point_value (n : ℕ) : E.act (W n rWord) (κ (n+1)) = delta j n := by
  rw [←iter,transport];rfl

theorem a_hit (n : ℕ) : E.act (W n aWord) (delta j n) = κ (n+3) := by
  rw [delta,transport,←iter]
  exact congrArg (E.act j)^[n] (a_new j)

theorem b_miss (n : ℕ) : E.act (W n bWord) (delta j n) = delta j n :=
  E.crit_fix _ _ ((bounds j n).2.trans_eq (b_crit C j n).symm)

theorem returns_high (n : ℕ) :
    E.act (E.app (W n aWord) (W n rWord)) (κ (n+1)) = κ (n+3) ∧
    ¬Hit E j (E.app (W n bWord) (W n rWord)) (n+1) := by
  have a := E.act_app (W n aWord) (W n rWord) (κ (n+1))
  have b := E.act_app (W n bWord) (W n rWord) (κ (n+1))
  have c := low C j n ((kappa_strictMono E j).monotone (show n+1 ≤ n+2 by omega))
  rw [c.1,point_value,a_hit] at a
  rw [c.2,point_value,b_miss] at b
  exact ⟨a,by rw [Hit,b];exact leaves j n⟩

end LogicUnity.CrossRepo.RealizeFresh

#print axioms LogicUnity.CrossRepo.RealizeFresh.translate_crit
#print axioms LogicUnity.CrossRepo.RealizeFresh.transport
#print axioms LogicUnity.CrossRepo.RealizeFresh.bounds
#print axioms LogicUnity.CrossRepo.RealizeFresh.leaves
#print axioms LogicUnity.CrossRepo.RealizeFresh.low
#print axioms LogicUnity.CrossRepo.RealizeFresh.invisible
#print axioms LogicUnity.CrossRepo.RealizeFresh.point_value
#print axioms LogicUnity.CrossRepo.RealizeFresh.a_hit
#print axioms LogicUnity.CrossRepo.RealizeFresh.b_miss
#print axioms LogicUnity.CrossRepo.RealizeFresh.returns_high

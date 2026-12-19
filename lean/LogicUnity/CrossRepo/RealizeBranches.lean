import LogicUnity.CrossRepo.RealizeChartTransient

/-!
# Successive literal limit branches

At stage n take precisely the m=n child of rawStep. Prove the pattern,
position codes and action words persist when n is increased. None of
the three is recomputed by compiling the new pattern.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P Q : Pat} {T : Deck}

def child (P : Pat) (n : ℕ) := (Raw.E P (n+1)).getD []
def width (P : Pat) (n : ℕ) := (child P n).length

def pointCode (P : Pat) (T : Deck) (i : ℕ) := (branch P T i).1 i
def actionCode (P : Pat) (T : Deck) (i : ℕ) := rowCode (branch P T i) i
def row (P : Pat) (i : ℕ) := (child P i).getD i ([],0)

theorem eiter_next {a n : ℕ} (e : Eiter a n P = some Q) :
    Eiter a (n+1) P = Estep a Q := by
  induction n generalizing P with
  | zero => rw [←Option.some.inj (show some P = some Q from e),Eiter];cases Estep a P <;> rfl
  | succ n ih =>
    rw [Eiter] at e
    obtain ⟨R,b,c⟩ := Option.bind_eq_some_iff.mp e
    rw [Eiter,b,Option.bind_some,ih c]

theorem expand_next {a n : ℕ} (e : Eiter a n P = some Q)
    {R : Pat} (b : Estep a Q = some R) (J : Code) (k : ℕ) (T : Deck) :
    expand a J (n+1) k P T =
      RealizeQiTrace.round Q (expand a J n k P T) a (.app J (lining (k+n))) := by
  induction n generalizing P T k with
  | zero =>
    have s : P = Q := Option.some.inj e
    subst Q
    rw [RealizeQiTrace.expand.eq_2,b]
    rfl
  | succ n ih =>
    rw [Eiter] at e
    obtain ⟨S,d,c⟩ := Option.bind_eq_some_iff.mp e
    rw [RealizeQiTrace.expand.eq_2,d]
    conv_rhs => rw [RealizeQiTrace.expand.eq_2,d]
    dsimp only
    rw [ih c]
    rw [show k+1+n=k+(n+1) by omega]

theorem prefix_step {a : ℕ} (r : Estep a P = some Q) : P <+: Q := by
  change copied (P ++ [([a,P.length+1,P.length+2],1)]) = some Q at r
  rw [copied,List.getLast?_concat] at r
  split at r
  · cases r
  dsimp only at r
  rw [copiedWith] at r
  split at r
  · cases r
  obtain ⟨R,_,g⟩ := Option.map_eq_some_iff.mp r
  rw [List.dropLast_concat] at g
  exact ⟨R,g⟩

theorem prefix_round (len : T.2.length = P.length) (a : ℕ) (w : Code) :
    let T' := RealizeQiTrace.round P T a w
    T.2 <+: T'.2 ∧ ∀ i ≤ P.length+1, T'.1 i = T.1 i := by
  simp only [RealizeQiTrace.round,copy,AppPartialCopy.copyData,augment,List.getLast?_concat,
    List.length_append,List.length_singleton,Nat.add_sub_cancel]
  refine ⟨?_,?_⟩
  · rw [←len,List.take_left]
    exact List.prefix_append ..
  · intro i h
    rw [if_pos h,if_pos h]

theorem run (v : Valid P) (lim : Raw.case P = .limit) (n : ℕ) :
    Raw.E P (n+1) = some (child P n) := by
  obtain ⟨Q,e,_⟩ := limit_E_total v lim (n+1)
  rw [child,e];rfl

theorem step (v : Valid P) (lim : Raw.case P = .limit) (n : ℕ) :
    rawStep P n = some (child P n) := by rw [rawStep,lim];exact run v lim n

theorem valid (v : Valid P) (lim : Raw.case P = .limit) (n : ℕ) : Valid (child P n) := by
  obtain ⟨Q,e,t⟩ := limit_E_total v lim (n+1)
  rwa [child,e]

theorem next (v : Valid P) (lim : Raw.case P = .limit) (n : ℕ) :
    ∃ a, 0 < a ∧ a ≤ width P n ∧ Estep a (child P n) = some (child P (n+1)) ∧
    ∀ (T : Deck) (J : Code), T.2.getLast? = some J →
      branch P T (n+1) = RealizeQiTrace.round (child P n) (branch P T n) a
        (.app J (lining (n+1))) := by
  obtain ⟨t,last,pos,bound⟩ := limit_terminal v lim
  let a := fromEnd t.1 3
  have by_n (m : ℕ) : Eiter a (m+1) P.dropLast = some (child P m) := by
    have e := run v lim m
    rw [Raw.E,last] at e
    exact e
  have r := (eiter_next (by_n n)).symm.trans (by_n (n+1))
  have sz : 2 < P.length := by
    have u := v.base_len
    by_contra! b
    simp [Raw.case,le_antisymm b u] at lim
  obtain ⟨Q,e,_,l⟩ := eiter_total pos (n+1) _ (v.dropLast sz) bound
  have h := Option.some.inj (e.symm.trans (by_n n))
  subst Q
  refine ⟨a,pos,bound.trans l,r,?_⟩
  intro T J jlast
  rw [branch,last,jlast,branch,last,jlast]
  simpa only [Nat.zero_add] using expand_next (by_n n) r J 0 (RealizeQiTrace.truncate T)

theorem extends_pattern (v : Valid P) (lim : Raw.case P = .limit) (n : ℕ) :
    child P n <+: child P (n+1) := by
  obtain ⟨_,_,_,r,_⟩ := next v lim n
  exact prefix_step r

theorem grows (v : Valid P) (lim : Raw.case P = .limit) : StrictMono (width P) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  obtain ⟨a,p,l,r,_⟩ := next v lim n
  obtain ⟨Q,e,_,z⟩ := estep_total (valid v lim n) p l
  have b := Option.some.inj (e.symm.trans r)
  subst Q
  unfold width at *
  omega

theorem long (v : Valid P) (lim : Raw.case P = .limit) (n : ℕ) : n < width P n := by
  have a := (valid v lim 0).base_len
  have z := stretch (grows v lim) (Nat.zero_le n)
  have h := (grows v lim).monotone (Nat.zero_le n)
  change 2 ≤ width P 0 at a
  omega


end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.expand_next
#print axioms LogicUnity.CrossRepo.RealizeBranches.prefix_round
#print axioms LogicUnity.CrossRepo.RealizeBranches.step
#print axioms LogicUnity.CrossRepo.RealizeBranches.next
#print axioms LogicUnity.CrossRepo.RealizeBranches.grows
#print axioms LogicUnity.CrossRepo.RealizeBranches.long

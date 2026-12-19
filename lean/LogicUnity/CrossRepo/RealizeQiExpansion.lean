import LogicUnity.CrossRepo.RealizeQiTrace
import LogicUnity.CrossRepo.RawValidCallOrder

/-!
# Explicit syntax for the E case

Each round starts by appending the auxiliary three-entry row in Estep.
Its word is the original last word applied to the chosen lining witness.
After taking Copied we recover the original prefix and the correct new top.
-/

namespace LogicUnity.CrossRepo.RealizeQiTrace

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open LaverFBridge AppRibbonCopy AppMixedSuffix RawTransientClosure
open RawCallOrder RealizeQiSource

def lining : ℕ → Code
  | 0 => .gen
  | i+1 => .app (.app .gen .gen) (lining i)

def augment (P : Pat) (D : Deck) (w : Code) : Deck :=
  (fun i => if i ≤ P.length+1 then D.1 i else w.app (D.1 (i-1)), D.2 ++ [w])

def round (P : Pat) (D : Deck) (a : ℕ) (w : Code) :=
  copy (P ++ [expansionTag a P.length]) (augment P D w)

def expand (a : ℕ) (J : Code) : ℕ → ℕ → Pat → Deck → Deck
  | 0, _, _, D => D
  | r+1, n, P, D =>
    match Estep a P with
    | none => D
    | some Q => expand a J r (n+1) Q (round P D a (.app J (lining n)))

def branch (P : Pat) (D : Deck) (m : ℕ) :=
  match P.getLast?,D.2.getLast? with
  | some (r,_),some J => expand (fromEnd r 3) J (m+1) 0 P.dropLast (RealizeQiTrace.truncate D)
  | _,_ => D

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable {C : ComposeLaws E} {j : E.A} {P Q : Pat} {D : Deck}

theorem eval_lining (C : ComposeLaws E) (j : E.A) (i : ℕ) :
    eval C j (lining i) = wit E j i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [lining,eval,ih]; rfl

theorem augment_eq (C : ComposeLaws E) (j : E.A) (P : Pat) (D : Deck) (w : Code) (i : ℕ) :
    (interpret C j (augment P D w)).1 i =
      if i ≤ P.length+1 then (interpret C j D).1 i
      else E.act (eval C j w) ((interpret C j D).1 (i-1)) := by
  simp only [interpret,augment,Function.comp_apply]
  split <;> simp only [pin_app]

theorem Realized.auxiliary (h : Realized C j P D) {a : ℕ} (le : a ≤ P.length) (w : Code)
    (c : E.crit (eval C j w) = (interpret C j D).1 a)
    (join : E.act (eval C j w) ((interpret C j D).1 a) = (interpret C j D).1 (P.length+1)) :
    Realized C j (P ++ [expansionTag a P.length]) (augment P D w) := by
  let θ := (interpret C j D).1
  let ψ := (interpret C j (augment P D w)).1
  let b := eval C j w
  have keep (i) (l : i ≤ P.length+1) : ψ i = θ i := by
    rw [show ψ i = _ from augment_eq C j P D w i,if_pos l]
  have next : ψ (P.length+2) = E.act b (θ (P.length+1)) := by
    rw [show ψ _ = _ from augment_eq C j P D w (P.length+2),if_neg (by omega)]
    rfl
  have step : θ (P.length+1) < E.act b (θ (P.length+1)) :=
    lt_of_eq_of_lt join.symm (E.act_strictMono b (h.mono (by omega : a < P.length+1)))
  have mono : StrictMono ψ := by
    apply strictMono_nat_of_lt_succ
    intro i
    rcases lt_trichotomy i (P.length+1) with l|l|l
    · rw [keep _ l.le,keep _ l]
      exact h.mono (Nat.lt_succ_self i)
    · rw [l,keep _ le_rfl,next]
      exact step
    · simp only [ψ,augment_eq,if_neg l.not_ge,if_neg (by omega : ¬i+1 ≤ P.length+1)]
      exact E.act_strictMono _ (h.mono (by omega))
  have row : RowActs E b ((expansionTag a P.length).1.map ψ) 1 := by
    simp only [expansionTag,List.map_cons,List.map_nil,keep a (by omega),keep _ le_rfl,next]
    refine ⟨⟨by simp,c⟩,?_⟩
    intro i hi
    have l : i < 2 := by simp at hi; omega
    interval_cases i
    · exact join
    · rfl
  refine ⟨valid_snoc h.valid (expansionTag_at le),mono,?_⟩
  have e : (interpret C j (augment P D w)).2 = (interpret C j D).2 ++ [b] := by
    simp only [interpret,augment,List.map_append,List.map_cons,List.map_nil,b]
  rw [e]
  exact (h.rows.agree (valid_bounded h.valid) keep).append (.cons row .nil)

theorem Realized.round (h : Realized C j P D) {a : ℕ} (le : a ≤ P.length)
    (w : Code) (c : E.crit (eval C j w) = (interpret C j D).1 a)
    (join : E.act (eval C j w) ((interpret C j D).1 a) = (interpret C j D).1 (P.length+1))
    (run : Estep a P = some Q) :
    Realized C j Q (round P D a w) ∧
      (interpret C j (round P D a w)).1 (Q.length+1) =
        E.act (eval C j w) ((interpret C j D).1 (P.length+1)) ∧
      ∀ i ≤ P.length+1, (interpret C j (round P D a w)).1 i = (interpret C j D).1 i := by
  obtain ⟨g,t,l⟩ := (h.auxiliary le w c join).copied (Q:=Q) run
  simp only [List.length_append,List.length_singleton] at t l
  refine ⟨g,t.trans ?_,fun i hi => (l _ hi).trans ?_⟩
  · rw [augment_eq,if_neg (by omega),Nat.add_sub_cancel]
  · rw [augment_eq,if_pos hi]

theorem Realized.expand {a : ℕ} (a3 : 3 ≤ a) (J : Code) (r : ℕ) :
    ∀ {n P Q D}, Realized C j P D → a ≤ P.length →
      E.act (eval C j J) (kappa E j 0) = (interpret C j D).1 a →
      E.act (eval C j J) (kappa E j (n+1)) = (interpret C j D).1 (P.length+1) →
      Eiter a r P = some Q →
      Realized C j Q (expand a J r n P D) ∧
        (interpret C j (expand a J r n P D)).1 (Q.length+1) =
          E.act (eval C j J) (kappa E j (n+r+1)) ∧
        ∀ i ≤ 2, (interpret C j (expand a J r n P D)).1 i = (interpret C j D).1 i := by
  induction r with
  | zero =>
    intro n P Q D h le _ t run
    have e : P = Q := Option.some.inj run
    subst Q
    exact ⟨h,t.symm,fun _ _ => rfl⟩
  | succ r ih =>
    intro n P Q D h le low high run
    obtain ⟨R,go,_,len⟩ := estep_total h.valid (by omega : 0 < a) le
    rw [Eiter,go,Option.bind_some] at run
    let w := Code.app J (lining n)
    obtain ⟨c,x,y⟩ := wit_spec E j n
    have cr : E.crit (eval C j w) = (interpret C j D).1 a := by
      rw [show w = .app J (lining n) from rfl,eval,eval_lining,E.crit_app,c,low]
    have join : E.act (eval C j w) ((interpret C j D).1 a) =
        (interpret C j D).1 (P.length+1) := by
      rw [←low,show w = .app J (lining n) from rfl,eval,eval_lining,E.act_app,x,high]
    obtain ⟨g,t,l⟩ := h.round le w cr join go
    have hi : E.act (eval C j J) (kappa E j (n+1+1)) =
        (interpret C j (RealizeQiTrace.round P D a w)).1 (R.length+1) := by
      rw [t,←high,show w = .app J (lining n) from rfl,eval,eval_lining,E.act_app,y]
    have lo := low.trans (l a (by omega)).symm
    obtain ⟨f,top,same⟩ := ih g (by omega) lo hi run
    rw [RealizeQiTrace.expand,go]
    rw [show n+1+r+1=n+(r+1)+1 by omega] at top
    exact ⟨f,top,fun i h => (same i h).trans (l i (by omega))⟩

theorem Realized.branch (h : Realized C j P D) {m : ℕ}
    (lim : Raw.case P = .limit) (run : Raw.E P (m+1) = some Q)
    (lo : ∀ i ≤ 1, (interpret C j D).1 i = kappa E j i) :
    Realized C j Q (branch P D m) ∧
    (∀ i ≤ 2, (interpret C j (branch P D m)).1 i = (interpret C j D).1 i) ∧
    ∃ J, D.2.getLast? = some J ∧
      (interpret C j (branch P D m)).1 (Q.length+1) = E.act (eval C j J) (kappa E j (m+2)) ∧
      (interpret C j D).1 (P.length+1) = E.act (eval C j J) ((interpret C j D).1 2) := by
  obtain ⟨Y,a,e,a3,aY⟩ := limit_node h.valid lim
  subst P
  obtain ⟨J,hJ⟩ := h.last
  obtain ⟨r,hr,row⟩ := h.rows.last (w:=eval C j J) (by
    simp only [interpret,List.getLast?_map,hJ,Option.map_some])
  have er : r = nodeRow a (Y.length+1) := by simpa using hr.symm
  subst r
  let θ := (interpret C j D).1
  have arow : RowActs E (eval C j J) ([0,1,2,a,Y.length+1,Y.length+2].map θ) 3 := by
    simpa [nodeRow,show a ≠ 0 by omega,Nat.add_assoc] using row
  have x : E.act (eval C j J) (θ 0) = θ a := arow.2 0 (by simp)
  have y : E.act (eval C j J) (θ 1) = θ (Y.length+1) := arow.2 1 (by simp)
  have z : E.act (eval C j J) (θ 2) = θ (Y.length+2) := arow.2 2 (by simp)
  have small : 2 < (Y++[nodeRow a (Y.length+1)]).length := by simp; omega
  have hy := h.truncate small
  rw [List.dropLast_concat] at hy
  have cut : fromEnd (nodeRow a (Y.length+1)).1 3 = a := by
    rw [nodeRow,if_neg (by omega)]
    rfl
  rw [E_concat,cut] at run
  have x' : E.act (eval C j J) (kappa E j 0) = (interpret C j (RealizeQiTrace.truncate D)).1 a := by
    rw [←lo 0 (by decide)]; exact x
  have y' : E.act (eval C j J) (kappa E j (0+1)) =
      (interpret C j (RealizeQiTrace.truncate D)).1 (Y.length+1) := by
    rw [←lo 1 (by decide)]; exact y
  obtain ⟨f,t,l⟩ := Realized.expand a3 J _ hy aY x' y' run
  have eq : RealizeQiTrace.branch (Y++[nodeRow a (Y.length+1)]) D m =
      RealizeQiTrace.expand a J (m+1) 0 Y (RealizeQiTrace.truncate D) := by
    rw [RealizeQiTrace.branch,List.getLast?_concat,hJ,List.dropLast_concat]
    dsimp only
    rw [cut]
  rw [eq]
  rw [Nat.zero_add] at t
  refine ⟨f,l,J,hJ,t,?_⟩
  simp only [List.length_append,List.length_singleton]
  exact z.symm

end LogicUnity.CrossRepo.RealizeQiTrace

#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.auxiliary
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.round
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.expand
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.branch

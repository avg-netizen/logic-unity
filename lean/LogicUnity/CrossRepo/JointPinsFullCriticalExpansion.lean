import LogicUnity.CrossRepo.JointPinsFullCriticalDeck

/-!
# Expansion from a freely specified sequence of auxiliary rows

This generalizes RealizeQiExpansion. The auxiliary points need only be
joined by the chosen words, and need not be the generator's critical orbit.
The conclusion computes the new top before doing the copies.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open AppMixedSuffix RawTransientClosure RawCallOrder RealizeQiTrace
open RealizeQiProcess (rowCode)
open RealizeQiSource
variable {α : Type v} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{v,w} α}
variable {C : ComposeLaws E} {j : E.A} {P Q : Pat} {D : Deck}
  {W : ℕ → Code} {b : ℕ → α}
def build (W : ℕ → Code) (a : ℕ) (J : Code) : ℕ → ℕ → Pat → Deck → Deck
  | 0, _, _, D => D
  | r+1, n, P, D =>
    match Estep a P with
    | none => D
    | some Q => build W a J r (n+1) Q (round P D a (.app J (W n)))

def splitLast (W : ℕ → Code) (P : Pat) (D : Deck) (m : ℕ) :=
  match P.getLast?,D.2.getLast? with
  | some (r,_),some J => build W (fromEnd r 3) J (m+1) 0 P.dropLast (RealizeQiTrace.truncate D)
  | _,_ => D


/-- The auxiliary words may be chosen independently as long as each
three-entry row is passed on to the next round. -/
def Ready (C : ComposeLaws E) (j : E.A) (W : ℕ → Code) (b : ℕ → α) :=
  ∀ n, E.crit (eval C j (W n)) = b 0 ∧
    E.act (eval C j (W n)) (b 0) = b (n+1) ∧
    E.act (eval C j (W n)) (b (n+1)) = b (n+1+1)

theorem build_ok (s : Ready C j W b) {a : ℕ} (a3 : 3 ≤ a) (J : Code) (r : ℕ) :
    ∀ {n P Q D}, Realized C j P D → a ≤ P.length →
      E.act (eval C j J) (b 0) = (interpret C j D).1 a →
      E.act (eval C j J) (b (n+1)) = (interpret C j D).1 (P.length+1) →
      Eiter a r P = some Q →
      Realized C j Q (build W a J r n P D) ∧
        (interpret C j (build W a J r n P D)).1 (Q.length+1) =
          E.act (eval C j J) (b (n+r+1)) ∧
        ∀ i ≤ 2, (interpret C j (build W a J r n P D)).1 i = (interpret C j D).1 i := by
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
    let w := Code.app J (W n)
    obtain ⟨c,x,y⟩ := s n
    have cr : E.crit (eval C j w) = (interpret C j D).1 a := by
      rw [show w = .app J (W n) from rfl,eval,E.crit_app,c,low]
    have join : E.act (eval C j w) ((interpret C j D).1 a) =
        (interpret C j D).1 (P.length+1) := by
      rw [←low,show w = .app J (W n) from rfl,eval,E.act_app,x,high]
    obtain ⟨g,t,l⟩ := h.round le w cr join go
    have hi : E.act (eval C j J) (b (n+1+1)) =
        (interpret C j (RealizeQiTrace.round P D a w)).1 (R.length+1) := by
      rw [t,←high,show w = .app J (W n) from rfl,eval,E.act_app,y]
    have lo := low.trans (l a (by omega)).symm
    obtain ⟨f,top,same⟩ := ih g (by omega) lo hi run
    rw [build,go]
    rw [show n+1+r+1=n+(r+1)+1 by omega] at top
    exact ⟨f,top,fun i h => (same i h).trans (l i (by omega))⟩

theorem splitLast_ok (s : Ready C j W b) (h : Realized C j P D) {m : ℕ}
    (lim : Raw.case P = .limit) (run : Raw.E P (m+1) = some Q)
    (lo : ∀ i ≤ 1, (interpret C j D).1 i = b i) :
    Realized C j Q (splitLast W P D m) ∧
    (∀ i ≤ 2, (interpret C j (splitLast W P D m)).1 i = (interpret C j D).1 i) ∧
    ∃ J, D.2.getLast? = some J ∧
      (interpret C j (splitLast W P D m)).1 (Q.length+1) = E.act (eval C j J) (b (m+2)) ∧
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
  have x' : E.act (eval C j J) (b 0) = (interpret C j (RealizeQiTrace.truncate D)).1 a := by
    rw [←lo 0 (by decide)]; exact x
  have y' : E.act (eval C j J) (b (0+1)) =
      (interpret C j (RealizeQiTrace.truncate D)).1 (Y.length+1) := by
    rw [←lo 1 (by decide)]; exact y
  obtain ⟨f,t,l⟩ := build_ok s a3 J _ hy aY x' y' run
  have eq : splitLast W (Y++[nodeRow a (Y.length+1)]) D m =
      build W a J (m+1) 0 Y (RealizeQiTrace.truncate D) := by
    rw [splitLast,List.getLast?_concat,hJ,List.dropLast_concat]
    dsimp only
    rw [cut]
  rw [eq]
  rw [Nat.zero_add] at t
  refine ⟨f,l,J,hJ,t,?_⟩
  simp only [List.length_append,List.length_singleton]
  exact z.symm



end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.build_ok
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.splitLast_ok

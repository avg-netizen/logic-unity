import LogicUnity.CrossRepo.RealizeCompletionBackward

/-!
# Reading an initial pure word list from an admitted terminal chart

The chosen initial terms are a subsequence of the terminal solver
output. All intermediate completions run without re-solving.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {C : ComposeLaws E} {j : E.A} {D F G : Deck} {i : ℕ} {ks : List ℕ}
local notation "observe" => RealizeQiTrace.interpret C j

open JointPinsRoom.Full.Critical (load)
variable (s : Step P k) {ws : List LTerm}

def projectAll : Pat → List ℕ → List ℕ → List ℕ
  | _,[],ys => ys
  | P,k::ks,ys =>
    let zs := projectAll (target P k) ks ys
    if requests P k = [] then zs else project P k zs

def preselect : Pat → List ℕ → List LTerm → List LTerm
  | _,[],ws => ws
  | P,k::ks,ws =>
    let vs := preselect (target P k) ks ws
    if requests P k = [] then vs else keepWords P k vs .gen

theorem projectAll_append (P : Pat) (as bs ys : List ℕ) :
    projectAll P (as++bs) ys = projectAll P as (projectAll (endTape P as) bs ys) := by
  induction as generalizing P with
  | nil => rfl
  | cons k as ih =>
    rw [List.cons_append,projectAll,projectAll,ih]
    rfl

include s in
theorem Step.extend_project (a : Admitted (target P k) ys) :
    extend (project P k ys) = extend ys ∘ shift P k := by
  have b := s.fit
  have l := a.length
  have n := s.size
  funext i
  rw [Function.comp_apply]
  by_cases p : i < P.length+2
  · rw [extend_at len_project (by omega),read_project p,
      extend_at l (Nat.le_of_lt_succ (s.shift_lt p))]
  · have e : shift P k i = i+(ask P k).length := if_pos (by omega)
    have t : shift P k (P.length+2-1) = ys.length-1 := by
      rw [shift,bump,if_pos (by omega)]
      omega
    rw [JointPinsRoom.Full.Critical.extend,len_project,if_neg p,
      read_project (by omega),t,JointPinsRoom.Full.Critical.extend,e,if_neg (by omega)]
    omega

include s in
theorem Step.coarsen_load (a : Admitted (target P k) ys) (ws : List LTerm) :
    coarsen P k (load ys ws) = load (project P k ys) (keepWords P k ws .gen) := by
  apply Prod.ext
  · simp only [coarsen,load,s.extend_project a,Function.comp_assoc]
  · simp only [coarsen,load,keepWords,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ws[carry P k i]? <;> rfl

theorem project_admitted (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (endTape P ks) ys) : Admitted P (projectAll P ks ys) := by
  induction ks generalizing P with
  | nil => exact a
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    have g := ih (fullcomp_post v b q).1 t a
    rw [projectAll]
    split
    · rename_i e
      exact (congrArg (fun R => Admitted R (projectAll (target P k) ks ys))
        (empty_step b e).1).mp g
    · rename_i e
      exact (Step.mk v b q e).projected H g

theorem backwards_load (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (endTape P ks) ys) (ws : List LTerm) :
    backwards P ks (load ys ws) = load (projectAll P ks ys) (preselect P ks ws) := by
  induction ks generalizing P with
  | nil => rfl
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    have d := (fullcomp_post v b q).1
    have g := project_admitted H d t a
    rw [backwards,ih d t a,projectAll,preselect,undoStep]
    by_cases e : requests P k = []
    · simp only [if_pos e]
    · simp only [if_neg e]
      exact (Step.mk v b q e).coarsen_load g _

def sourceWords (P : Pat) (ks ys : List ℕ) :=
  preselect P ks (output (endTape P ks) ys)

include H in
theorem preselect_spec (v : Valid P) (l : allowed P ks) (a : Admitted (endTape P ks) ys)
    (C : ComposeLaws E) (j : E.A) :
    let D := load (projectAll P ks ys) (sourceWords P ks ys)
    Realized C j P D ∧
      Agree C j (endTape P ks) (RealizeQiTrace.finish ks P D) (deck (endTape P ks) ys) := by
  have e := backwards_spec v l (loaded C j a)
  rw [deck,backwards_load H v l a] at e
  exact e

theorem terminal (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (endTape P ks) ys) :
    numbers H (RealizeQiTrace.finish ks P (load (projectAll P ks ys) (sourceWords P ks ys))) =
      extend ys := by
  have h := (preselect_spec (H:=H) v l a (ops H) (root H)).2.points
  rw [attained,names] at h
  exact h

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.backwards_load
#print axioms LogicUnity.CrossRepo.RealizeCompletion.preselect_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.terminal

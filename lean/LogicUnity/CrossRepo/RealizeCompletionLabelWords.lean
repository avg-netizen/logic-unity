import LogicUnity.CrossRepo.RealizeCompletionSettledLabels

/-!
# Recover row words by the final coordinate of each row

The row map used to retain old words and the coordinate map used to
project a chart satisfy shift(i+2) = carry(i)+2. Strict increase
identifies the unique retained position by its value.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open JointPinsRoom.Full.Critical (load deck extend loaded)
variable {D F : Deck} {i r : ℕ} {ks js : List ℕ}

namespace Labels

open RawCompletionConfluence (canonical)
open RealizeTapePointwise (read_lt)
variable {ws : List LTerm}

theorem carry_last (P : Pat) (k i : ℕ) : shift P k (i+2) = carry P k i + 2 := by
  unfold shift bump carry
  split <;> split <;> omega

theorem get_keep (q : i < P.length) :
    (keepWords P k ws .gen).getD i .gen = ws.getD (carry P k i) .gen := by
  rw [List.getD_eq_getElem _ _ (q.trans_eq (keep_length P k ws .gen).symm)]
  simp only [keepWords,List.getElem_map,List.getElem_range]

theorem last_word (v : Valid P) (l : allowed P ks) (q : i < P.length)
    (ys : List ℕ) (ws : List LTerm) :
    ∃ j < (endTape P ks).length,
      read (projectAll P ks ys) (i+2) = read ys (j+2) ∧
      (preselect P ks ws).getD i .gen = ws.getD j .gen := by
  induction ks generalizing P i with
  | nil => exact ⟨i,q,rfl,rfl⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,u⟩,l⟩ := l
    have d := (fullcomp_post v b u).1
    rw [projectAll,preselect]
    by_cases e : requests P k = []
    · simp only [if_pos e]
      exact ih d l (q.trans_eq (congrArg List.length (empty_step b e).1.symm))
    have s := Step.mk v b u e
    simp only [if_neg e]
    obtain ⟨j,t,w,c⟩ := ih d l (s.carry_lt q)
    exact ⟨j,t,by rw [read_project (by omega : i+2 < P.length+2),carry_last,w],
      (get_keep q).trans c⟩

theorem same_words (v : Valid P) (l : allowed P ks) (g : allowed P js)
    (a : Admitted (endTape P ks) ys)
    (e : endTape P ks = endTape P js)
    (h : projectAll P ks ys = projectAll P js ys) :
    sourceWords P ks ys = sourceWords P js ys := by
  have b := (sourceWords_shape v l ys).1
  have c := (sourceWords_shape v g ys).1
  apply List.ext_getElem (b.trans c.symm)
  intro i p q
  have t := p.trans_eq b
  obtain ⟨u,s,r,y⟩ := last_word v l t ys (output (endTape P ks) ys)
  obtain ⟨w,d,f,z⟩ := last_word v g t ys (output (endTape P js) ys)
  rw [←e] at d z
  have m := r.symm.trans ((congrArg (fun xs => read xs (i+2)) h).trans f)
  have eq : u = w := by
    rcases lt_trichotomy u w with j|j|j
    · exact ((read_lt a.sorted (show u+2 < w+2 by omega) (by rw [a.length];omega)).ne m).elim
    · exact j
    exact ((read_lt a.sorted (show w+2 < u+2 by omega) (by rw [a.length];omega)).ne m.symm).elim
  rw [←List.getD_eq_getElem _ .gen p,←List.getD_eq_getElem _ .gen q]
  unfold sourceWords
  rw [y,eq,←e]
  exact z.symm

theorem preselect_append (P : Pat) (ks js : List ℕ) (ws : List LTerm) :
    preselect P (ks++js) ws = preselect P ks (preselect (endTape P ks) js ws) := by
  induction ks generalizing P with
  | nil => rfl
  | cons k ks ih =>
    rw [List.cons_append,preselect,preselect,ih]
    rfl

theorem words (H : Leveled) (v : Valid P) (l : allowed P ks) (a : Admitted (canonical P) ys) :
    preselect P ks (sourceWords (endTape P ks) (schedule (endTape P ks)) ys) =
      sourceWords P (schedule P) ys := by
  let js := schedule (endTape P ks)
  have g := (allowed_append P ks js).mpr ⟨l,schedule_allowed (allowed_valid v l)⟩
  have e : endTape P (schedule P) = endTape P (ks++js) := by
    rw [end_append]
    exact stable v l
  have h : projectAll P (schedule P) ys = projectAll P (ks++js) ys := by
    rw [projectAll_append]
    exact (restrict_view H v l a).symm
  rewrite [same_words v (schedule_allowed v) g a e h,sourceWords,sourceWords,
    preselect_append,end_append]
  rfl

end Labels
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.words

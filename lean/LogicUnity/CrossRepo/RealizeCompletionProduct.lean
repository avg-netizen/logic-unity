import LogicUnity.CrossRepo.RealizeCompletionComparison

/-!
# Arbitrarily prescribed feasible replies are simultaneous

At a fixed admitted chart, each active row can be answered
independently by a pure word. In particular every realized deck
over a minimal chart has a pointwise smaller or equal prepared deck.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)


open JointPinsRoom.Full.Critical (load)
variable {D F : Deck} {i : ℕ} {ks : List ℕ}

def Fits (H : Leveled) (P : Pat) (xs : List ℕ) (f : ℕ → List ℕ) :=
  ∀ k (s : Step P k), s.Feasible H xs (f k)

def prescribe (P : Pat) (xs : List ℕ) (f : ℕ → List ℕ) (k : ℕ) :=
  if suitable (P.getD k ([],0)).1 = true ∧ requests P k ≠ [] then
    (tryReply P k xs (f k)).getD .gen
  else choice P k xs

def wordsFor (P : Pat) (xs : List ℕ) (f : ℕ → List ℕ) :=
  (List.range P.length).map (prescribe P xs f)

variable {f : ℕ → List ℕ}

theorem Step.prescribe_acts (s : Step P k) (a : Admitted P xs) (h : Fits H P xs f) :
    let w := term (initial H) (root H) (prescribe P xs f k)
    RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2 ∧
      ((ask P k).map (read xs)).map ((initial H).act w) = f k := by
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp ((s.try_iff H a (h k s).len).mpr (h k s))
  rw [prescribe,List.getD_eq_getElem _ _ s.fit,if_pos ⟨s.suit,s.active⟩,e,Option.getD_some]
  exact s.final_witness a.length (h k s).len (tested_word H e)

theorem prescribe_row (a : Admitted P xs) (h : Fits H P xs f) (t : k < P.length) :
    RowActs (initial H) (term (initial H) (root H) (prescribe P xs f k))
      (P[k].1.map (read xs)) P[k].2 := by
  by_cases g : suitable P[k].1 = true ∧ requests P k ≠ []
  · exact ((Step.mk a.valid t g.1 g.2).prescribe_acts a h).1
  rw [prescribe,List.getD_eq_getElem _ _ t,if_neg g]
  exact tested_word H (choice_at a t)

theorem prescribe_tracks (a : Admitted P xs) (h : Fits H P xs f) :
    Tracks H P (load xs (wordsFor P xs f)) xs := by
  refine ⟨a,⟨a.valid,?_,?_⟩,load_values _ _ _⟩
  · rw [attained,load_values]
    exact extend_strict a
  · have r : Rows (initial H) (read xs) P
        ((wordsFor P xs f).map (term (initial H) (root H))) := by
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp [wordsFor],?_⟩
      intro k t d
      change RowActs (initial H) ((wordsFor P xs f).map (term (initial H) (root H)))[k]
        (P[k].1.map (read xs)) P[k].2
      simp only [wordsFor,List.getElem_map,List.getElem_range]
      exact prescribe_row a h t
    rw [attained,load_values,read_load]
    exact r.agree (valid_bounded a.valid) (fun _ b => extend_at a.length b)

theorem Step.prescribed (s : Step P k) (a : Admitted P xs) (h : Fits H P xs f) :
    response H P k (load xs (wordsFor P xs f)) xs = f k := by
  have d : (load xs (wordsFor P xs f)).2.getD k .gen =
      RealizeQiComparison.pure (prescribe P xs f k) := by
    have b := s.fit.trans_eq (prescribe_tracks a h).real.length.symm
    rw [List.getD_eq_getElem _ _ b]
    simp only [load,wordsFor,List.getElem_map,List.getElem_range]
  rw [response,d,build,eval_pure]
  exact (s.prescribe_acts a h).2

theorem simultaneous (a : Admitted P xs) :
    Fits H P xs f ↔ ∃ ws : List LTerm, ws.length = P.length ∧ Tracks H P (load xs ws) xs ∧
      ∀ k, Step P k → response H P k (load xs ws) xs = f k := by
  refine ⟨fun h => ⟨_,by simp [wordsFor],prescribe_tracks a h,fun _ s => s.prescribed a h⟩,?_⟩
  rintro ⟨ws,_,t,d⟩ i s
  rw [←d i s]
  exact t.reply s

theorem Tracks.improve_all (t : Tracks H P D xs) (m : xs ∈ front H P) :
    ∃ ws : List LTerm, ws.length = P.length ∧ Prepared H P (load xs ws) xs ∧
      Compared H P (load xs ws) D xs xs := by
  let f := fun k => improve P k xs (response H P k D xs)
  have u (k : ℕ) (s : Step P k) : s.MinReply H xs (f k) ∧ f k ⊑ response H P k D xs :=
    s.improved t.chart (t.reply s)
  obtain ⟨ws,l,b,d⟩ := (simultaneous (H:=H) (f:=f) t.chart).mp (fun i p => (u i p).1.1)
  refine ⟨ws,l,⟨(exact_front H).mp m,b.real,b.names,?_⟩,⟨b,t,reflexive _,?_⟩⟩
  · intro i s
    rw [d i s]
    exact (u i s).1
  · intro i s
    rw [d i s]
    exact (u i s).2

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.simultaneous
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Tracks.improve_all

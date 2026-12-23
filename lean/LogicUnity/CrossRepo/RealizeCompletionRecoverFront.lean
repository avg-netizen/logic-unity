import LogicUnity.CrossRepo.RealizeCompletionSettledLabels

/-!
# Recover the front at any intermediate tape from the same label list

Given the list, read by projection and filter by pairwise comparison.
No word solver, bound on a chart or renormalization of the word list
appears in this second part.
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
open RoadmapFront (below)

theorem valid_label (m : ys ∈ labels H P) : Admitted (canonical P) ys :=
  ((exact_front H).mp (mem_labels.mp m)).1

theorem view_valid (v : Valid P) (m : ys ∈ labels H P) : Admitted P (view P ys) :=
  (realizes H v (valid_label m)).1.chart

theorem covers (m : xs ∈ front H P) : ∃ ys ∈ labels H P, view P ys = xs := by
  obtain ⟨ys,g,e⟩ := extend_front m (schedule_allowed ((exact_front H).mp m).1.valid)
  exact ⟨ys,mem_labels.mpr g,e⟩

theorem view_iff (v : Valid P) :
    (∃ ys ∈ labels H P, view P ys = xs) ↔ ∃ ks, allowed P ks ∧ occurs H P ks xs := by
  simp only [mem_labels,view]
  exact sweep_union H v

def views (P : Pat) (L : List (List ℕ)) := (L.map (view P)).dedup

def recover (P : Pat) (L : List (List ℕ)) : List (List ℕ) :=
  let U := views P L
  U.filter (fun xs => decide (∀ ys ∈ U, below ys xs → ys = xs))

theorem in_views : xs ∈ views P (labels H P) ↔ ∃ ys ∈ labels H P, view P ys = xs := by
  rw [views,List.mem_dedup,List.mem_map]

theorem admitted_view (v : Valid P) (h : xs ∈ views P (labels H P)) : Admitted P xs := by
  obtain ⟨ys,m,rfl⟩ := in_views.mp h
  exact view_valid v m

theorem exact (H : Leveled) (v : Valid P) :
    xs ∈ recover P (labels H P) ↔ xs ∈ front H P := by
  rw [recover,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨ys,m,u⟩ := front_below H (admitted_view v h)
    have w := e ys (in_views.mpr (covers m))
      (fun i b => (pointwise_iff u.length_eq).mp u _ (List.mem_range.mp b))
    rwa [←w]
  intro m
  refine ⟨in_views.mpr (covers m),?_⟩
  intro ys y d
  have a := admitted_view v y
  have b := (exact_front H).mp m
  exact b.2 _ a ((pointwise_iff (a.length.trans b.1.length.symm)).mpr
    fun i l => d i (List.mem_range.mpr l))

theorem all_histories (H : Leveled) (v : Valid P) (l : allowed P ks) :
    xs ∈ recover (endTape P ks) (labels H P) ↔ xs ∈ front H (endTape P ks) := by
  rw [invariant H v l]
  exact exact H (allowed_valid v l)

theorem covers_with_words (v : Valid P) (l : allowed P ks) (m : xs ∈ front H (endTape P ks)) :
    ∃ ys ∈ labels H P, Tracks H P (realize P ys) (view P ys) ∧
      result H P (realize P ys) ks = xs := by
  obtain ⟨ys,y,rfl⟩ := covers m
  rw [←invariant H v l] at y
  exact ⟨ys,y,(realizes H v (valid_label y)).1,replay H v l (valid_label y)⟩

theorem nodup (P : Pat) (L : List (List ℕ)) : (recover P L).Nodup :=
  (List.nodup_dedup _).filter _

end Labels
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.all_histories
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.covers_with_words

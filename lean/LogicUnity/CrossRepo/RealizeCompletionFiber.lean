import LogicUnity.CrossRepo.RealizeCompletionCoordinates

/-!
# Exactly the lifts of an admitted chart

At a fixed input, a list can be inserted precisely when the old
row has one witness sending the full request list to it. This is
an equality of sets of lifts, with no minimality assumption.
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
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {θ : ℕ → α} {ws : List E.A} {us : List ℕ}

theorem support_of_rows (r : Rows E θ P ws) : Supported E P θ := by
  intro t m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have l := hi.trans_eq r.length_eq
  exact ⟨ws[i],r.get hi l⟩

theorem replace_one (r : Rows E θ P ws) (t : k < P.length) {w : E.A}
    (a : RowActs E w (P[k].1.map θ) P[k].2) :
    Rows E θ P (ws.set k w) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by rw [List.length_set]; exact r.length_eq,?_⟩
  intro i hi li
  have l := hi.trans_eq r.length_eq
  change RowActs E (ws.set k w)[i] (P[i].1.map θ) P[i].2
  rw [List.getElem_set]
  split
  · subst i; exact a
  · exact r.get hi l

noncomputable def wordsAt (H : Leveled) (P : Pat) (xs : List ℕ) :=
  (RealizeQiTrace.interpret (ops H) (root H) (deck P xs)).2

theorem names (H : Leveled) (P : Pat) (xs : List ℕ) :
    (RealizeQiTrace.interpret (ops H) (root H) (deck P xs)).1 = extend xs := by
  rw [deck,read_load]
  exact funext fun _ => initial_gamma H _

theorem loaded_rows (H : Leveled) (a : Admitted P xs) :
    Rows (initial H) (extend xs) P (wordsAt H P xs) := by
  have e := (loaded (ops H) (root H) a).rows
  rw [names] at e
  exact e

theorem extend_at (l : xs.length = P.length+2) {i : ℕ} (b : i ≤ P.length+1) :
    extend xs i = read xs i := if_pos (by omega : i < xs.length)

variable (s : Step P k)

def Step.Feasible (H : Leveled) (xs us : List ℕ) :=
  ∃ w : (initial H).A,
    RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2 ∧
    ((ask P k).map (read xs)).map ((initial H).act w) = us

theorem Step.Feasible.len (h : s.Feasible H xs us) : us.length = (ask P k).length := by
  obtain ⟨w,_,rfl⟩ := h
  simp

include s in
theorem Step.request_lt {x : ℕ} (u : x ∈ ask P k) : x ≤ P.length+1 := by
  have t := s.fit
  have a := (s.gap.2 _ u).2
  have b := (gap_bounds (s.valid.rows k t) s.suit).2.1
  omega

theorem Step.adjust {θ ψ : ℕ → ℕ}
    (h : ∀ i ≤ P.length+1, θ i = ψ i) :
    (P[k]'s.fit).1.map θ = (P[k]'s.fit).1.map ψ ∧ (ask P k).map θ = (ask P k).map ψ :=
  ⟨List.map_congr_left fun _ hx => h _ (valid_bounded s.valid _ (List.getElem_mem s.fit) _ hx),
   List.map_congr_left fun _ hx => h _ (s.request_lt hx)⟩

theorem Step.observed (H : Leveled) (a : Admitted (target P k) ys) :
    s.Feasible H (project P k ys) (replies P k ys) := by
  have q := ((supported_iff H).mp a).2.2.2
  obtain ⟨w,b,c⟩ := (s.pull q).2
  have e : ∀ i ≤ P.length+1, read (project P k ys) i = (read ys ∘ shift P k) i :=
    fun _ h => read_project (Nat.lt_succ_of_le h)
  refine ⟨w,?_,?_⟩
  · rw [(s.adjust e).1]
    exact b
  · rw [(s.adjust e).2]
    exact c

include s in
theorem Step.sample_splice (l : xs.length = P.length+2)
    (u : us.length = (ask P k).length) :
    sample ((target P k).length+2) (compPts (extend xs) (k+1) (ask P k).length us) =
      splice P k xs us := by
  apply ext_read (by simp [sample])
  intro i hi
  simp only [sample,List.length_map,List.length_range] at hi
  rw [splice,read_sample hi,read_sample hi]
  rcases s.all_slots hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · rw [shift,compPts_bump,compPts_bump,extend_at l (by omega)]
  · rw [compPts_mid u (by omega) (by omega),compPts_mid u (by omega) (by omega)]

include s in
theorem Step.data {w : E.A} (hw : ws[k]? = some w) :
    (compData E.act θ ws (k+1) (requests P k)).1 =
      compPts θ (k+1) (ask P k).length (((ask P k).map θ).map (E.act w)) := by
  have nz := s.nz
  unfold ask at nz
  simp only [compData,if_neg nz,Nat.add_sub_cancel,hw,ask]

theorem Step.lift (a : Admitted P xs) (f : s.Feasible H xs us) :
    Admitted (target P k) (splice P k xs us) := by
  have u := f.len
  obtain ⟨w,act,im⟩ := f
  have r := loaded_rows H a
  obtain ⟨e,d⟩ := s.adjust (θ:=extend xs) (ψ:=read xs) (fun _ h => extend_at a.length h)
  rw [←e] at act
  rw [←d] at im
  have update := replace_one r s.fit act
  have hit : ((wordsAt H P xs).set k w)[k]? = some w := by
    have b := s.fit.trans_eq r.length_eq
    rw [List.getElem?_eq_getElem (by simpa using b),List.getElem_set,if_pos rfl]
  have t := s.fit
  obtain ⟨m,v,u',_⟩ := realize_comp_exact s.valid update (extend_strict a)
    (i:=k+1) (by omega) (by omega) (r:=P[k]) (by simp) s.suit (requests P k) s.gap.1 s.gap.2
  rw [s.data hit,im] at m u'
  rw [←s.eq_comp] at v u'
  rw [←s.sample_splice a.length u]
  exact sampled v (fun _ _ lt _ => m lt) (support_of_rows u')

theorem Step.fiber (H : Leveled) (l : xs.length = P.length+2)
    (u : us.length = (ask P k).length) :
    Admitted (target P k) (splice P k xs us) ↔ Admitted P xs ∧ s.Feasible H xs us := by
  constructor
  · intro a
    have b := s.projected H a
    have g := s.observed H a
    rw [s.project_splice l] at b g
    rw [s.replies_splice _ u] at g
    exact ⟨b,g⟩
  · rintro ⟨a,f⟩
    exact s.lift a f

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.observed
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.lift
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.fiber

import LogicUnity.CrossRepo.RealizeCompletionRaisedRigidity

/-!
# Keeping the same requests while varying the last point

Use just the initial part of the wider dyadic construction. The
predecessor calculation depends on this part alone.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace Raised
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}


open RealizeTapePointwise (Scale minimum_position zero_gap geometric_iff)
open DyadicRows (Band scaling addr entries entries_read entries_zero last_entries
  initialRows prefix_size Picks prev index row tape)
open ReverseExample (stretch)
variable {f g : (initial H).A}

def chart (q d n : ℕ) := entries (index q d) ++ [2^(q+n)]

theorem Frame.qbig (h : Frame q d) : 2 ≤ q := by have := h.room;have := h.wide;omega
theorem Frame.ibig (h : Frame q d) : 2 ≤ index q d := by unfold index;have := h.room;omega

theorem Frame.pre (h : Frame q d) (L : List ℕ) :
    Admitted (initialRows q (prev L) (d+1)) (entries (index q d)) := by
  obtain ⟨b,e,t⟩ := h.half
  exact e.admitted _ (Nat.succ_le_succ t)

theorem Frame.pre_size (h : Frame q d) (F : ℕ → ℕ) :
    (initialRows q F (d+1)).length = index q d := prefix_size h.qbig F _

theorem Frame.size (h : Frame q d) (L : List ℕ) :
    (tape q d L).length = index q d+1 := by
  rw [tape,List.length_append,h.pre_size];rfl

theorem Frame.row_at (h : Frame q d) (v : index q d < (tape q d L).length) :
    (tape q d L)[index q d] = row q d := by
  unfold tape
  rw [List.getElem_append_right (h.pre_size _).le]
  simp only [h.pre_size,Nat.sub_self,List.getElem_cons_zero]

theorem Frame.terminal (h : Frame q d) : RowAt (index q d+1) (row q d) := by
  refine ⟨?_,(by decide : 3 ≤ 5),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 5 2)⟩
  change List.Pairwise (· < ·) [q+1,q+2,addr q d,index q d+1,index q d+2]
  have := h.room
  simp [addr,index];omega

theorem Frame.values_size (h : Frame q d) :
    (entries (index q d)).length = index q d+2 :=
  (h.pre []).length.trans (by rw [h.pre_size])

theorem Frame.get (h : Frame q d) (n : ℕ) (b : i ≤ index q d) :
    read (chart q d n) (i+1) = 2^i :=
  (read_attach (by rw [h.values_size];omega) _).trans (entries_read h.ibig b)

theorem Frame.endpt (h : Frame q d) (n : ℕ) :
    read (chart q d n) (index q d+2) = 2^(q+n) := by
  rw [←h.values_size,chart,read_end]

theorem Frame.mapped (h : Frame q d) (n : ℕ) :
    (row q d).1.map (read (chart q d n)) = pins q d n := by
  simp only [row,List.map_cons,List.map_nil,h.endpt,h.get n (show q ≤ index q d by unfold index;omega),
    h.get n (show q+1 ≤ index q d by unfold index;omega),show addr q d = q+d+1 from rfl,
    h.get n (show q+d ≤ index q d by unfold index;omega),h.get n le_rfl]
  rfl

theorem Frame.admitted (h : Frame q d) (H : Leveled) (L : List ℕ) (u : d+d ≤ n) :
    Admitted (tape q d L) (chart q d n) := by
  have l := h.room
  refine admitted_snoc (h.pre L) (by rw [h.pre_size];exact h.terminal)
    (by rw [last_entries h.ibig];exact pow_lt (by unfold index;omega)) ?_
  change (test (chart q d n) (row q d)).isSome = true
  obtain ⟨f,c,_⟩ := h.supply H u
  refine (allowed_change H (θ:=read (chart q d n)) _).mpr ⟨f,?_⟩
  rw [h.mapped]
  exact c

theorem rows_prefix (l : m ≤ n) (q : ℕ) (F : ℕ → ℕ) :
    initialRows q F m <+: initialRows q F n := by
  induction n,l using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ _ _ ih => exact ih.trans (List.prefix_append ..)

theorem Frame.request (h : Frame q d) (p : Picks d L) :
    requests (tape q d L) (index q d) = L.map (addr q) := by
  have t : index q d < (tape q d L).length := by rw [h.size];omega
  rw [requests,List.getD_eq_getElem _ _ t,h.row_at]
  change inserted (tape q d L) (q+2) (addr q d) = _
  have a := (h.pre L).valid
  have v : addr q d ≤ (initialRows q (prev L) (d+1)).length := (h.pre_size _).ge
  obtain ⟨b,w,u⟩ := h.half
  have e := w.chain p h.room u (show d ≤ addr q d by unfold addr;omega)
    (F:=prev L) (fun _ _ => rfl)
  rw [tape,←inserted_prefix a (List.prefix_append ..) v,
    inserted_prefix a (rows_prefix (Nat.succ_le_succ u) _ _) v,inserted,e]
  simp

theorem Frame.active (h : Frame q d) (p : Picks d L) (w : L ≠ []) :
    Step (tape q d L) (index q d) := by
  have v : Valid (tape q d L) := valid_snoc (h.pre L).valid (by rw [h.pre_size];exact h.terminal)
  refine ⟨v,by rw [h.size];omega,?_,?_⟩
  · rw [h.row_at];simp [row,suitable]
  rw [h.request p];simpa using w

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Frame.active
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Frame.admitted

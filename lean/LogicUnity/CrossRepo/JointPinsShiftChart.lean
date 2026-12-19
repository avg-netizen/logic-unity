import LogicUnity.CrossRepo.JointPinsStrideInterpolation
import LogicUnity.CrossRepo.JointPinsQiCertificateCut

/-!
# Recovering moving rows from a single large Qi chart

First pass to all shifted sublists in a finite chart. One positive
Qi placement preserves these simultaneously. The representation
of a row as a shifted list is unique on the displayed support.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


theorem read_shift {l : ℕ} (h : JointPins.Act ((List.range (n+l+1)).map x) l) :
    E n x (fun i => x (i+l)) := by
  obtain ⟨_,k,w,r,e⟩ := h
  have eq : n = k := by simpa using congrArg List.length r
  subst k
  have t (i : ℕ) (hi : i < n+l+1) : w i = x i := by
    have v := congrArg (fun z => z[i]?) r
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_range hi] at v
    exact (Option.some.inj v).symm
  exact e.congr (fun i _ => t i (by omega)) (fun i _ => t (i+l) (by omega))

structure ShiftChart (m : ℕ) (x : ℕ → Ω) : Prop where
  inc : ∀ i j, i < j → j ≤ m → x i < x j
  row : ∀ (d l : ℕ) (s : ℕ → ℕ), 0 < l → StrictMono s → s (d+l) ≤ m →
    E d (x ∘ s) (fun i => x (s (i+l)))

theorem ShiftChart.shift {w : Fin (m+1) → Ω} (c : Realizes (FullDemand m) w)
    (e : ∀ i : Fin (m+1), x i = w i) : ShiftChart m x := by
  have u : ∀ i j, i < j → j ≤ m → x i < x j := by
    intro i j r t
    rw [e ⟨i,by omega⟩,e ⟨j,by omega⟩]
    exact c.1 r
  refine ⟨u,?_⟩
  intro d l s p h v
  have b (i) (r : i ≤ d+l) : s i ≤ m := (h.monotone r).trans v
  have g (i) (r : i ≤ d+l) : x (s i) ∈ Set.range w :=
    ⟨⟨s i,Nat.lt_succ_of_le (b i r)⟩,(e _).symm⟩
  apply in_chart c
  · refine ⟨fun i j a t => u _ _ (h a) (b j (by omega)),
      fun i j a t => u _ _ (h (Nat.add_lt_add_right a l)) (b (j+l) (by omega)),?_⟩
    intro i r
    exact (u _ _ (h (Nat.lt_add_of_pos_right p)) (b (i+l) (by omega))).le
  exact fun i r => ⟨g i (by omega),g (i+l) (by omega)⟩

theorem ShiftChart.map (c : ShiftChart m x) (r : ∀ i ≤ m, x i ∈ F)
    (e : Placement (qiTests Ω) a F f) : ShiftChart m (f ∘ x) := by
  refine ⟨fun i j h v => e.mono _ (r i (h.trans_le v).le) _ (r j v) (c.inc i j h v),?_⟩
  intro d l s p t b
  have h (i) (u : i < d+l+1) : s i ≤ m := (t.monotone (Nat.le_of_lt_succ u)).trans b
  have z := e.keep _ l (by
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j h1 h2 ij
      simp only [List.length_range] at h1 h2
      simp only [List.getElem_range]
      exact c.inc _ _ (t ij) (h _ h2))
    (show JointPins.Act ((List.range (d+l+1)).map (x ∘ s)) l from
      ⟨p,d,x ∘ s,rfl,c.row d l s p t b⟩) (by
        intro w m
        obtain ⟨i,v,rfl⟩ := List.mem_map.mp m
        exact r _ (h i (List.mem_range.mp v)))
  rw [List.map_map] at z
  exact read_shift z.2

include u in
theorem charts_below (e : Enough (qiTests Ω) a) (m : ℕ) :
    ∃ x : ℕ → Ω, ShiftChart m x ∧ ∀ i ≤ m, x i < a := by
  obtain ⟨w,c⟩ := u m
  let x (i : ℕ) := w ⟨min i m,by omega⟩
  have v : ShiftChart m x := ShiftChart.shift c (by
    intro i
    unfold x
    exact congrArg w (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))))
  let F := (Finset.range (m+1)).image x
  have l (i) (r : i ≤ m) : x i ∈ F :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le r))
  obtain ⟨f,k⟩ := e F
  exact ⟨_,v.map l k,fun i r => k.bound _ (l i r)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.read_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftChart.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftChart.map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.charts_below

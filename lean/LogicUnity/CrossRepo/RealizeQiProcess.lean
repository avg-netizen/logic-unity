import LogicUnity.CrossRepo.RealizeSeedAnswer
import LogicUnity.CrossRepo.RealizeOrbitLimit

/-!
# An iteration read from each suitable row with a nonempty request

The first bonding map is the word of the selected row. The next critical
point is its roof. At every stage restart at the second iterate of the
current critical point. Both the direct limit maps and transported words
lie in the same algebra. This construction uses the inherited code.
-/

namespace LogicUnity.CrossRepo.RealizeQiProcess

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open LaverFBridge AppRibbonCopy AppMixedSuffix AppSemanticCompletion
open AppDyadicCritical RealizeClosedShifts RealizeDyadicLift RealizeQiSource RealizeQiTrace
open RealizeOrbitSchedule RealizeSeedAnswer ReflectionCompletion
open TriplesMeasureSeeds SubtleOmega CompletionLos

def rowCode (D : Deck) (k : ℕ) := D.2.getD k .gen
def inputs (P : Pat) (k : ℕ) := (requests P k).insertionSort (· ≤ ·)

universe u
variable (H : Leveled) {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

noncomputable def process (D : Deck) (k : ℕ) := roof H (wordAt H (rowCode D k))

theorem speed (D : Deck) (k : ℕ) : (process H D k).Fast :=
  roof_fast H (wordAt H (rowCode D k))

noncomputable def entry (D : Deck) (k : ℕ) := lift U (system H) (wordAt H (rowCode D k))

omit [WellFoundedLT Ω] in
theorem bond_zero (D : Deck) (k : ℕ) :
    (process H D k).bond U 0 = entry H U D k := rfl

omit [WellFoundedLT Ω] in
theorem second (D : Deck) (k : ℕ) :
    seed (M:=U) ((process H D k).point ((process H D k).d 1)) =
    entry H U D k (entry H U D k (seed (M:=U) (slotOf H (rowCode D k)))) := by
  rw [entry,lift_seed,lift_seed]
  rfl

variable {H U} {P : Pat} {D : Deck} {k : ℕ}

local notation "A" => actionSystem H U
local notation "θ" => points H U D

theorem acts (h : Realized (compSystem H U) (gen H) P D) (hk : k < P.length) :
    RowActs A (wordAt H (rowCode D k)) (P[k].1.map θ) P[k].2 := by
  have l : k < D.2.length := by rw [h.length]; exact hk
  have l' : k < (interpret (compSystem H U) (gen H) D).2.length := by
    simp only [interpret,List.length_map,l]
  have r := h.rows.get hk l'
  rw [points_eq] at r
  change RowActs A ((D.2.map (eval (compSystem H U) (gen H)))[k]'l')
    (P[k].1.map θ) P[k].2 at r
  rw [List.getElem_map,word_lift] at r
  rw [rowCode,List.getD_eq_getElem _ _ l]
  exact r

theorem mono (h : Realized (compSystem H U) (gen H) P D) : StrictMono θ := by
  have m := h.mono
  rwa [points_eq] at m

theorem request (h : Realized (compSystem H U) (gen H) P D) (hk : k < P.length)
    (suit : suitable P[k].1 = true) (nz : requests P k ≠ []) :
    ReqAt (P[k].1.map θ) P[k].2 ((inputs P k).map θ) := by
  have row := h.valid.rows k hk
  obtain ⟨sz,l2⟩ := suitable_size row suit
  obtain ⟨_,hi,lo,_⟩ := gap_bounds row suit
  have hi' : gapHi P[k] ≤ P.length := by omega
  have ord : Increasing (inputs P k) ∧
      ∀ i ∈ inputs P k, gapLo P[k] < i ∧ i < gapHi P[k] := by
    rw [inputs,requests,List.getD_eq_getElem _ _ hk]
    exact inserted_sort h.valid hi'
  refine ⟨?_,List.pairwise_map.mpr (ord.1.imp fun l => mono h l),?_⟩
  · intro e
    have := congrArg List.length e
    simp only [inputs,List.length_map,List.length_insertionSort,List.length_nil] at this
    exact nz (List.length_eq_zero_iff.mp this)
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,c⟩ := ord.2 i hi
    rw [←List.map_take,←List.map_drop]
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact mono h ((lo a ha).trans_lt b)
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have d := le_of_mem_drop row.increasing (n:=P[k].2) (by omega) ha
      rw [gapHi,List.getD_eq_getElem _ _ (by omega)] at c
      exact mono h (c.trans_le d)

theorem matches_roof (h : Realized (compSystem H U) (gen H) P D) (hk : k < P.length)
    (suit : suitable P[k].1 = true) :
    seed (M:=U) ((process H D k).point ((process H D k).d 1)) = θ (k+2) := by
  have row := h.valid.rows k hk
  obtain ⟨sz,l2⟩ := suitable_size row suit
  have r := acts h hk
  have len : (P[k].1.map θ).length = 2*P[k].2+1 := by rw [List.length_map]; exact sz
  have im := image_last r len (by omega)
  obtain ⟨⟨nz,e⟩,_⟩ := r
  rw [←e,List.getElem_map] at im
  have eq : P[k].1[2*P[k].2]'(by omega) = k+2 := by
    have q := row.next
    rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at q
    simpa only [sz,Nat.add_sub_cancel] using q
  rw [eq] at im
  rw [second]
  exact im.symm

omit [WellFoundedLT Ω] in
theorem seed_list (H : Leveled) (U : NormalMeasure Ω) (D : Deck) (xs : List ℕ) :
    Seeded (xs.map (points H U D)) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,rfl⟩

theorem answer (h : Realized (compSystem H U) (gen H) P D) (hk : k < P.length)
    (suit : suitable P[k].1 = true) (nz : requests P k ≠ []) :
    Answered ((process H D k).bond U 0) (θ (k+2)) (P[k].1.map θ) P[k].2
      ((inputs P k).map θ) := by
  have row := h.valid.rows k hk
  obtain ⟨sz,l2⟩ := suitable_size row suit
  have inc : (P[k].1.map θ).Pairwise (· < ·) := List.pairwise_map.mpr
    (row.increasing.imp fun l => mono h l)
  have fit : Suitable (P[k].1.map θ) P[k].2 := ⟨by rwa [List.length_map],l2⟩
  rw [←matches_roof h hk suit,second,bond_zero]
  exact acted_answer (system H) (a:=wordAt H (rowCode D k)) (acts h hk)
    inc fit (seed_list H U D _) (seed_list H U D _) (request h hk suit nz)

theorem insertion (h : Realized (compSystem H U) (gen H) P D) (hk : k < P.length)
    (nz : requests P k ≠ []) :
    points H U (RealizeQiTrace.complete P D k) =
      compPts θ (k+1) (inputs P k).length
        (((inputs P k).map θ).map ((process H D k).bond U 0)) := by
  have nk : k < D.2.length := by rw [h.length]; exact hk
  have size : ((requests P k).insertionSort (·≤·)).length ≠ 0 := by
    rw [List.length_insertionSort]
    exact fun e => nz (List.length_eq_zero_iff.mp e)
  rw [←points_eq,RealizeQiTrace.complete,fill_eq,points_eq]
  have e : (interpret (compSystem H U) (gen H) D).2[k]? = some (wordAt H (rowCode D k)) := by
    simp only [interpret,List.getElem?_map,List.getElem?_eq_getElem nk,Option.map_some,
      word_lift,rowCode,List.getD_eq_getElem _ _ nk]
    rfl
  simp only [compData,if_neg size,Nat.add_sub_cancel,e]
  rfl

theorem limit_answer (h : Realized (compSystem H U) (gen H) P D) (hk : k < P.length)
    (suit : suitable P[k].1 = true) (nz : requests P k ≠ []) :
    let S := process H D k
    let L := S.leg U (speed H D k) 0
    let j := S.act U (S.promote (speed H D k) 0 S.base)
    Answered j (L (θ (k+2))) ((P[k].1.map θ).map L) P[k].2 (((inputs P k).map θ).map L) := by
  have h' := answer h hk suit nz
  have e := (process H D k).leg_completion U (speed H D k) 0 (process H D k).base
    (θ (k+2)) (P[k].1.map θ) ((inputs P k).map θ) P[k].2
  have out := e.mpr h'
  unfold Answered
  simp only [List.length_map] at out ⊢
  exact out

end LogicUnity.CrossRepo.RealizeQiProcess

#print axioms LogicUnity.CrossRepo.RealizeQiProcess.acts
#print axioms LogicUnity.CrossRepo.RealizeQiProcess.request
#print axioms LogicUnity.CrossRepo.RealizeQiProcess.matches_roof
#print axioms LogicUnity.CrossRepo.RealizeQiProcess.answer
#print axioms LogicUnity.CrossRepo.RealizeQiProcess.insertion
#print axioms LogicUnity.CrossRepo.RealizeQiProcess.limit_answer

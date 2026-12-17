import LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment

namespace LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases (endpoint nth)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
noncomputable section

theorem positive_initial_root_stop (c : IndexChain) (K : KappaNuUpsilon c)
    (nz : c.rows ≠ [[0]]) (root : firstVal c.rows=upsilon (initialSegment c.rows).1) :
    indexOf c=none := by
  obtain ⟨u,U⟩ := K.2.1.2.2.1 root
  have Q : Good ([[u]] : Grid) := U ▸ good_regular c K nz
  let l := (initialSegment c.rows).1
  have e : u=upsilon l := by simpa [firstVal,firstRow,headVal,U,l] using root
  have u0 : u ≠ 0 := Q.pos [u] (by simp) u (by simp)
  have l0 : l ≠ 0 := fun z => u0 (e.trans (z ▸ upsilon_zero))
  have P : tEnd u=u := by rw [e,tEnd_of_principal (epsP₁₉ (upsilon_eps l l0)).1
    (epsP₁₉ (upsilon_eps l l0)).2]
  have stop := singleton_root_stop [] u ⟨l,e.symm.trans P.symm⟩ (unit_le_initial_singleton [] u Q)
  have Stop : ec c=none := nextRows_eq_ec c ▸ (U.symm ▸ stop)
  unfold ec at Stop
  exact Option.map_eq_none_iff.1 Stop

local instance : Std.Refl (fun a b : Segment => segLE b a) := ⟨fun _ => le_rfl⟩

private theorem segmented_append_bound {s : List Segment} {l t : Segment}
    (S : s.Pairwise (fun a b => segLE b a)) (L : s.getLast?=some l) (T : segLE t l) :
    (s++[t]).Pairwise (fun a b => segLE b a) := by
  have n : s≠[] := by intro h; simp [h] at L
  have eq : s.getLast n=l := by rw [List.getLast?_eq_some_getLast n] at L; exact Option.some.inj L
  refine List.pairwise_append.2 ⟨S,by simp,?_⟩
  intro a ha b hb
  rw [List.mem_singleton.1 hb]
  exact T.trans (eq ▸ S.rel_getLast ha)

private theorem assoc_end (c : IndexChain) {i : ℕ} (P : 1 ≤ i) (I : i ≤ c.rows.length) :
    headVal ((rowAt c.rows i).map tEnd)=endpoint c.rows i 1 := by
  have N := c.nonemptyRow _ (List.mem_of_getElem? (row_lookup P I))
  rw [endpoint,nth_head]
  cases r : rowAt c.rows i with
  | nil => exact (N r).elim
  | cons => rfl

theorem kappa_segmented_append (c c' : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) {y : O} (yn : y ≠ 0)
    (step : indexOf c=some (.kappa y)) (shape : c'.rows=c.rows++[[y]]) : Segmented c' := by
  let g := c.rows
  let r := c'.rows
  let v := initialSegment g
  have gc : g.length=c.rows.length := rfl
  have gl : 1 ≤ g.length := List.length_pos_iff.2 c.nonempty
  have sh : r=g++[[y]] := shape
  have vr : initialSegment r=v := by rw [sh]; exact initial_append c.nonempty [[y]]
  have F : firstVal r=firstVal g := by
    rw [sh]
    cases E : g with
    | nil => exact (c.nonempty E).elim
    | cons => rfl
  have raw : headSegments r.tail=headSegments g.tail++[upsilonSeg y] := by
    rw [sh]
    cases e : g with
    | nil => exact (c.nonempty e).elim
    | cons a b => simp [headSegments,headVal]
  have ass : headSegments (assoc r).tail=headSegments (assoc g).tail++[upsilonSeg (tEnd y)] := by
    rw [sh]
    cases e : g with
    | nil => exact (c.nonempty e).elim
    | cons a b => simp [headSegments,headVal,assoc]
  obtain ⟨lo,hi,_,z,hr,ha⟩ := K.2.1
  refine ⟨?_,?_,?_,.inr ?_,?_,?_⟩
  · change upsilon (initialSegment r).1 ≤ firstVal r
    rw [vr,F]; exact lo
  · change firstVal r ≤ upsilon ((initialSegment r).1+1)
    rw [vr,F]; exact hi
  · change firstVal r=upsilon (initialSegment r).1 → _
    rw [vr,F]
    intro E
    have N := positive_initial_root_stop c K nz E
    rw [N] at step
    cases step
  · intro a h b hb
    rw [shape] at h
    rcases List.mem_append.1 h with h | h
    · exact (z.resolve_left nz) a h b hb
    · have E : a=[y] := List.mem_singleton.1 h
      have B : b=y := List.mem_singleton.1 (E ▸ hb)
      exact B.symm ▸ yn
  · change (initialSegment r::headSegments r.tail).Pairwise _
    rw [vr,raw,← List.cons_append]
    by_cases one : g.length=1
    · have e : g.tail=[] := List.length_eq_zero_iff.1 (by simp [one])
      apply segmented_append_bound hr (l := v)
      · change (v::headSegments g.tail).getLast?=some v
        rw [e]; rfl
      · exact (first_kappa_segments c K md nz one step yn).1
    · have tail : g.tail.getLast?=some (rowAt g g.length) := by
        rw [List.getLast?_tail,if_neg one,List.getLast?_eq_getElem?]
        exact row_lookup gl le_rfl
      have ending : (v::headSegments g.tail).getLast?=some (upsilonSeg (nth g g.length 1)) := by
        rw [show v::headSegments g.tail=[v]++headSegments g.tail by rfl,List.getLast?_append]
        rw [headSegments,List.getLast?_map,tail,nth_head]
        rfl
      exact segmented_append_bound hr ending (later_kappa_segments c K md nz (by omega) step yn).1
  · change (initialSegment r::headSegments (assoc r).tail).Pairwise _
    rw [vr,ass,← List.cons_append]
    by_cases one : g.length=1
    · have e : (assoc g).tail=[] := List.length_eq_zero_iff.1 (by simp [one,assoc])
      apply segmented_append_bound ha (l := v)
      · change (v::headSegments (assoc g).tail).getLast?=some v
        rw [e]; rfl
      · exact (first_kappa_segments c K md nz one step yn).2
    · have tail : (assoc g).tail.getLast?=some ((rowAt g g.length).map tEnd) := by
        rw [List.getLast?_tail]
        simp only [assoc,List.length_map,one,if_false,List.getLast?_eq_getElem?]
        rw [List.getElem?_map,row_lookup gl le_rfl]
        rfl
      have ending : (v::headSegments (assoc g).tail).getLast?=some (upsilonSeg (endpoint g g.length 1)) := by
        rw [show v::headSegments (assoc g).tail=[v]++headSegments (assoc g).tail by rfl,List.getLast?_append]
        rw [headSegments,List.getLast?_map,tail]
        change some (upsilonSeg (headVal ((rowAt c.rows g.length).map tEnd)))=_
        rw [assoc_end c gl le_rfl]
      exact segmented_append_bound ha ending (later_kappa_segments c K md nz (by omega) step yn).2

theorem kappa_full_regular (c c' : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) {y : O} (yn : y ≠ 0)
    (step : indexOf c=some (.kappa y)) (shape : c'.rows=c.rows++[[y]]) : KappaNuUpsilon c' := by
  refine ⟨?_,kappa_segmented_append c c' K md nz yn step shape,shape.symm ▸ kappa_regular_extension c K step⟩
  rw [shape]
  intro r h
  rcases List.mem_append.1 h with m | m
  · exact K.1 r m
  · rw [List.mem_singleton.1 m]; simp

end
end LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
open LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
#print axioms positive_initial_root_stop
#print axioms kappa_segmented_append
#print axioms kappa_full_regular

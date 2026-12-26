-- Origin: logic-unity, module LogicUnity.CrossRepo.RelativeEdgeStops; 182 of 289 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.RelativeChartHypBounded
import LogicUnity.CrossRepo.RelativeOrderReductionChart

/-! # RelativeEdgeStops

3 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RelativeEdgeStops:
`wall_of_edge`.
-/

namespace LogicUnity.CrossRepo.RelativeEdgeStops

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O Cover Pull rel1 rel2 rel1_spec rel1_le rel2_le rel2_le_rel1 rel1_refl rel1_between)

open DotAnswerCoreWall (rel1_trans)

open RnKappaIndex (Min1 IsLh BoundedReach)

open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero_eq_self_iff_dvd IsRhoClosed IsRhoCovering lemma_2_2_3_f0)

open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_fOp_shift_grid)

open LogicUnity.CrossRepo.RelativeMinShift (rel2_eq_of_min1 min1_shift rel1_zero_eq min1_dvd_of_reach)

open RelativeKappaWallRecurrence

open RelativeRowTwoSkeleton (RelSmallIntervals)

open RelativeRowTwoSmallIntervals (unshift_cover)

open RelativeOrderReductionChart (ridx ridx_has ridx_lt_of_lt_relKappa rel1_relKappa_ridx)

open DotRelativeWitnessedRecurrence (RecData)

open RelativeWallWitness (BoundedExceptions recData_of_bounded)

open RelativeChartHypBounded (exceptional_hasRelKappa exceptional_iff_double_reach exceptional_smallIntervals exceptional_of_later_epsilon)

/-- **No covering of a wall witness lies inside a row-two edge below `K`.** -/
theorem no_cover_in_edge {ρ i j : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ i = i)
    (hb : ∀ η < i, BoundedExceptions ρ η) (ji : j < i)
    (top : ∀ η < i, ρ * (ω : O) ^ η = η → η ≤ j)
    {S : Finset O} (WS : relLh ρ (relKappa ρ j) ∈ S)
    (wit : ∀ g : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g →
      relLh ρ (relKappa ρ j) ≤ g (relLh ρ (relKappa ρ j))) :
    ∀ b, b < relKappa ρ i → ∀ a, a < b → rel2 ρ a b → ∀ g : O → O,
      IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g →
      (∀ s ∈ S, a ≤ g s ∧ g s < b) → False := by
  have p := hρ.pos
  have Hi : HasRelKappa ρ i := exceptional_hasRelKappa hρ fix hb
  have data : ∀ η < i, RecData ρ η := fun η h => recData_of_bounded hρ η (hb η h)
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro bK a ab r2 g G vals
    have Hη : HasRelKappa ρ (ridx ρ a) := ridx_has p a
    have ηi : ridx ρ a < i := ridx_lt_of_lt_relKappa p Hi (ab.trans bK)
    have ra : rel1 ρ (relKappa ρ (ridx ρ a)) a := rel1_relKappa_ridx p a
    have rb : rel1 ρ (relKappa ρ (ridx ρ a)) b := rel1_trans p ra (rel2_le_rel1 r2)
    have M : Min1 (rel1 ρ) (relKappa ρ (ridx ρ a)) := relKappa_min1 Hη
    have κa : relKappa ρ (ridx ρ a) < a := by
      refine lt_of_le_of_ne (rel1_le ra) fun e => ?_
      exact ab.ne (rel2_eq_of_min1 p (e ▸ M) r2)
    have bη : BoundedReach (rel1 ρ) (relKappa ρ (ridx ρ a)) := (data _ ηi).2.1
    by_cases ex : ρ * (ω : O) ^ (ridx ρ a) = ridx ρ a
    · have ηj := top _ ηi ex
      have le1 : b ≤ relLh ρ (relKappa ρ (ridx ρ a)) := (relLh_spec p bη).2 rb
      have le2 : relLh ρ (relKappa ρ (ridx ρ a)) ≤ relLh ρ (relKappa ρ j) := by
        rcases ηj.lt_or_eq with lt | e
        · exact (relLh_strictMono_kappa p (data j ji).1 (data j ji).2.1 lt).le
        · rw [e]
      exact ((wit g G).trans_lt (vals _ WS).2).not_ge (le1.trans le2)
    · have η0 : 0 < ridx ρ a := by
        rcases eq_zero_or_pos (ridx ρ a) with z | pos
        · exfalso
          rw [z, relKappa_zero] at rb
          have b0 : b = 0 := rel1_zero_eq p rb
          rw [b0] at ab
          exact not_lt_zero ab
        · exact pos
      set κ := relKappa ρ (ridx ρ a) with hκ
      have nd : ¬ rel1 ρ κ (κ + κ) := fun dd =>
        ex ((exceptional_iff_double_reach hρ η0 (hb _ ηi)).1 dd)
      have blt : b < κ + κ := by
        by_contra ge
        exact nd (rel1_between le_self_add (not_lt.1 ge) rb)
      have D : ρ ∣ κ := min1_dvd_of_reach p (κa.trans ab) rb
      have ea : κ + (a - κ) = a := Ordinal.add_sub_cancel_of_le κa.le
      have eb : κ + (b - κ) = b := Ordinal.add_sub_cancel_of_le (κa.le.trans ab.le)
      have a0 : 0 < a - κ := by
        rcases eq_zero_or_pos (a - κ) with z | pos
        · rw [z, add_zero] at ea
          exact absurd ea κa.ne
        · exact pos
      have Sh := min1_shift p D M (b - κ) (a - κ) a0
      rw [ea, eb] at Sh
      have r2' : rel2 ρ (a - κ) (b - κ) := Sh.2.1 r2
      have ab' : a - κ < b - κ := (add_lt_add_iff_left κ).1 (by rw [ea, eb]; exact ab)
      have blt' : b - κ < κ := (add_lt_add_iff_left κ).1 (by rw [eb]; exact blt)
      have bb : b - κ < b := blt'.trans (κa.trans ab)
      have C : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) (fun s => g s - κ) :=
        unshift_cover p D (c := b - κ) (fun x y x0 _ _ => min1_shift p D M y x x0) G
          (fun s hs => κa.trans_le (vals s (Finset.mem_coe.1 hs)).1)
          (fun s hs => by rw [eb]; exact (vals s (Finset.mem_coe.1 hs)).2.le)
      refine ih (b - κ) bb (bb.trans bK) (a - κ) ab' r2' _ C fun s hs => ⟨?_, ?_⟩
      · show a - κ ≤ g s - κ
        refine (add_le_add_iff_left κ).1 ?_
        rw [ea, Ordinal.add_sub_cancel_of_le (κa.le.trans (vals s hs).1)]
        exact (vals s hs).1
      · show g s - κ < b - κ
        refine (add_lt_add_iff_left κ).1 ?_
        rw [eb, Ordinal.add_sub_cancel_of_le (κa.le.trans (vals s hs).1)]
        exact (vals s hs).2

/-- **A row-two edge across one cell ends the component.**  `i` is exceptional, `K = κ_i`, some
`j < i` bounds the exceptional indices below `i`, and `ν` is a multiple of `K` with `K ≤₁ ν + K`
and `ν ≤₂ ν + K`.  Then `K` does not reach `ν + K + 1`. -/
theorem edge_stops {ρ i j ν : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ i = i)
    (hb : ∀ η < i, BoundedExceptions ρ η) (ji : j < i)
    (top : ∀ η < i, ρ * (ω : O) ^ η = η → η ≤ j)
    (Kν : relKappa ρ i ∣ ν) (hν : relKappa ρ i ≤ ν)
    (edge : rel2 ρ ν (ν + relKappa ρ i)) :
    ¬ rel1 ρ (relKappa ρ i) (ν + relKappa ρ i + 1) := by
  intro r
  have p := hρ.pos
  have Hi : HasRelKappa ρ i := exceptional_hasRelKappa hρ fix hb
  have T : RelSmallIntervals ρ (relKappa ρ i) := exceptional_smallIntervals hρ fix hb
  have D : ρ ∣ relKappa ρ i := (relKappa_dvd_iff hρ i Hi).2 ⟨(ω : O) ^ i, fix.symm⟩
  obtain ⟨S, Scl, WS, Sle, wit⟩ := (recData_of_bounded hρ j (hb j ji)).2.2.1
  have WK : relLh ρ (relKappa ρ j) < relKappa ρ i := relLh_lt_relKappa_of_lt p Hi ji
  set K := relKappa ρ i with hK
  have Dν : ρ ∣ ν := D.trans Kν
  have K0 : 0 < K := by
    rcases eq_zero_or_pos K with z | pos
    · rw [z] at WK
      exact absurd WK not_lt_zero
    · exact pos
  have sK : ∀ s ∈ S, s < K := fun s hs => (Sle s hs).trans_lt WK
  let Q : Finset O := insert ν (insert (ν + K) (S.image (fun s => ν + s)))
  have mν : ν ∈ Q := Finset.mem_insert_self _ _
  have mT : ν + K ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ms : ∀ s ∈ S, ν + s ∈ Q := fun s hs =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
  have Qcl : IsRhoClosed ρ (↑((∅ : Finset O) ∪ Q) : Set O) := by
    rw [Finset.empty_union]
    refine (lemma_2_2_3_f0 p).2 fun x hx => ?_
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with e | hx
    · rw [e, (fOp_zero_eq_self_iff_dvd p).2 Dν]
      exact Finset.mem_coe.2 mν
    rcases Finset.mem_insert.1 hx with e | hx
    · rw [e, (fOp_zero_eq_self_iff_dvd p).2 (dvd_add Dν D)]
      exact Finset.mem_coe.2 mT
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      rw [relative_fOp_shift_grid p Dν]
      exact Finset.mem_coe.2
        (ms _ (Finset.mem_coe.1 ((lemma_2_2_3_f0 p).1 Scl s (Finset.mem_coe.2 hs))))
  obtain ⟨h, ⟨Hc, -⟩, -, hlt, -⟩ := (rel1_spec.1 r).2 ∅ Q (by simp)
    (fun y hy => by
      rcases Finset.mem_insert.1 hy with e | hy
      · rw [e]
        exact ⟨hν, lt_of_le_of_lt le_self_add (lt_add_one _)⟩
      rcases Finset.mem_insert.1 hy with e | hy
      · rw [e]
        exact ⟨hν.trans le_self_add, lt_add_one _⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨hν.trans le_self_add,
          ((add_lt_add_iff_left ν).2 (sK s hs)).trans (lt_add_one _)⟩) Qcl
  rw [Finset.empty_union] at Hc
  have mono := Hc.2.1.1
  have ab : h ν < h (ν + K) :=
    mono (Finset.mem_coe.2 mν) (Finset.mem_coe.2 mT) ((lt_add_iff_pos_right ν).2 K0)
  have r2 : rel2 ρ (h ν) (h (ν + K)) :=
    (Hc.2.2 ν (Finset.mem_coe.2 mν) (ν + K) (Finset.mem_coe.2 mT)).2 edge
  have bK : h (ν + K) < K := hlt _ mT
  have G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) (fun s => h (ν + s)) := by
    refine ⟨Scl, ⟨?_, ?_⟩, ?_⟩
    · intro s hs t ht st
      exact mono (Finset.mem_coe.2 (ms s (Finset.mem_coe.1 hs)))
        (Finset.mem_coe.2 (ms t (Finset.mem_coe.1 ht))) ((add_lt_add_iff_left ν).2 st)
    · intro s hs t ht ξ hξ
      have := Hc.2.1.2 (ν + s) (Finset.mem_coe.2 (ms s (Finset.mem_coe.1 hs))) (ν + t)
        (Finset.mem_coe.2 (ms t (Finset.mem_coe.1 ht))) ξ hξ
      rw [relative_fOp_shift_grid p Dν] at this
      exact ⟨fun e => this.1 (by rw [e]), fun e => add_left_cancel (this.2 e)⟩
    · intro s hs t ht
      have hs' := Finset.mem_coe.1 hs
      have ht' := Finset.mem_coe.1 ht
      have pres := Hc.2.2 (ν + s) (Finset.mem_coe.2 (ms s hs')) (ν + t) (Finset.mem_coe.2 (ms t ht'))
      rcases eq_zero_or_pos s with z | spos
      · constructor
        · intro r1
          rw [z] at r1
          have t0 : t = 0 := rel1_zero_eq p r1
          show rel1 ρ (h (ν + s)) (h (ν + t))
          rw [z, t0]
          exact rel1_refl ρ _
        · intro r2'
          rw [z] at r2'
          have t0 : t = 0 := rel1_zero_eq p (rel2_le_rel1 r2')
          show rel2 ρ (h (ν + s)) (h (ν + t))
          rw [z, t0]
          exact rel2_refl ρ _
      · exact ⟨fun r1 => pres.1 ((T.shift ν Kν s t spos (rel1_le r1) (sK t ht').le).1.2 r1),
          fun r2' => pres.2 ((T.shift ν Kν s t spos (rel2_le r2') (sK t ht').le).2.2 r2')⟩
  refine no_cover_in_edge hρ fix hb ji top WS wit _ bK _ ab r2 _ G fun s hs => ⟨?_, ?_⟩
  · exact mono.monotoneOn (Finset.mem_coe.2 mν) (Finset.mem_coe.2 (ms s hs)) le_self_add
  · exact mono (Finset.mem_coe.2 (ms s hs)) (Finset.mem_coe.2 mT)
      ((add_lt_add_iff_left ν).2 (sK s hs))

/-- The wall of `K = κ_i` is `ν + K`, under the hypotheses of `edge_stops` and `K ≤₁ ν + K`. -/
theorem wall_of_edge {ρ i j ν : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ i = i)
    (hb : ∀ η < i, BoundedExceptions ρ η) (ji : j < i)
    (top : ∀ η < i, ρ * (ω : O) ^ η = η → η ≤ j)
    (Kν : relKappa ρ i ∣ ν) (hν : relKappa ρ i ≤ ν)
    (reach : rel1 ρ (relKappa ρ i) (ν + relKappa ρ i))
    (edge : rel2 ρ ν (ν + relKappa ρ i)) :
    relLh ρ (relKappa ρ i) = ν + relKappa ρ i := by
  refine relLh_eq_of_isLh ⟨reach, fun y hy => ?_⟩
  by_contra gt
  have le : ν + relKappa ρ i + 1 ≤ y := Order.add_one_le_of_lt (not_le.1 gt)
  exact edge_stops hρ fix hb ji top Kν hν edge
    (rel1_between ((hν.trans le_self_add).trans le_self_add) le hy)

end LogicUnity.CrossRepo.RelativeEdgeStops

import LogicUnity.CrossRepo.DotWilkenBridgeFinitePowerInduction
import LogicUnity.CrossRepo.RnBeyondCoreFirstPair

namespace LogicUnity.CrossRepo.DotWilkenBridgePositiveCanonicalDemand
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnKappaRecursion
open RnDepthTwo (Ex)
open RnCodedMinima (codePat codeTop codeTop_greatest cov_codePat_iff)
open RnCorrespondenceCap (Cov)
open RnSerialCalibration (rows_le shift_row HardWall hardWall_zero)
open RnBeyondCore (hardWall_add_one)
open RnCarlsonRecurrence (nat_lt_canonicalAnswer_two)
open RnNodeFaithfulB (valueIs_canonical)
open DotWilkenBridgeStackedRoofSyntax (Transports)
open private conjList conjList_scope conjList_eval from LogicUnity.CrossRepo.RnBeyondCoreFirstPair
noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

def PositiveCover (c : Nat) (R : Rows) (u y : O) : Prop :=
  ∃ f : Fin (size c)→O,(∀ i,u<f i ∧ f i≤y) ∧ Cov R (codePat c) f

theorem positive_cover_ex (R : Rows) (c : ℕ) : Ex R (PositiveCover c R) := by
  let m := size c
  let L1 : List Matrix := (List.finRange m).map (fun i => .neg (.le i.val (m + 1)))
  let L2 : List Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).filterMap fun j =>
        if i < j then some (.neg (.le j.val i.val)) else none
  let L3 : List Matrix :=
    ([1, 2] : List ℕ).flatMap fun k =>
      (List.finRange m).flatMap fun i =>
        (List.finRange m).filterMap fun j =>
          if rel c k i.val j.val then some (.row k i.val j.val) else none
  let L : List Matrix := L1 ++ L2 ++ L3
  refine ⟨m, conjList L, conjList_scope (by omega) L ?_, fun u y => ?_⟩
  · intro p hp
    simp only [L, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · rcases List.mem_map.1 hp with ⟨i, -, rfl⟩
      exact ⟨by omega, by omega⟩
    · rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
      rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
      split_ifs at hj with hij
      cases hj
      exact ⟨by omega, by omega⟩
    · rcases List.mem_flatMap.1 hp with ⟨k, -, hp⟩
      rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
      rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
      split_ifs at hj with hrel
      cases hj
      exact ⟨by omega, by omega⟩
  · constructor
    · rintro ⟨f, hfb, hfmono, hfrel⟩
      let v : ℕ → Ord := fun i =>
        if hi : i < m then f ⟨i, hi⟩ else if i = m then y else u
      refine ⟨v, fun i hi => by simp only [v, dif_pos hi]; exact (hfb ⟨i, hi⟩).2,
        by simp [v], by simp [v], ?_⟩
      rw [conjList_eval]
      intro p hp
      simp only [L, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · rcases List.mem_map.1 hp with ⟨i, -, rfl⟩
        simp only [Matrix.eval, v, dif_pos i.isLt, show ¬(m + 1 < m) by omega,
          show m + 1 ≠ m by omega, ↓reduceDIte, ↓reduceIte, not_le]
        exact (hfb i).1
      · rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
        rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
        split_ifs at hj with hij
        cases hj
        simp only [Matrix.eval, v, dif_pos i.isLt, dif_pos j.isLt, not_le]
        exact hfmono hij
      · rcases List.mem_flatMap.1 hp with ⟨k, hk, hp⟩
        rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
        rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
        split_ifs at hj with hrel
        cases hj
        have hk2 : k ≤ 2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          omega
        simp only [Matrix.eval, v, dif_pos i.isLt, dif_pos j.isLt]
        exact ⟨hk2, hfrel k (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
          exact hk) i j hrel⟩
    · rintro ⟨v, hvle, hvy, hvu, hev⟩
      rw [conjList_eval] at hev
      let f : Fin m → Ord := fun i => v i.val
      refine ⟨f, fun i => ⟨?_, hvle i.val i.isLt⟩, ?_, ?_⟩
      · have hmem : OriginalProblems.Patterns.Matrix.neg (.le i.val (m + 1)) ∈ L := by
          simp only [L, List.mem_append]
          left; left
          exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
        have h := hev _ hmem
        simp only [Matrix.eval, hvu, not_le] at h
        exact h
      · intro (i : Fin m) (j : Fin m) hij
        have hmem : OriginalProblems.Patterns.Matrix.neg (.le j.val i.val) ∈ L := by
          simp only [L, List.mem_append]
          left; right
          exact List.mem_flatMap.2 ⟨i, List.mem_finRange i,
            List.mem_filterMap.2 ⟨j, List.mem_finRange j, by rw [if_pos (show (i:Fin m)<j from hij)]⟩⟩
        have h := hev _ hmem
        simp only [Matrix.eval, not_le] at h
        exact h
      · intro k hk (i : Fin m) (j : Fin m) hrel
        change rel c k i.val j.val at hrel
        have hkL : k ∈ ([1, 2] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hmem : OriginalProblems.Patterns.Matrix.row k i.val j.val ∈ L := by
          simp only [L, List.mem_append]
          right
          exact List.mem_flatMap.2 ⟨k, hkL,
            List.mem_flatMap.2 ⟨i, List.mem_finRange i,
              List.mem_filterMap.2 ⟨j, List.mem_finRange j, by simp [hrel]⟩⟩⟩
        exact (hev _ hmem).2

theorem code_le_of_relation {R : Rows} (hR : presents (·≤2) false R)
    {c : Nat} (C : pattern 2 c) {i j : Fin (size c)} {k : Nat} (K : k≤2)
    (H : rel c k i.val j.val) : i≤j := by
  obtain ⟨f,F,_⟩ := (valueIs_canonical hR C).1
  exact F.1.le_iff_le.1 (rows_le hR K (F.2 k K i j H))

theorem positive_cover_transports {R : Rows} (hR : presents (·≤2) false R)
    {c : Nat} (C : pattern 2 c) : Transports (PositiveCover c) := by
  rintro S u e g ⟨f,B,F,L⟩ Strict Row
  refine ⟨g∘f,?_,?_ ,?_⟩
  · intro i
    have I := (B i).1
    have J := (B i).2
    exact ⟨Strict u (f i) le_rfl I J,by
      rcases J.lt_or_eq with A|Eq
      · exact (Strict (f i) e I.le A le_rfl).le
      · exact (congrArg g Eq).le⟩
  · intro i j IJ
    exact Strict (f i) (f j) (B i).1.le (F IJ) (B j).2
  · intro k K i j H
    have ij := code_le_of_relation hR C (show k≤2 from by rcases K with rfl|rfl <;> decide) H
    have W := Row (f i) (f j) (B i).1.le (F.monotone ij) (B j).2
    have E := L k K i j H
    rcases K with rfl|rfl
    · exact W.1 E
    · exact W.2 E

/-- The positive demand has an exact ordinary ordinal threshold. The
unit shift handles copies whose canonical representative uses ordinal 0. -/
theorem positive_cover_zero_iff {R : Rows} (hR : presents (·≤2) false R)
    {c : Nat} (C : pattern 2 c) (e : O) :
    PositiveCover c R 0 e ↔ 1+canonicalValue 2 c≤e := by
  have Wall : HardWall R 1 := by simpa using hardWall_add_one hR (hardWall_zero hR)
  have CV := valueIs_canonical hR C
  constructor
  · rintro ⟨f,B,F⟩
    let g (i : Fin (size c)) := f i-1
    have G (i : Fin (size c)) : 1+g i=f i :=
      Ordinal.add_sub_cancel_of_le (one_le_iff_pos.2 (B i).1)
    have HC : Cov R (codePat c) g := by
      refine ⟨fun i j H=>(add_lt_add_iff_left 1).1
        ((G i).trans_lt ((F.1 H).trans_eq (G j).symm)),?_⟩
      intro k K i j H
      have X := code_le_of_relation hR C (show k≤2 from by rcases K with rfl|rfl <;> decide) H
      have Y := (add_le_add_iff_left 1).1 ((G i).trans_le ((F.1.monotone X).trans_eq (G j).symm))
      have J := F.2 k K i j H
      exact (shift_row hR Wall K Y).1 (by rwa [G i,G j])
    let j := codeTop c C.1
    have T : IsGreatest (Set.range g) (g j) := ⟨⟨j,rfl⟩,
      fun _ ⟨i,Eq⟩=>Eq ▸ HC.1.monotone (codeTop_greatest c C.1 i)⟩
    have M := CV.2 ⟨g,(cov_codePat_iff hR.1 c _).1 HC,T⟩
    exact ((add_le_add_iff_left 1).2 M).trans ((G j).trans_le (B j).2)
  · intro E
    obtain ⟨f,H,M⟩ := CV.1
    let g (i : Fin (size c)) := 1+f i
    refine ⟨g,fun i=>⟨zero_lt_one.trans_le le_self_add,
      ((add_le_add_iff_left 1).2 (M.2 ⟨i,rfl⟩)).trans E⟩,?_⟩
    refine ⟨fun i j L=>(add_lt_add_iff_left 1).2 (H.1 L),?_⟩
    intro k K i j L
    have S := code_le_of_relation hR C (show k≤2 from by rcases K with rfl|rfl <;> decide) L
    exact (shift_row hR Wall K (H.1.monotone S)).2
      (H.2 k (by rcases K with rfl|rfl <;> decide) i j L)

theorem positive_demand_represents_wall {R : Rows} (hR : presents (·≤2) false R)
    {η : O} (ηA : η<A) :
    ∃ c,pattern 2 c ∧ ∀ e,PositiveCover c R 0 e ↔ lhVal (1+η)≤e := by
  obtain ⟨c,HC,V⟩ := lhVal_mem ηA
  have oneA := (nat_lt_canonicalAnswer_two 1 : ((1:Nat):O)<A)
  have L := lhVal_add (by simpa only [Nat.cast_one] using oneA) ηA
  rw [lhVal_one] at L
  exact ⟨c,HC,fun e=>(positive_cover_zero_iff hR HC e).trans (by rw [V,L])⟩

#print axioms positive_cover_ex
#print axioms positive_cover_transports
#print axioms positive_cover_zero_iff
#print axioms positive_demand_represents_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgePositiveCanonicalDemand

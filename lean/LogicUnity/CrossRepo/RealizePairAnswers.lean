import LogicUnity.CrossRepo.RealizePairExtension

/-!
# Witnesses for the application gap

The answer is the image of the whole request under R, with a proof
for every intermediate list including length six. Every answer point
is outside the image of the comparison, even on old inputs.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {P : IterUlt U → Y} {J K R : Y → Y}

local notation "s" => seed (M:=U)
local notation "t" => atSeed P

/-- Extract the actual witnesses of the two-mover completion rule. -/
theorem doubleAnswer {j k : Y → Y} {z c : Y} (a : MoverI j z) (b : MoverI k z)
    (keep : Elementary j) (hc : j (j z) ≤ c) {A us : List Y}
    (inc : A.Pairwise (· < ·)) (lt : ∀ x ∈ A, x < j z)
    (pref : ∃ L, A = z :: k z :: L)
    (req : ReqAt (A ++ (A.map j ++ [c])) A.length us) :
    Answer (BelowR Fact c) (A ++ (A.map j ++ [c])) A.length us (us.map j) ∧
    Fact (fList (A ++ (A.map j ++ [c])) us (us.map j) A.length) (A.length + us.length) := by
  have hd : A.head? = some z := by obtain ⟨L,rfl⟩ := pref; rfl
  have more (B : List Y) : ∃ L, A ++ B = z :: k z :: L := by
    obtain ⟨L,rfl⟩ := pref
    exact ⟨L ++ B, rfl⟩
  have hdl : (A ++ (A.map j ++ [c])).dropLast = A ++ A.map j := by
    rw [←List.append_assoc,List.dropLast_concat]
  have htake : (A ++ (A.map j ++ [c])).take A.length = A := by simp
  have hdrop : (A ++ (A.map j ++ [c])).drop A.length = A.map j ++ [c] := by simp
  have hdrop2 : (A ++ (A.map j ++ [c])).drop (2*A.length) = [c] := by
    rw [two_mul,←List.drop_drop,hdrop]
    simp
  obtain ⟨_,ord,bin⟩ := req
  rw [htake,hdrop] at bin
  have cr := kappa_mem a hd inc lt
  have ub (u) (hu : u ∈ us) : u < j z :=
    (bin u hu).2 _ (List.mem_append_left _ (List.mem_map_of_mem cr))
  have bigger (vs : List Y) (sub : ∀ u ∈ vs, u ∈ us) (ord' : vs.Pairwise (· < ·)) :
      (A ++ vs).head? = some z ∧ (A ++ vs).Pairwise (· < ·) ∧ ∀ x ∈ A ++ vs, x < j z := by
    refine ⟨by obtain ⟨L,rfl⟩ := pref; rfl, List.pairwise_append.mpr
      ⟨inc,ord',fun x hx u hu => (bin u (sub u hu)).1 x hx⟩,?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (lt x) (fun h => ub x (sub x h))
  have facts (xs l) := (keep.facts xs l).mpr
  refine ⟨⟨by simp,List.pairwise_map.mpr (ord.imp fun h => a.mono h),?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    rw [hdl,hdrop2]
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with h|h
      · exact (lt x h).trans (a.mono ((bin u hu).1 _ cr))
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        exact a.mono ((bin u hu).1 p hp)
    · rw [List.mem_singleton] at hx
      rw [hx]
      exact (a.mono (ub u hu)).trans_le hc
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := bigger (us.take (i+1)) (fun _ h => List.mem_of_mem_take h)
      (ord.sublist (List.take_sublist ..))
    have len : (A ++ us.take (i+1)).length = A.length + i + 1 := by
      rw [List.length_append,List.length_take]
      omega
    have e : kList (A ++ (A.map j ++ [c])) us (us.map j) A.length i =
        (A ++ us.take (i+1)) ++ (A ++ us.take (i+1)).map j := by
      rw [kList,htake,hdrop,List.dropLast_concat,List.map_append,List.map_take]
      simp only [List.append_assoc]
    rw [e,←len]
    exact ⟨double_even a b facts h₁ h₂ h₃ (more _),
      fun d h => (pair_lt a h₁ h₂ h₃ d (List.mem_of_getLast? h)).trans_le hc⟩
  · obtain ⟨h₁,h₂,h₃⟩ := bigger us (fun _ h => h) ord
    have e : fList (A ++ (A.map j ++ [c])) us (us.map j) A.length =
        (A ++ us) ++ ((A ++ us).map j ++ [c]) := by
      rw [fList,htake,hdrop,hdrop2,List.dropLast_concat,List.map_append]
      simp only [List.append_assoc]
    rw [e,←List.length_append]
    exact double_complete a b facts hc _ h₁ h₂ h₃ (more _)

def pair (P : IterUlt U → Y) (R : Y → Y) := [atSeed P 0,atSeed P 1,atSeed P 2,R (atSeed P 1),atSeed P 3]

namespace Extension
variable (h : Extension P J K R)
include h

theorem pair_fact : Fact (pair P R) 2 := by
  have j : MoverI J (t 0) := h.jMove
  have r : MoverI R (t 0) := h.rMove
  have m := double_complete r j (fun xs l => (h.rEl.facts xs l).mpr) (c:=t 3)
    (by rw [h.r_zero,h.r_seed 0]) [t 0,t 1] rfl (by simp [h.axis (show 0 < 1 by decide)])
    (by simp [h.r_zero,h.axis (show 0 < 2 by decide),h.axis (show 1 < 2 by decide)])
    ⟨[],by rw [h.j_seed]⟩
  simp only [List.map_cons,h.r_zero] at m
  exact m

theorem answers {us : List Y} (req : ReqAt (pair P R) 2 us) :
    Answer (BelowR Fact (t 3)) (pair P R) 2 us (us.map R) ∧
    Fact (fList (pair P R) us (us.map R) 2) (2 + us.length) ∧
    ∀ y ∈ us.map R, y ∉ Set.range P := by
  have j : MoverI J (t 0) := h.jMove
  have r : MoverI R (t 0) := h.rMove
  have e : [t 0,t 1] ++ ([t 0,t 1].map R ++ [t 3]) = pair P R := by
    simp [pair,h.r_zero]
  have w := doubleAnswer r j h.rEl (A:=[t 0,t 1]) (us:=us) (c:=t 3)
    (by rw [h.r_zero,h.r_seed 0]) (by simp [h.axis (show 0 < 1 by decide)])
    (by simp [h.r_zero,h.axis (show 0 < 2 by decide),h.axis (show 1 < 2 by decide)])
    ⟨[],by rw [h.j_seed]⟩ (by rw [e];exact req)
  rw [e] at w
  refine ⟨w.1,w.2,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h.disjoint ((req.2.2 x hx).1 (t 1) (by simp [pair])).le
    ((req.2.2 x hx).2 (t 2) (by simp [pair]))

end Extension

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.doubleAnswer
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.pair_fact
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.answers

import LogicUnity.CrossRepo.GeminiTrackALimitExact
import LogicUnity.CrossRepo.GeminiTrackALimitExact2
import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement
/-! Reading of the two modules of 23 December: what they say about the target, and what is left. Nothing new about an open pair. -/
namespace CheckLimitExact
open LogicUnity.CrossRepo LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables RealizeQiUniversality LogicUnity.CrossRepo.JointPinsRoom LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
variable (H : Leveled)
local notation "D₀" => initial H
local notation "st" => step (D := initial H) (root H)
local notation "Cr" => Care (D := initial H) (root H)
local notation "κ" => kappa (initial H) (root H)

/-- The target is `ExactAt` at all pairs, in both modules. -/
theorem target_a : Exact (D := D₀) (root H) ↔ ∀ i n, GeminiTrackALimitExact.ExactAt (D := D₀) (root H) i n := Iff.rfl
theorem target_b : Exact (D := D₀) (root H) ↔ ∀ i n, GeminiTrackALimitExact2.ExactAt (D := D₀) (root H) i n := Iff.rfl

/-- The sentence of the Track A page. -/
theorem page : Exact (D := D₀) (root H) ↔ ∀ i n, st i n = st (i+1) n → n ∈ Set.range (st i) :=
  ⟨fun h i n e => h i n (fun c => c e), fun h i n c => h i n (not_not.mp c)⟩

/-- The "finite-table barrier" speaks only about n < 4 and about i ≥ 4. -/
theorem barrier {i n : ℕ} (h : st i n < κ 4) : n < 4 ∨ (4 ≤ i ∧ n < κ i) := by
  by_cases h4 : n < 4
  · exact .inl h4
  have k3 := GeminiTrackALimitExact2.kappa_root_3 H
  by_cases hi : i ≤ 3
  · exfalso
    have h1 := (increasing (D := D₀) (root H) i).monotone (show κ 3 ≤ n by omega)
    rw [base (D := D₀) (root H) i 3, skipAt, if_neg (by omega), show 3+1 = 4 from rfl] at h1
    omega
  · refine .inr ⟨by omega, ?_⟩
    exact ((increasing (D := D₀) (root H) i).id_le n).trans_lt
      (h.trans_le ((kappa_strictMono D₀ (root H)).monotone (by omega)))

/-- Which numbers in [4, κ₄) come from smaller ones: 4, 5, 6 and 8 only. -/
theorem band {n : ℕ} (lo : 4 ≤ n) (hi : n < κ 4) :
    GeminiTrackALimitExact.Primitive (D := D₀) (root H) n ↔ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 8 := by
  have k2 := GeminiTrackALimitExact2.kappa_root_2 H
  have k3 := GeminiTrackALimitExact2.kappa_root_3 H
  have s02 := GeminiTrackALimitExact2.step_root_0_2 H
  have s03 := GeminiTrackALimitExact2.step_root_0_3 H
  have s13 := GeminiTrackALimitExact2.step_root_1_3 H
  have s23 := GeminiTrackALimitExact2.step_root_2_3 H
  constructor
  · intro p
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact p 0 2 (by decide) s02
    · exact p 2 3 (by decide) s23
    · exact p 1 3 (by decide) s13
    · exact p 0 3 (by decide) s03
  · rintro ⟨a, b, c, d⟩ i m l e
    by_cases h : i ≤ 2
    · obtain ⟨x, y⟩ := GeminiTrackALimitExact.preimage_band (D := D₀) (root H) h (k3 ▸ lo) hi e
      rw [k2] at x; rw [show 2+1 = 3 from rfl, k3] at y
      have mm : m = 2 ∨ m = 3 := by omega
      have b2 := base (D := D₀) (root H) i 2
      rw [k2, skipAt, if_neg (by omega), show 2+1 = 3 from rfl, k3] at b2
      rcases mm with rfl | rfl
      · omega
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
    · have f : m < κ i := by
        by_contra g
        have g3 : κ 3 ≤ κ i := (kappa_strictMono D₀ (root H)).monotone (by omega)
        have h1 := (increasing (D := D₀) (root H) i).monotone (show κ 3 ≤ m by omega)
        by_cases h3 : i = 3
        · subst h3
          rw [base (D := D₀) (root H) 3 3, skipAt, if_neg (by omega), show 3+1 = 4 from rfl] at h1
          omega
        · have g4 : κ 4 ≤ κ i := (kappa_strictMono D₀ (root H)).monotone (by omega)
          omega
      rw [fixed (D := D₀) (root H) f] at e
      omega

/-- What is left of the band [4, κ₄) after the two modules: 7 at i = 0, and every n from 9 on at i = 0, 1, 2. -/
theorem left_band : (∀ i n, 4 ≤ n → n < κ 4 → GeminiTrackALimitExact2.ExactAt (D := D₀) (root H) i n) ↔
    Cr 7 0 ∧ ∀ n, 9 ≤ n → n < κ 4 → Cr n 0 ∧ Cr n 1 ∧ Cr n 2 := by
  have k4 := GeminiTrackALimitExact2.kappa_root_4_ge_256 H
  have mono := (kappa_strictMono D₀ (root H)).monotone
  have k3 := GeminiTrackALimitExact2.kappa_root_3 H
  have need {i n : ℕ} (hi : i ≤ 2) (lo : 4 ≤ n) (up : n < κ 4)
      (p : GeminiTrackALimitExact.Primitive (D := D₀) (root H) n)
      (x : GeminiTrackALimitExact2.ExactAt (D := D₀) (root H) i n) : Cr n i := by
    by_contra c
    obtain ⟨m, e⟩ := x (fun h => h c)
    have ki : κ i ≤ n := (mono (show i ≤ 3 by omega)).trans (by omega)
    exact p i m (GeminiTrackALimitExact.preimage_lt_of_kappa_le (D := D₀) (root H) ki e) e
  constructor
  · intro h
    exact ⟨need (by decide) (by decide) (by omega) ((band H (by decide) (by omega)).mpr (by decide)) (h 0 7 (by decide) (by omega)),
      fun n lo up => have p := (band H (by omega) up).mpr (by omega)
        ⟨need (by decide) (by omega) up p (h 0 n (by omega) up), need (by decide) (by omega) up p (h 1 n (by omega) up),
         need (by decide) (by omega) up p (h 2 n (by omega) up)⟩⟩
  · rintro ⟨h7, h⟩ i n lo up
    by_cases c : i ≤ 2
    · by_cases n9 : 9 ≤ n
      · intro q
        obtain ⟨a, b, d⟩ := h n n9 up
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact absurd a q
        · exact absurd b q
        · exact absurd d q
      · have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact GeminiTrackALimitExact2.good_root_4 H i
        · exact GeminiTrackALimitExact2.good_root_5 H i
        · exact GeminiTrackALimitExact2.good_root_6 H i
        · by_cases z : i = 0
          · subst z; exact fun q => absurd h7 q
          · exact GeminiTrackALimitExact2.exactAt_root_7_of_ne_zero H z
        · exact GeminiTrackALimitExact2.good_root_8 H i
    · exact GeminiTrackALimitExact2.exactAt_of_lt_kappa_succ (D := D₀) (root H)
        (up.trans_le (mono (by omega)))

/-- A negative answer at (0, 7) would refute the target. -/
theorem seven_no (h : st 0 7 = st 1 7) : ¬ Exact (D := D₀) (root H) := fun e => by
  have k4 := GeminiTrackALimitExact2.kappa_root_4_ge_256 H
  exact ((left_band H).mp (fun i n _ _ => e i n)).1 h
end CheckLimitExact
open CheckLimitExact
#print axioms page
#print axioms barrier
#print axioms band
#print axioms left_band
#print axioms seven_no
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for m in [`LogicUnity.CrossRepo.GeminiTrackALimitExact, `LogicUnity.CrossRepo.GeminiTrackALimitExact2] do
    let some k := env.getModuleIdx? m | throwError "no module"
    for c in env.header.moduleData[k.toNat]!.constNames do
      if let some (.thmInfo _) := env.find? c then
        if !c.isInternal && !isPrivateName c then
          let ax ← liftCoreM (collectAxioms c)
          let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
          IO.println s!"{c}: {if bad.isEmpty then "usual" else toString bad.toList}"

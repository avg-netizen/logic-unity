import LogicUnity.CrossRepo.ImageCoreStages
import LogicUnity.CrossRepo.ImageMoverShift

/-! Core points of the image system in the iterated ultrapower.

* `seed_copy`: every finite set of the ultrapower has a copy among the constants, with the
  same facts, fixing its constants.
* `seed_coreI`: the first seed is a core point of the ultrapower.
* `core_konst_iff`: a point of the measured order is a core point iff its constant image is.
* `least_core_konst`: the least core point of the ultrapower is the image of the least core
  point of the measured order. -/

namespace LogicUnity.CrossRepo.ImageCore

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.JointPins (cls)

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

local notation "Fct" => SubtleOmega.Fact

theorem konst_lt_seed (a : Ω) (i : ℕ) : konst M a < seed (M := M) i :=
  (arity_le_lt_seed M (k := 0) fun _ => a).trans_le ((seed_strictMono M).monotone (Nat.zero_le i))

theorem konst_inj {a b : Ω} (h : konst M a = konst M b) : a = b := by
  rcases lt_trichotomy a b with l | l | l
  · exact absurd h ((konst_lt (M := M) a b).mpr l).ne
  · exact l
  · exact absurd h.symm ((konst_lt (M := M) b a).mpr l).ne

/-- An element below the first seed is a constant. -/
theorem const_of_lt_seed {p : IterUlt M} (h : p < seed (M := M) 0) : ∃ a, p = konst M a := by
  obtain ⟨f, rfl⟩ := exists_arity_le_of_lt_seed M h
  exact ⟨f Fin.elim0, congrArg (cls M 0) (funext fun xs => congrArg f (funext fun i => i.elim0))⟩

/-- **Every finite set of the ultrapower has a copy among the constants.** -/
theorem seed_copy (F : Finset (IterUlt M)) : ∃ g : IterUlt M → Ω,
    (∀ p ∈ F, ∀ q ∈ F, p < q → g p < g q) ∧ (∀ p ∈ F, ∀ b, p = konst M b → g p = b) ∧
      ∀ ys m, (∀ y ∈ ys, y ∈ F) → (Fct ys m ↔ Fct (ys.map g) m) := by
  classical
  let F' := {b : IterUlt M // b ∈ F}
  let T₀ : Set (ℕ → Ω) := {s | Keeps F.toList (val · s) ∧
    ∀ p ∈ F.toList, ∀ b, p = konst M b → val p s = b}
  have h₀ : AE M T₀ := by
    refine ((mono_ae F.toList).inter (AE.list F.toList
      (fun p => {s | ∀ b, p = konst M b → val p s = b}) fun p _ => ?_)).mono fun s hs => hs
    by_cases hc : ∃ b, p = konst M b
    · obtain ⟨b, rfl⟩ := hc
      exact (val_konst (M := M) b).mono fun s hs b' e => (konst_inj e) ▸ hs
    · exact ae_of_forall fun s b e => absurd ⟨b, e⟩ hc
  let K : List F' × ℕ → Set (ℕ → Ω) := fun q =>
    {s | Fct (q.1.map Subtype.val) q.2 ↔ Fct ((q.1.map Subtype.val).map (val · s)) q.2}
  have hK : ∀ q, AE M (K q) := by
    intro q
    have Ts : Supp (ar (q.1.map Subtype.val))
        {s | Fct ((q.1.map Subtype.val).map (val · s)) q.2} := by
      intro s s' a hs
      change Fct ((q.1.map Subtype.val).map (val · s')) q.2
      rw [← map_supp (le_refl _) a]
      exact hs
    by_cases f : Fct (q.1.map Subtype.val) q.2
    · exact ((los' _ _).mp f).mono fun s hs => ⟨fun _ => hs, fun _ => f⟩
    · rcases supp_dich (M := M) Ts with a | a
      · exact absurd ((los' _ _).mpr a) f
      · exact a.mono fun s hs => ⟨fun k => absurd k f, fun k => absurd k hs⟩
  obtain ⟨s, hs⟩ := fusion' (M := M) (fun o : Option (List F' × ℕ) => o.elim T₀ K) fun o => by
    cases o with
    | none => exact h₀
    | some q => exact hK q
  obtain ⟨kp, cst⟩ : s ∈ T₀ := hs none
  refine ⟨fun p => val p s, fun p hp q hq pq => ?_, fun p hp b e => ?_, fun ys m sub => ?_⟩
  · exact (kp p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)).mp pq
  · exact cst p (Finset.mem_toList.mpr hp) b e
  · obtain ⟨ysF, eys⟩ := ImageMover.lift_sub ys sub
    have k : s ∈ K (ysF, m) := hs (some (ysF, m))
    change Fct (ysF.map Subtype.val) m ↔ Fct ((ysF.map Subtype.val).map (val · s)) m at k
    rw [eys] at k
    exact k

/-- **The first seed is a core point of the ultrapower.** -/
theorem seed_coreI (M : NormalMeasure Ω) : CoreI (seed (M := M) 0) := by
  intro F
  obtain ⟨g, gm, gc, gf⟩ := seed_copy F
  refine ⟨fun p => konst M (g p), ⟨fun p hp q hq pq => (konst_lt _ _).mpr (gm p hp q hq pq),
    fun p hp lt => ?_, fun ys m sub => ?_⟩, fun p _ => konst_lt_seed _ 0⟩
  · obtain ⟨b, rfl⟩ := const_of_lt_seed lt
    change konst M (g (konst M b)) = konst M b
    rw [gc _ hp b rfl]
  · have e : ys.map (fun p => konst M (g p)) = (ys.map g).map (konst M) := by
      rw [List.map_map]
      rfl
    rw [e, fact_konst]
    exact gf ys m sub

/-- **A point is a core point iff its constant image is.** -/
theorem core_konst_iff (a : Ω) : CoreI a ↔ CoreI (konst M a) := by
  classical
  constructor
  · intro core F
    obtain ⟨g, gm, gc, gf⟩ := seed_copy F
    obtain ⟨h, ch, lt⟩ := core (F.image g)
    refine ⟨fun p => konst M (h (g p)), ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_,
      fun ys m sub => ?_⟩, fun p hp => (konst_lt _ _).mpr (lt _ (Finset.mem_image_of_mem g hp))⟩
    · exact (konst_lt _ _).mpr (ch.1 _ (Finset.mem_image_of_mem g hp) _
        (Finset.mem_image_of_mem g hq) (gm p hp q hq pq))
    · obtain ⟨b, rfl⟩ := const_of_lt_seed (pa.trans (konst_lt_seed a 0))
      have gb : g (konst M b) = b := gc _ hp b rfl
      have ba : b < a := (konst_lt _ _).mp pa
      change konst M (h (g (konst M b))) = konst M b
      rw [gb, ch.2.1 b (by rw [← gb]; exact Finset.mem_image_of_mem g hp) ba]
    · have e : ys.map (fun p => konst M (h (g p))) = (((ys.map g).map h).map (konst M)) := by
        rw [List.map_map, List.map_map]
        rfl
      rw [e, fact_konst, ← ch.2.2 (ys.map g) m (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem g (sub p hp))]
      exact gf ys m sub
  · intro core G
    obtain ⟨h', ch, lt⟩ := core (G.image (konst M))
    have cst : ∀ b ∈ G, ∃ c, h' (konst M b) = konst M c := fun b hb =>
      const_of_lt_seed ((lt _ (Finset.mem_image_of_mem _ hb)).trans (konst_lt_seed a 0))
    let h : Ω → Ω := fun b => if hb : b ∈ G then (cst b hb).choose else b
    have hh : ∀ b ∈ G, konst M (h b) = h' (konst M b) := fun b hb => by
      simp only [h, dif_pos hb]
      exact (cst b hb).choose_spec.symm
    refine ⟨h, ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_, fun ys m sub => ?_⟩, fun p hp => ?_⟩
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp, hh q hq]
      exact ch.1 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
        ((konst_lt _ _).mpr pq)
    · apply konst_inj (M := M)
      rw [hh p hp]
      exact ch.2.1 _ (Finset.mem_image_of_mem _ hp) ((konst_lt _ _).mpr pa)
    · have e : (ys.map (konst M)).map h' = (ys.map h).map (konst M) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun b hb => (hh b (sub b hb)).symm
      rw [← fact_konst (M := M) ys m, ch.2.2 (ys.map (konst M)) m (fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem _ (sub b hb)), e, fact_konst]
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp]
      exact lt _ (Finset.mem_image_of_mem _ hp)

/-- **The least core point of the ultrapower is the image of the least core point.** -/
theorem least_core_konst {a : Ω} (core : CoreI a) (least : ∀ b, CoreI b → a ≤ b) :
    CoreI (konst M a) ∧ ∀ c : IterUlt M, CoreI c → konst M a ≤ c := by
  refine ⟨(core_konst_iff a).mp core, fun c cc => ?_⟩
  by_contra nle
  have lt : c < konst M a := not_le.mp nle
  obtain ⟨b, rfl⟩ := const_of_lt_seed (lt.trans (konst_lt_seed a 0))
  exact absurd (least b ((core_konst_iff b).mpr cc)) (not_le.mpr ((konst_lt _ _).mp lt))

end LogicUnity.CrossRepo.ImageCore

#print axioms LogicUnity.CrossRepo.ImageCore.seed_coreI
#print axioms LogicUnity.CrossRepo.ImageCore.core_konst_iff
#print axioms LogicUnity.CrossRepo.ImageCore.least_core_konst

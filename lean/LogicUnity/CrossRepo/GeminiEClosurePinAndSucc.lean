import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
import LogicUnity.CrossRepo.RoadELeast
import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

/-!
# `E`-closure push: unconditional lower-pin theorem and exact successor-parameter reduction

This module proves two unconditional ZFC packages on `JointPins.E` (no `PLAll`, no `Meet`,
no `Pin`, no measure, no `sorry`):

1. **Unconditional lower-pin theorem (`lowerPin_of_not_selfReach`)**:
   In any well-order `Ω`, if `¬ Core p` and `¬ SelfReach p`, then `LowerPin p`.
   Corollaries:
   * `leastFailParam_selfReach_of_upperPin`: under `OmegaRegular Ω` and `S_E < C_E`, if
     `UpperPinBelow S_E p*` (in particular, if `p*` is a reach length of any `e < p*` or a
     width-1 row length), then `SelfReach p*` holds — removing the `LowerPin`/`covBy`/
     `PinnedBelow` side-conditions from `JointPinsLaneTwoSidedPin`.
   * `lowerPin_of_protectedBelow` and `lowerPin_of_gap_maximal_limit`: at the maximal
     accumulating limit `r_star` of `JointPinsClosure.gap_maximal_protected_limit`,
     `LowerPin r_star` holds unconditionally (contrasting with `¬ ActiveLevel (o) d r_star`).

2. **Exact successor-parameter reduction (`q ⋖ p`)**:
   * `not_reach_of_covBy`: if `q ⋖ p < b`, then `¬ Reach p b`.
   * `no_succ_left_of_fixed_prev`: if `q ⋖ p`, `E m u v`, `0 < i ≤ m`, `u (i - 1) = q`,
     `v (i - 1) = q`, and `u i = p`, then `v i = p`.
   * `no_succ_left_of_pin`: if `q ⋖ p`, `E m u v`, `i ≤ m`, `u i = p`, and `q` has a
     pinning witness `V ⊂ v i`, then `v i = p`.
   * `pin_witness_below_of_fixedParam`: if `FixedParam a q` and `Pin q` (with `NoMaxOrder Ω`),
     then `q` has a pinning witness `V' ⊂ a`.
   * `fixedParam_succ_of_interior_snap`: for `q ⋖ p < a` with `FixedParam a q`, snapping any
     response `h` for `E 1 (q, a) (q, b)` at `p` (`h' x := if x = p then p else h x`)
     automatically preserves monotonicity, fixing `< p`, pinning `p`, bound `< a`, all rows
     disjoint from `p`, all rows with `v m ≤ p`, and all rows with `u 0 = p`. Thus
     `FixedParam a p` reduces strictly to preserving rows with `u 0 < p < v m` where `p`
     appears at an interior index `0 < i ≤ m`.
-/

namespace LogicUnity.CrossRepo.GeminiEClosurePinAndSucc

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.JointPinsClosure

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-! ### 1. Unconditional lower-pin theorem and corollaries -/

/-- **Unconditional lower-pin theorem**: in any well-order `Ω`, if `p` is neither a core point
nor a cofinal limit of points reaching it (`SelfReach p`), then `LowerPin p` holds. -/
theorem lowerPin_of_not_selfReach {p : Ω} (hnc : ¬ Core p) (hns : ¬ SelfReach p) :
    LowerPin p := by
  classical
  by_cases hne : ∃ a, a < p
  · have hfar : ∃ a, a < p ∧ ∀ r, a < r → r < p → ¬ Reach r p := by
      by_contra h
      push Not at h
      exact hns ⟨hne, h⟩
    obtain ⟨a, hap, hnone⟩ := hfar
    have hex : ∃ c, p < c ∧ ¬ Reach p c := by
      by_contra h
      push Not at h
      exact hnc h
    obtain ⟨c, ⟨hpc, hnr⟩, hleast⟩ := wellFounded_lt.has_min {c : Ω | p < c ∧ ¬ Reach p c} hex
    have hreach : ∀ x, p < x → x < c → Reach p x := by
      intro x hpx hxc
      by_contra h
      exact hleast x ⟨hpx, h⟩ hxc
    have htest : ∃ F : Finset Ω, (∀ x ∈ F, x < c) ∧
        ¬ ∃ h, Response 0 (fun _ => p) (fun _ => c) E E F h := by
      by_contra h
      push Not at h
      exact hnr (unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hpc.le⟩, fun F low => h F low⟩)
    obtain ⟨F, hFlow, hnoResp⟩ := htest
    let G : Finset Ω := insert p (insert a F)
    have hpG : p ∈ G := Finset.mem_insert_self _ _
    have haG : a ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hFG : F ⊆ G := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    obtain ⟨k, D, e, hrealE, hmemG, hsurjG, htoMap⟩ := exists_diagram G ⟨p, hpG⟩
    let Q : ParamDemand p (k + 1) :=
      (fun j => if h : e j < p then some ⟨e j, h⟩ else none, D)
    obtain ⟨ip, hip⟩ := hsurjG p hpG
    have hrealQ : RealizesParam Q e := by
      refine ⟨hrealE, fun j r hj => ?_⟩
      dsimp only [Q] at hj
      split_ifs at hj with hlt
      cases hj; rfl
    refine ⟨k, Q, ip, ⟨e, hrealQ, hip⟩, fun w hw => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨h, hpos, hhe⟩ := htoMap w hw.1
    have hhp : h p < p := by
      have h1 : h p = w ip := by rw [← hip, hhe ip]
      rw [h1]
      exact hlt
    have hfixLow : ∀ x ∈ G, x < p → h x = x := by
      intro x hx hxp
      obtain ⟨j, rfl⟩ := hsurjG x hx
      rw [hhe j]
      exact hw.2 j ⟨e j, hxp⟩ (by simp [Q, hxp])
    have ha_lt_hp : a < h p := by
      have := hpos.mono a haG p hpG hap
      rwa [hfixLow a haG hap] at this
    have hhigh : ∃ x ∈ F, p ≤ h x := by
      by_contra h'
      push Not at h'
      refine hnoResp ⟨h, fun x hx y hy hxy => hpos.mono x (hFG hx) y (hFG hy) hxy, ?_, ?_, ?_, ?_⟩
      · intro x hx hxp
        exact hfixLow x (hFG hx) hxp
      · intro i _ hyF
        exact absurd (hFlow _ hyF) (lt_irrefl c)
      · intro x hx
        exact h' x hx
      · intro m u v hE inF
        exact hpos.keep m u v hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩
    obtain ⟨x, hxF, hphx⟩ := hhigh
    have hpx : p < x := by
      rcases lt_trichotomy p x with hlt' | rfl | hlt'
      · exact hlt'
      · exact absurd hhp (not_lt.mpr hphx)
      · have hxfix : h x = x := hfixLow x (hFG hxF) hlt'
        rw [hxfix] at hphx
        exact absurd hlt' (not_lt.mpr hphx)
    have hrow : Reach (h p) (h x) :=
      (hpos.keep 0 _ _ (hreach x hpx (hFlow x hxF)) fun _ _ => ⟨hpG, hFG hxF⟩).congr
        (fun _ _ => rfl) (fun _ _ => rfl)
    exact hnone (h p) ha_lt_hp hhp (hrow.lower hhp.le hphx)
  · refine ⟨0, (fun _ => none, ∅), 0, ⟨fun _ => p, ⟨⟨?_, by simp⟩, by simp⟩, rfl⟩, fun w _ => ?_⟩
    · intro i j hij
      fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    · exact not_lt.mp fun hlt => hne ⟨w 0, hlt⟩

/-- If `S_E < C_E` and `p* = leastFailParam` is not `SelfReach`, then `LowerPin p*`. -/
theorem leastFailParam_lowerPin_of_not_selfReach (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hns : ¬ SelfReach (leastFailParam hreg hgap)) :
    LowerPin (leastFailParam hreg hgap) := by
  have hnc : ¬ Core (leastFailParam hreg hgap) := by
    intro hc
    have hlt : leastFailParam hreg hgap < coreLimit hreg :=
      (leastFailParam_lt_stageOne hreg hgap).trans hgap
    exact (coreLimit_least hreg hc).not_gt hlt
  exact lowerPin_of_not_selfReach hnc hns

/-- **Unconditional upper-pin -> `SelfReach` at `p*`**: if `S_E < C_E` and `p*` is an upper pin
below `S_E`, then `SelfReach p*` holds (no `LowerPin` side-condition required). -/
theorem leastFailParam_selfReach_of_upperPin (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hU : UpperPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    SelfReach (leastFailParam hreg hgap) := by
  by_contra hns
  have hL : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap) :=
    (leastFailParam_lowerPin_of_not_selfReach hreg hgap hns).below _
  exact leastFailParam_not_twoSided hreg hgap ⟨hL, hU⟩

/-- If `S_E < C_E` and `p*` is a reach length of some `e < p*`, then `SelfReach p*`. -/
theorem leastFailParam_selfReach_of_reachLength (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {e : Ω} (hep : e < leastFailParam hreg hgap) (hR : Reach e (leastFailParam hreg hgap))
    (hmax : ∀ c, leastFailParam hreg hgap < c → ¬ Reach e c) :
    SelfReach (leastFailParam hreg hgap) :=
  leastFailParam_selfReach_of_upperPin hreg hgap
    ((upperPin_of_reachLength hep hR hmax).below _)

/-- If `S_E < C_E` and `p*` is a width-1 row length of some `e < d < p*`, then `SelfReach p*`. -/
theorem leastFailParam_selfReach_of_rowLength (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {e d : Ω} (hed : e < d) (hdp : d < leastFailParam hreg hgap)
    (hR : E 1 (cons e (fun _ => d)) (cons e (fun _ => leastFailParam hreg hgap)))
    (hmax : ∀ c, leastFailParam hreg hgap < c → ¬ E 1 (cons e (fun _ => d)) (cons e (fun _ => c))) :
    SelfReach (leastFailParam hreg hgap) :=
  leastFailParam_selfReach_of_upperPin hreg hgap
    ((upperPin_of_rowLength hed hdp hR hmax).below _)

/-- Any non-core protected boundary `ProtectedBelow z₀ d r t δ` is a `LowerPin`. -/
theorem lowerPin_of_protectedBelow {z₀ d r t δ : Ω}
    (PB : ProtectedBelow z₀ d r t δ) (hnc : ¬ Core r) : LowerPin r := by
  refine lowerPin_of_not_selfReach hnc ?_
  rintro ⟨-, hcof⟩
  obtain ⟨u, du, ur, hR⟩ := hcof d PB.low
  exact (lt_irrefl r) (PB.closed du ur hR)

/-- At the maximal accumulating limit `r_star` of `gap_maximal_protected_limit`,
`LowerPin r_star` holds unconditionally alongside `¬ ActiveLevel (o) d r_star`. -/
theorem lowerPin_of_gap_maximal_limit (hreg : OmegaRegular Ω)
    (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ (d t δ r_star a_star : Ω),
      ProtectedBelow (botElem hreg) d r_star t δ ∧
      ¬ ActiveLevel (botElem hreg) d r_star ∧
      LowerPin r_star ∧
      d < r_star ∧ r_star < a_star ∧ a_star < t := by
  obtain ⟨_, d, t, δ, r_star, _, a_star, hδ, -, U, -, -, hdr, hrt, -, PB, -, -, -, -, -,
    hNoAct, hra, hat, -, -, -, -, -⟩ := gap_maximal_protected_limit hreg Gap
  have hnc : ¬ Core r_star := by
    intro hc
    have hlt : r_star < coreLimit hreg :=
      ((hrt.trans U.base.bound).trans_le hδ).trans Gap
    exact (coreLimit_least hreg hc).not_gt hlt
  exact ⟨d, t, δ, r_star, a_star, PB, hNoAct, lowerPin_of_protectedBelow PB hnc,
    hdr, hra, hat⟩

/-! ### 2. Exact successor-parameter reduction (`q ⋖ p`) -/

/-- A successor point `q ⋖ p` cannot properly reach any `b > p`. -/
theorem not_reach_of_covBy {q p b : Ω} (hqp : q ⋖ p) (hpb : p < b) : ¬ Reach p b := by
  classical
  intro hR
  let F : Finset Ω := {q, p}
  have hlow : ∀ x ∈ F, x < b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hqp.lt.trans hpb
    · rw [Finset.mem_singleton.mp hx]; exact hpb
  obtain ⟨h, R⟩ := hR.respond F hlow
  have hqF : q ∈ F := Finset.mem_insert_self _ _
  have hpF : p ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hq : h q = q := R.fix q hqF hqp.lt
  have hmono : q < h p := hq ▸ R.mono q hqF p hpF hqp.lt
  have hbound : h p < p := R.bound p hpF
  exact hqp.2 hmono hbound

/-- If `q ⋖ p`, `E m u v`, `0 < i ≤ m`, `u (i - 1) = v (i - 1) = q`, and `u i = p`,
then `v i = p`. -/
theorem no_succ_left_of_fixed_prev {q p : Ω} (hqp : q ⋖ p) {m i : ℕ} {u v : ℕ → Ω}
    (hE : E m u v) (hi0 : 0 < i) (him : i ≤ m)
    (hu_prev : u (i - 1) = q) (hv_prev : v (i - 1) = q) (hu_i : u i = p) :
    v i = p := by
  classical
  have hle : p ≤ v i := hu_i ▸ hE.shape.le i him
  rcases hle.eq_or_lt with heq | hlt
  · exact heq.symm
  · exfalso
    rcases him.eq_or_lt with rfl | him_lt
    · let F : Finset Ω := {q, p}
      have hlow : ∀ x ∈ F, x < v i := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hqp.lt.trans hlt
        · rw [Finset.mem_singleton.mp hx]; exact hlt
      obtain ⟨h, R⟩ := hE.respond F hlow
      have hqF : q ∈ F := Finset.mem_insert_self _ _
      have hpF : p ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hq : h q = q := by
        have := R.pin (i - 1) (by omega) (hv_prev.symm ▸ hqF)
        rwa [hv_prev, hu_prev] at this
      have hmono : q < h p := hq ▸ R.mono q hqF p hpF hqp.lt
      have hbound : h p < p := hu_i ▸ R.bound p hpF
      exact hqp.2 hmono hbound
    · have hlt_top : v i < v m := hE.shape.right i m him_lt le_rfl
      let F : Finset Ω := {q, p, v i}
      have hlow : ∀ x ∈ F, x < v m := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hqp.lt.trans hlt).trans hlt_top
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hlt.trans hlt_top
          · rw [Finset.mem_singleton.mp hx]; exact hlt_top
      obtain ⟨h, R⟩ := hE.respond F hlow
      have hqF : q ∈ F := Finset.mem_insert_self _ _
      have hpF : p ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hvF : v i ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hq : h q = q := by
        have := R.pin (i - 1) (by omega) (hv_prev.symm ▸ hqF)
        rwa [hv_prev, hu_prev] at this
      have hvi : h (v i) = p := by
        have := R.pin i him hvF
        rwa [hu_i] at this
      have h1 : q < h p := hq ▸ R.mono q hqF p hpF hqp.lt
      have h2 : h p < p := hvi ▸ R.mono p hpF (v i) hvF hlt
      exact hqp.2 h1 h2

/-- If `q ⋖ p`, `E m u v`, `i ≤ m`, `u i = p`, and `q` has a pinning witness `V` strictly
below `v i`, then `v i = p`. -/
theorem no_succ_left_of_pin {q p : Ω} (hqp : q ⋖ p) {m i : ℕ} {u v : ℕ → Ω}
    (hE : E m u v) (him : i ≤ m) (hu_i : u i = p)
    {V : Finset Ω} (hqV : q ∈ V) (hVlt : ∀ x ∈ V, x < v i)
    (hpin : ∀ g, PosMap V g → q ≤ g q) :
    v i = p := by
  classical
  have hle : p ≤ v i := hu_i ▸ hE.shape.le i him
  rcases hle.eq_or_lt with heq | hlt
  · exact heq.symm
  · exfalso
    rcases him.eq_or_lt with rfl | him_lt
    · let F : Finset Ω := insert p V
      have hlow : ∀ x ∈ F, x < v i := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hlt
        · exact hVlt x hx
      obtain ⟨h, R⟩ := hE.respond F hlow
      have hVF : V ⊆ F := Finset.subset_insert _ _
      have hposV : PosMap V h :=
        ⟨fun x hx y hy => R.mono x (hVF hx) y (hVF hy),
         fun k a b hab inV => R.keep k a b hab fun j hj => ⟨hVF (inV j hj).1, hVF (inV j hj).2⟩⟩
      have hq : q ≤ h q := hpin h hposV
      have hmono : h q < h p := R.mono q (hVF hqV) p (Finset.mem_insert_self _ _) hqp.lt
      have hbound : h p < p := hu_i ▸ R.bound p (Finset.mem_insert_self _ _)
      exact hqp.2 (hq.trans_lt hmono) hbound
    · have hlt_top : v i < v m := hE.shape.right i m him_lt le_rfl
      let F : Finset Ω := insert (v i) (insert p V)
      have hlow : ∀ x ∈ F, x < v m := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hlt_top
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hlt.trans hlt_top
          · exact (hVlt x hx).trans hlt_top
      obtain ⟨h, R⟩ := hE.respond F hlow
      have hVF : V ⊆ F := fun x hx =>
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      have hpF : p ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hvF : v i ∈ F := Finset.mem_insert_self _ _
      have hposV : PosMap V h :=
        ⟨fun x hx y hy => R.mono x (hVF hx) y (hVF hy),
         fun k a b hab inV => R.keep k a b hab fun j hj => ⟨hVF (inV j hj).1, hVF (inV j hj).2⟩⟩
      have hq : q ≤ h q := hpin h hposV
      have hvi : h (v i) = p := by
        have := R.pin i him hvF
        rwa [hu_i] at this
      have h1 : q < h p := hq.trans_lt (R.mono q (hVF hqV) p hpF hqp.lt)
      have h2 : h p < p := hvi ▸ R.mono p hpF (v i) hvF hlt
      exact hqp.2 h1 h2

/-- If `FixedParam a q` and `Pin q` (with `NoMaxOrder Ω`), then `q` has a pinning witness
strictly below `a`. -/
theorem pin_witness_below_of_fixedParam [NoMaxOrder Ω] {a q : Ω}
    (hfp : FixedParam a q) (hpin : Pin q) :
    ∃ V' : Finset Ω, q ∈ V' ∧ (∀ x ∈ V', x < a) ∧ ∀ g, PosMap V' g → q ≤ g q := by
  classical
  obtain ⟨V, hqV, hV⟩ := hpin
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ insert a V, x < b := by
    obtain ⟨m, hm⟩ := (insert a V).exists_max_image id ⟨a, Finset.mem_insert_self _ _⟩
    obtain ⟨b, hb⟩ := exists_gt m
    exact ⟨b, fun x hx => (hm.2 x hx).trans_lt hb⟩
  have hab : a ≤ b := (hb a (Finset.mem_insert_self _ _)).le
  have hVb : ∀ x ∈ V, x < b := fun x hx => hb x (Finset.mem_insert_of_mem hx)
  obtain ⟨h, R⟩ := (hfp b hab).respond V (by simpa [cons] using hVb)
  have hq : h q = q := by
    simpa [cons] using R.pin 0 (Nat.zero_le _) (by simpa [cons] using hqV)
  let V' : Finset Ω := V.image h
  refine ⟨V', hq ▸ Finset.mem_image_of_mem h hqV, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hy
    simpa [cons] using R.bound x hxV
  · intro g hg
    have hcomp : PosMap V (g ∘ h) := by
      refine ⟨fun x hx y hy hxy => hg.mono _ (Finset.mem_image_of_mem h hx)
          _ (Finset.mem_image_of_mem h hy) (R.mono x hx y hy hxy),
        fun k u v huv inV => ?_⟩
      have h1 : E k (h ∘ u) (h ∘ v) := R.keep k u v huv inV
      have inV' : ∀ i ≤ k, (h ∘ u) i ∈ V' ∧ (h ∘ v) i ∈ V' := fun i hi =>
        ⟨Finset.mem_image_of_mem h (inV i hi).1, Finset.mem_image_of_mem h (inV i hi).2⟩
      exact hg.keep k (h ∘ u) (h ∘ v) h1 inV'
    have := hV (g ∘ h) hcomp
    simpa [Function.comp_apply, hq] using this

/-- **Exact snapped-map reduction for successor parameters (`q ⋖ p < a`)**:
assuming `FixedParam a q`, snapping any response `h` for `E 1 (q, a) (q, b)` at `p`
(`h' x := if x = p then p else h x`) automatically satisfies every `Response 1 (p, a) (p, b)`
condition except preserving rows with `u 0 < p < v m` in which `p` appears at an interior
index `0 < i ≤ m`. -/
theorem fixedParam_succ_of_interior_snap {a q p : Ω}
    (hqp : q ⋖ p) (hpa : p < a) (hfp : FixedParam a q)
    (hsnap : ∀ (b : Ω), a ≤ b → ∀ (F : Finset Ω), (∀ x ∈ F, x < b) →
      ∀ (h : Ω → Ω),
      Response 1 (cons q (fun _ => a)) (cons q (fun _ => b)) E E (insert q (insert p F)) h →
      ∀ (m : ℕ) (u v : ℕ → Ω), E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) →
        u 0 < p → p < v m → ((∃ i, 0 < i ∧ i ≤ m ∧ u i = p) ∨ (∃ i < m, v i = p)) →
        E m ((fun x => if x = p then p else h x) ∘ u)
            ((fun x => if x = p then p else h x) ∘ v)) :
    FixedParam a p := by
  classical
  intro b hab
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hpa
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hpa.trans_le hab
  · intro i hi
    rcases i with _ | i
    · exact le_rfl
    · exact hab
  let G : Finset Ω := insert q (insert p F)
  have hqG : q ∈ G := Finset.mem_insert_self _ _
  have hpG : p ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hFG : F ⊆ G := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hGlow : ∀ x ∈ G, x < b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hqp.lt.trans hpa).trans_le hab
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpa.trans_le hab
      · exact hlow x hx
  obtain ⟨h, R⟩ := (hfp b hab).respond G (by simpa [cons] using hGlow)
  have hq : h q = q := by
    simpa [cons] using R.pin 0 (Nat.zero_le _) (by simpa [cons] using hqG)
  have hfix_le_q : ∀ x ∈ G, x < p → h x = x := by
    intro x hx hxp
    rcases (hqp.le_of_lt hxp).lt_or_eq with hlt | rfl
    · exact R.fix x hx (by simpa [cons] using hlt)
    · exact hq
  have hp_le : p ≤ h p := by
    have hq_lt : q < h p := hq ▸ R.mono q hqG p hpG hqp.lt
    exact not_lt.mp (hqp.2 hq_lt)
  let h' : Ω → Ω := fun x => if x = p then p else h x
  have h'fix : ∀ x ∈ G, x < p → h' x = x := by
    intro x hx hxp
    simp only [h', if_neg hxp.ne]
    exact hfix_le_q x hx hxp
  refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxp : x = p
    · subst hxp
      have hyp : y ≠ x := hxy.ne'
      simp only [h', if_pos rfl, if_neg hyp]
      exact hp_le.trans_lt (R.mono x hpG y (hFG hy) hxy)
    · by_cases hyp : y = p
      · subst hyp
        simp only [h', if_neg hxp, if_pos rfl]
        rwa [hfix_le_q x (hFG hx) hxy]
      · simp only [h', if_neg hxp, if_neg hyp]
        exact R.mono x (hFG hx) y (hFG hy) hxy
  · intro x hx hxp
    exact h'fix x (hFG hx) (by simpa [cons] using hxp)
  · intro i hi hyF
    rcases i with _ | i
    · simp only [cons, h', if_pos rfl]
    · have hbF : b ∈ F := by simpa [cons] using hyF
      exact absurd (hlow b hbF) (lt_irrefl b)
  · intro x hx
    by_cases hxp : x = p
    · subst hxp
      simpa [cons, h'] using hpa
    · simp only [h', if_neg hxp]
      simpa [cons] using R.bound x (hFG hx)
  · intro m u v hE inF
    by_cases hhit : ∃ i ≤ m, u i = p ∨ v i = p
    · rcases le_or_gt (v m) p with hvm_le | hvm_gt
      · -- Every `u i ≤ v i ≤ v m ≤ p`, so `h'` fixes all `u i` and `v i` on `[0, m]`.
        refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · have hui_le : u i ≤ p :=
            ((hE.shape.le i hi).trans (by
              rcases hi.eq_or_lt with rfl | hlt
              · exact le_rfl
              · exact (hE.shape.right i m hlt le_rfl).le)).trans hvm_le
          rcases hui_le.lt_or_eq with hlt | heq
          · exact (h'fix _ (hFG (inF i hi).1) hlt).symm
          · simp [Function.comp_apply, h', heq]
        · have hvi_vm : v i ≤ v m := by
            rcases hi.eq_or_lt with rfl | hlt
            · exact le_rfl
            · exact (hE.shape.right i m hlt le_rfl).le
          have hvi_le : v i ≤ p := hvi_vm.trans hvm_le
          rcases hvi_le.lt_or_eq with hlt | heq
          · exact (h'fix _ (hFG (inF i hi).2) hlt).symm
          · simp [Function.comp_apply, h', heq]
      · rcases lt_trichotomy (u 0) p with hu0_lt | hu0_eq | hu0_gt
        · -- `u 0 < p < v m`: any hit is either `u i = p` (`0 < i ≤ m`) or `v i = p` (`i < m`).
          obtain ⟨i, hi, hEq⟩ := hhit
          have hcase : (∃ j, 0 < j ∧ j ≤ m ∧ u j = p) ∨ (∃ j < m, v j = p) := by
            rcases hEq with hui | hvi
            · left
              have hi0 : 0 < i := by
                rcases Nat.eq_zero_or_pos i with rfl | hpos
                · exact absurd hui hu0_lt.ne
                · exact hpos
              exact ⟨i, hi0, hi, hui⟩
            · right
              have him_lt : i < m := by
                rcases hi.eq_or_lt with rfl | hlt
                · exact absurd hvi hvm_gt.ne'
                · exact hlt
              exact ⟨i, him_lt, hvi⟩
          exact hsnap b hab F hlow h R m u v hE inF hu0_lt hvm_gt hcase
        · -- `u 0 = p`: `v 0 = p` by `not_reach_of_covBy`, then `E_lower_param` lowers `h p` to `p`.
          have hv0_eq : v 0 = p := by
            have hle0 : p ≤ v 0 := hu0_eq ▸ hE.shape.le 0 (Nat.zero_le m)
            rcases hle0.eq_or_lt with heq | hlt
            · exact heq.symm
            · exfalso
              have hR0 : Reach p (v 0) := by
                have hr := hE.restrict (m := 0) (φ := fun _ => 0)
                  (fun i j hij hj => by omega) rfl (Nat.zero_le m)
                exact hr.congr (fun _ _ => hu0_eq) (fun _ _ => rfl)
              exact not_reach_of_covBy hqp hlt hR0
          rcases m with _ | m'
          · refine (E.refl (n := 0) (x := fun _ => p) (fun _ _ hij hj => by omega)).congr
              (fun i hi => ?_) (fun i hi => ?_)
            · obtain rfl : i = 0 := Nat.le_zero.mp hi
              simp [Function.comp_apply, h', hu0_eq]
            · obtain rfl : i = 0 := Nat.le_zero.mp hi
              simp [Function.comp_apply, h', hv0_eq]
          · have hkeep : E (m' + 1) (h ∘ u) (h ∘ v) :=
              R.keep (m' + 1) u v hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩
            have hkeep' : E (m' + 1) (cons (h p) (fun j => (h ∘ u) (j + 1)))
                (cons (h p) (fun j => (h ∘ v) (j + 1))) := by
              refine hkeep.congr (fun i hi => ?_) (fun i hi => ?_)
              · rcases i with _ | i <;> simp [cons, Function.comp_apply, hu0_eq]
              · rcases i with _ | i <;> simp [cons, Function.comp_apply, hv0_eq]
            have hlowp := E_lower_param hp_le hkeep'
            refine hlowp.congr (fun i hi => ?_) (fun i hi => ?_)
            · rcases i with _ | i
              · simp [cons, Function.comp_apply, h', hu0_eq]
              · have hne : u (i + 1) ≠ p :=
                  (hu0_eq ▸ hE.shape.left 0 (i + 1) (Nat.zero_lt_succ i) hi).ne'
                simp [cons, Function.comp_apply, h', hne]
            · rcases i with _ | i
              · simp [cons, Function.comp_apply, h', hv0_eq]
              · have hne : v (i + 1) ≠ p :=
                  (hv0_eq ▸ hE.shape.right 0 (i + 1) (Nat.zero_lt_succ i) hi).ne'
                simp [cons, Function.comp_apply, h', hne]
        · -- `p < u 0`: every `u i, v i > p`, contradicting `hhit`.
          exfalso
          obtain ⟨i, hi, hEq⟩ := hhit
          have hui_gt : p < u i := by
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · exact hu0_gt
            · exact hu0_gt.trans (hE.shape.left 0 i hi0 hi)
          have hvi_gt : p < v i := hui_gt.trans_le (hE.shape.le i hi)
          rcases hEq with h1 | h2
          · exact hui_gt.ne' h1
          · exact hvi_gt.ne' h2
    · -- No `i ≤ m` has `u i = p` or `v i = p`: `h'` agrees with `h` on all `u i, v i`.
      push Not at hhit
      have hkeep : E m (h ∘ u) (h ∘ v) :=
        R.keep m u v hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩
      refine hkeep.congr (fun i hi => ?_) (fun i hi => ?_)
      · simp [Function.comp_apply, h', (hhit i hi).1]
      · simp [Function.comp_apply, h', (hhit i hi).2]

end LogicUnity.CrossRepo.GeminiEClosurePinAndSucc

open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms lowerPin_of_not_selfReach
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms leastFailParam_lowerPin_of_not_selfReach
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms leastFailParam_selfReach_of_upperPin
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms leastFailParam_selfReach_of_reachLength
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms leastFailParam_selfReach_of_rowLength
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms lowerPin_of_protectedBelow
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms lowerPin_of_gap_maximal_limit
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms not_reach_of_covBy
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms no_succ_left_of_fixed_prev
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms no_succ_left_of_pin
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms pin_witness_below_of_fixedParam
open LogicUnity.CrossRepo.GeminiEClosurePinAndSucc in
#print axioms fixedParam_succ_of_interior_snap

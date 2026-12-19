import LogicUnity.CrossRepo.JointPinsParamClosureEquiv

/-!
# JOINTPINS (`E` side): a two-sided pinning law for fixed parameters

`FixedParam a p` (`JointPinsStageOneParamThreshold`) says that `a` reflects every `b ≥ a`
with the parameter `p` (and everything below it) fixed.  For fixed `a` the parameters with
`FixedParam a p` form an initial segment (`FixedParam.mono_left`).  At `a = S_E` that segment is
everything below `S_E` exactly when `S_E = C_E`; otherwise it is `[0, p*)` with
`p* = leastFailParam` (`JointPinsParamClosureEquiv`).

Responses only preserve rows positively, so a least coordinate ("lower pin") only tells us
that a response moves `p` up, never that it keeps `p` in place.  An upper bound is a second,
independent kind of information: `p` is the *greatest* value of a coordinate in all
realizations of a demand whose parameters lie below `p`.  The basic example is a reach length:
if `Reach e p` and no `c > p` has `Reach e c`, every response that fixes `e` sends `p` to a
point that `e` reaches, so to a point `≤ p`.

Main results (ZFC, any well-order; no measure):

* `fixedParam_of_twoSidedPin`: if every `q < p` is a fixed parameter of `a`, and `p` is both a
  lower pin and an upper pin over parameters below `p` (each only among realizations lying
  below `a`), then `p` is a fixed parameter of `a`.  So the boundary of the initial segment
  `{p | FixedParam a p}` is never a two-sided pinned point.
* At `S_E` (`leastFailParam_not_twoSided`): if `S_E < C_E`, then the least failing parameter
  `p*` is not two-sided pinned.  Instances:
  * `upperPin_of_reachLength`: a reach length `p = max {c | Reach e c}` with `e < p` is an
    upper pin;
  * `upperPin_of_rowLength`: the length `p = max {c | E 1 (e, d) (e, c)}` of a width-one row
    with parameters `e < d < p` is an upper pin;
  * `lowerPin_of_covBy`: a successor `q ⋖ p` is a lower pin (parameter `q`);
  * `lowerPin_of_leastCoord`, `lowerPin_of_pinnedBelow`: a parameter-free least coordinate is a
    lower pin.
  Hence (`leastFailParam_not_reachLength_of_lowerPin`, `…_of_covBy`, `…_of_pinnedBelow`):
  when `S_E < C_E`, `p*` is not a reach length of a smaller point if it is a successor or a
  parameter-free least coordinate.
* `stageOne_eq_coreLimit_of_twoSided_or_relCut1`: `S_E = C_E` follows if every point strictly
  between the bottom and `S_E` is two-sided pinned below `S_E` or lies below a `RelCut1` cut
  `D ≤ S_E`.

What this does not do: it says nothing about points that are not upper pins.  No upper pin is
known for limits such as `ω` (informally: the positive facts of `ω` over finitely many smaller
parameters seem to hold at larger points too; this is not proved here).  Such points are the
ones the restart/cut engine (`RelCut`, `LowerCut`) handles, and `S_E = C_E` remains open.
-/

namespace LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is the least value of coordinate `i` among the realizations of a demand whose
parameters lie below `p`, counting only realizations with all points below `a`; and `p` is
attained (by a realization anywhere). -/
def LowerPinBelow (a p : Ω) : Prop :=
  ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
    (∃ v, RealizesParam Q v ∧ v i = p) ∧
      ∀ w, RealizesParam Q w → (∀ j, w j < a) → p ≤ w i

/-- `p` is the greatest value of coordinate `i` among the realizations below `a` of a demand
whose parameters lie below `p`; and `p` is attained (by a realization anywhere). -/
def UpperPinBelow (a p : Ω) : Prop :=
  ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
    (∃ v, RealizesParam Q v ∧ v i = p) ∧
      ∀ w, RealizesParam Q w → (∀ j, w j < a) → w i ≤ p

/-- The bound-free versions: the extremal property holds among all realizations. -/
def LowerPin (p : Ω) : Prop :=
  ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
    (∃ v, RealizesParam Q v ∧ v i = p) ∧ ∀ w, RealizesParam Q w → p ≤ w i

def UpperPin (p : Ω) : Prop :=
  ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
    (∃ v, RealizesParam Q v ∧ v i = p) ∧ ∀ w, RealizesParam Q w → w i ≤ p

theorem LowerPin.below {p : Ω} (h : LowerPin p) (a : Ω) : LowerPinBelow a p := by
  obtain ⟨k, Q, i, hv, hw⟩ := h
  exact ⟨k, Q, i, hv, fun w hwQ _ => hw w hwQ⟩

theorem UpperPin.below {p : Ω} (h : UpperPin p) (a : Ω) : UpperPinBelow a p := by
  obtain ⟨k, Q, i, hv, hw⟩ := h
  exact ⟨k, Q, i, hv, fun w hwQ _ => hw w hwQ⟩

/-- A response that fixes every parameter of `Q` maps a realization of `Q` lying in its
domain to a realization of `Q`. -/
theorem realizesParam_map {p : Ω} {k : ℕ} {Q : ParamDemand p k} {v : Fin k → Ω}
    (hv : RealizesParam Q v) {G : Finset Ω} {h : Ω → Ω}
    (sub : ∀ j, v j ∈ G)
    (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → h x < h y)
    (keep : ∀ m u w, E m u w → (∀ i ≤ m, u i ∈ G ∧ w i ∈ G) → E m (h ∘ u) (h ∘ w))
    (fixLow : ∀ x ∈ G, x < p → h x = x) :
    RealizesParam Q (h ∘ v) := by
  refine ⟨hv.1.map sub mono keep, fun j r hr => ?_⟩
  have hvj : v j = r.1 := hv.2 j r hr
  simp only [Function.comp_apply, hvj]
  exact fixLow _ (hvj ▸ sub j) r.2

/-- **Two-sided pinning law.**  If every `q < p` is a fixed parameter of `a`, `p < a`, some
point lies below `p`, and `p` is both a lower pin and an upper pin below `a` (over parameters
below `p`), then `p` is a fixed parameter of `a`.

The response for a parameter `q < p` (chosen as the largest test point below `p`) fixes all
test points below `p`; it sends the lower-pin witness to a realization below `a`, so it does
not move `p` down, and it sends the upper-pin witness to a realization below `a`, so it does not
move `p` up. -/
theorem fixedParam_of_twoSidedPin [NoMaxOrder Ω] {a p : Ω}
    (hfix : ∀ q < p, FixedParam a q) (hpa : p < a) (hq₀ : ∃ q₀, q₀ < p)
    (hlow : LowerPinBelow a p) (hup : UpperPinBelow a p) : FixedParam a p := by
  classical
  obtain ⟨q₀, hq₀p⟩ := hq₀
  obtain ⟨kL, QL, iL, ⟨vL, hvL, hvLi⟩, hLmin⟩ := hlow
  obtain ⟨kU, QU, iU, ⟨vU, hvU, hvUi⟩, hUmax⟩ := hup
  intro b hab
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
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
  -- the test set, enlarged by both witnesses, `p`, and `q₀`
  let G : Finset Ω :=
    insert q₀ (insert p (F ∪ (Finset.univ.image vL ∪ Finset.univ.image vU)))
  have hFG : F ⊆ G := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hpG : p ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq₀G : q₀ ∈ G := Finset.mem_insert_self _ _
  have hvLG (j : Fin (kL + 1)) : vL j ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem vL (Finset.mem_univ j)))))
  have hvUG (j : Fin (kU + 1)) : vU j ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem vU (Finset.mem_univ j)))))
  -- the largest test point below `p`
  let Low : Finset Ω := G.filter (· < p)
  have hLowne : Low.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀G, hq₀p⟩⟩
  let q : Ω := Low.max' hLowne
  have hqLow : q ∈ Low := Low.max'_mem hLowne
  have hqG : q ∈ G := (Finset.mem_filter.mp hqLow).1
  have hqp : q < p := (Finset.mem_filter.mp hqLow).2
  have hle_q : ∀ x ∈ G, x < p → x ≤ q := fun x hx hxp =>
    Low.le_max' x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
  -- a roof above everything
  obtain ⟨b', hb'⟩ : ∃ b', ∀ x ∈ insert a G, x < b' := by
    obtain ⟨m, hm⟩ := (insert a G).exists_max_image id ⟨a, Finset.mem_insert_self _ _⟩
    obtain ⟨b', hb'⟩ := exists_gt m
    exact ⟨b', fun x hx => (hm.2 x hx).trans_lt hb'⟩
  have hab' : a ≤ b' := (hb' a (Finset.mem_insert_self _ _)).le
  have hGb' : ∀ x ∈ G, x < b' := fun x hx => hb' x (Finset.mem_insert_of_mem hx)
  obtain ⟨h, rh⟩ := (hfix q hqp b' hab').respond G (by simpa [cons] using hGb')
  -- `h` fixes every test point below `p`
  have hfixLow : ∀ x ∈ G, x < p → h x = x := by
    intro x hx hxp
    rcases (hle_q x hx hxp).lt_or_eq with hlt | rfl
    · exact rh.fix x hx (by simpa [cons] using hlt)
    · simpa [cons] using rh.pin 0 (Nat.zero_le _) (by simpa [cons] using hx)
  have hbound : ∀ x ∈ G, h x < a := fun x hx => by simpa [cons] using rh.bound x hx
  -- `h` keeps `p`
  have hpL : p ≤ h p := by
    have hreal := realizesParam_map hvL hvLG rh.mono rh.keep hfixLow
    have := hLmin (h ∘ vL) hreal (fun j => hbound _ (hvLG j))
    simpa [Function.comp_apply, hvLi] using this
  have hpU : h p ≤ p := by
    have hreal := realizesParam_map hvU hvUG rh.mono rh.keep hfixLow
    have := hUmax (h ∘ vU) hreal (fun j => hbound _ (hvUG j))
    simpa [Function.comp_apply, hvUi] using this
  have hpp : h p = p := le_antisymm hpU hpL
  refine ⟨h, fun x hx y hy hxy => rh.mono x (hFG hx) y (hFG hy) hxy, ?_, ?_, ?_, ?_⟩
  · intro x hx hxp
    exact hfixLow x (hFG hx) (by simpa [cons] using hxp)
  · intro i hi hyF
    rcases i with _ | i
    · simpa [cons] using hpp
    · have : b ∈ F := by simpa [cons] using hyF
      exact absurd (by simpa [cons] using low b this) (lt_irrefl b)
  · intro x hx
    simpa [cons] using hbound x (hFG hx)
  · exact fun m u w hE inF =>
      rh.keep m u w hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩

/-! ### Instances of the two kinds of pins -/

/-- Two-point demand: coordinate `0` is the parameter `e`, and a single width-zero row from
coordinate `0` to coordinate `1` (so a realization is a pair `(e, c)` with `Reach e c`). -/
def reachDemand {p : Ω} (e : Set.Iio p) : ParamDemand p 2 :=
  (fun j => if j = 0 then some e else none,
    {⟨⟨0, by omega⟩, (fun _ => 0, fun _ => 1)⟩})

theorem realizesParam_reachDemand_iff {p : Ω} (e : Set.Iio p) (w : Fin 2 → Ω) :
    RealizesParam (reachDemand e) w ↔ w 0 = e.1 ∧ w 0 < w 1 ∧ Reach (w 0) (w 1) := by
  constructor
  · rintro ⟨⟨hmono, hrow⟩, hpar⟩
    have h0 : w 0 = e.1 := hpar 0 e (by simp [reachDemand])
    have hr := hrow _ (Finset.mem_singleton_self _)
    refine ⟨h0, hmono (show (0 : Fin 2) < 1 by decide), ?_⟩
    refine hr.congr (fun i hi => ?_) (fun i hi => ?_)
    · obtain rfl : i = 0 := Nat.le_zero.mp hi
      simp [padIdx]
    · obtain rfl : i = 0 := Nat.le_zero.mp hi
      simp [padIdx]
  · rintro ⟨h0, h01, hR⟩
    refine ⟨⟨?_, fun r hr => ?_⟩, fun j r hj => ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact h01
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    · rw [Finset.mem_singleton.mp hr]
      refine hR.congr (fun i hi => ?_) (fun i hi => ?_)
      · obtain rfl : i = 0 := Nat.le_zero.mp hi
        simp [padIdx]
      · obtain rfl : i = 0 := Nat.le_zero.mp hi
        simp [padIdx]
    · fin_cases j
      · simp only [reachDemand, Fin.zero_eta, if_true, Option.some.injEq] at hj
        subst hj; exact h0
      · simp [reachDemand] at hj

/-- **A reach length is an upper pin.**  If `e < p`, `Reach e p`, and `e` reaches nothing above
`p`, then `p` is the greatest second coordinate of the parameterized demand `(e, x)`,
`Reach e x`. -/
theorem upperPin_of_reachLength {e p : Ω} (hep : e < p) (hR : Reach e p)
    (hmax : ∀ c, p < c → ¬ Reach e c) : UpperPin p := by
  refine ⟨1, reachDemand ⟨e, hep⟩, 1, ⟨![e, p], ?_, rfl⟩, fun w hw => ?_⟩
  · exact (realizesParam_reachDemand_iff _ _).mpr ⟨rfl, hep, hR⟩
  · obtain ⟨h0, -, hR'⟩ := (realizesParam_reachDemand_iff _ _).mp hw
    by_contra hlt
    rw [not_le] at hlt
    have h0' : w 0 = e := h0
    rw [h0'] at hR'
    exact hmax _ hlt hR'

/-- Three-point demand: coordinates `0, 1` are the parameters `e < d`, and one width-one row
`E 1 (w 0, w 1) (w 0, w 2)`. -/
def rowDemand {p : Ω} (e d : Set.Iio p) : ParamDemand p 3 :=
  (fun j => if j = 0 then some e else if j = 1 then some d else none,
    {⟨⟨1, by omega⟩, (![0, 1], ![0, 2])⟩})

theorem realizesParam_rowDemand_iff {p : Ω} (e d : Set.Iio p) (w : Fin 3 → Ω) :
    RealizesParam (rowDemand e d) w ↔
      w 0 = e.1 ∧ w 1 = d.1 ∧ StrictMono w ∧
        E 1 (cons (w 0) (fun _ => w 1)) (cons (w 0) (fun _ => w 2)) := by
  constructor
  · rintro ⟨⟨hmono, hrow⟩, hpar⟩
    have h0 : w 0 = e.1 := hpar 0 e (by simp [rowDemand])
    have h1 : w 1 = d.1 := hpar 1 d (by simp [rowDemand])
    have hr := hrow _ (Finset.mem_singleton_self _)
    refine ⟨h0, h1, hmono, hr.congr (fun i hi => ?_) (fun i hi => ?_)⟩
    · have hi' : i ≤ 1 := hi
      rcases i with _ | i
      · simp [padIdx, cons]
      · obtain rfl : i = 0 := by omega
        simp [padIdx, cons]
    · have hi' : i ≤ 1 := hi
      rcases i with _ | i
      · simp [padIdx, cons]
      · obtain rfl : i = 0 := by omega
        simp [padIdx, cons]
  · rintro ⟨h0, h1, hmono, hR⟩
    refine ⟨⟨hmono, fun r hr => ?_⟩, fun j r hj => ?_⟩
    · rw [Finset.mem_singleton.mp hr]
      refine hR.congr (fun i hi => ?_) (fun i hi => ?_)
      · rcases i with _ | i
        · simp [padIdx, cons]
        · obtain rfl : i = 0 := by omega
          simp [padIdx, cons]
      · rcases i with _ | i
        · simp [padIdx, cons]
        · obtain rfl : i = 0 := by omega
          simp [padIdx, cons]
    · fin_cases j
      · simp only [rowDemand, Fin.zero_eta, if_true, Option.some.injEq] at hj
        subst hj; exact h0
      · simp only [rowDemand, Fin.mk_one, one_ne_zero, if_false, if_true,
          Option.some.injEq] at hj
        subst hj; exact h1
      · simp [rowDemand] at hj

/-- **The length of a width-one row with a fixed parameter is an upper pin.**  If `e < d < p`,
`E 1 (e, d) (e, p)`, and no `c > p` has `E 1 (e, d) (e, c)`, then `p` is the greatest third
coordinate of the demand `(e, d, x)`, `E 1 (e, d) (e, x)`, with parameters `e, d`. -/
theorem upperPin_of_rowLength {e d p : Ω} (hed : e < d) (hdp : d < p)
    (hR : E 1 (cons e (fun _ => d)) (cons e (fun _ => p)))
    (hmax : ∀ c, p < c → ¬ E 1 (cons e (fun _ => d)) (cons e (fun _ => c))) : UpperPin p := by
  refine ⟨2, rowDemand ⟨e, hed.trans hdp⟩ ⟨d, hdp⟩, 2, ⟨![e, d, p], ?_, rfl⟩, fun w hw => ?_⟩
  · refine (realizesParam_rowDemand_iff _ _ _).mpr ⟨rfl, rfl, ?_, hR⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> first
      | exact hed | exact hdp | exact hed.trans hdp
  · obtain ⟨h0, h1, -, hR'⟩ := (realizesParam_rowDemand_iff _ _ _).mp hw
    have h0' : w 0 = e := h0
    have h1' : w 1 = d := h1
    rw [h0', h1'] at hR'
    by_contra hlt
    rw [not_le] at hlt
    exact hmax _ hlt hR'

/-- Two-point demand with parameter `q` at coordinate `0` and no rows. -/
def succDemand {p : Ω} (q : Set.Iio p) : ParamDemand p 2 :=
  (fun j => if j = 0 then some q else none, ∅)

/-- **A successor is a lower pin** (parameter: its predecessor). -/
theorem lowerPin_of_covBy {q p : Ω} (hqp : q ⋖ p) : LowerPin p := by
  refine ⟨1, succDemand ⟨q, hqp.lt⟩, 1, ⟨![q, p], ⟨⟨?_, by simp [succDemand]⟩, ?_⟩, rfl⟩,
    fun w hw => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hqp.lt
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro j r hj
    fin_cases j
    · simp only [succDemand, Fin.zero_eta, if_true, Option.some.injEq] at hj
      subst hj; rfl
    · simp [succDemand] at hj
  · have h0 : w 0 = q := hw.2 0 ⟨q, hqp.lt⟩ (by simp [succDemand])
    have h01 : w 0 < w 1 := hw.1.1 (show (0 : Fin 2) < 1 by decide)
    rw [h0] at h01
    exact not_lt.mp (hqp.2 h01)

/-- **A parameter-free least coordinate is a lower pin.** -/
theorem lowerPin_of_leastCoord {k : ℕ} {D : PosDemand (k + 1)} {i : Fin (k + 1)} {p : Ω}
    (h : LeastCoord D i p) : LowerPin p := by
  refine ⟨k, (fun _ => none, D), i, ?_, fun w hw => h.2 w hw.1⟩
  obtain ⟨v, hv, hvi⟩ := h.1
  exact ⟨v, ⟨hv, fun _ _ hj => by simp at hj⟩, hvi⟩

theorem lowerPin_of_pinnedBelow {p : Ω} (h : PinnedBelow p) : LowerPin p := by
  obtain ⟨k, D, i, hlc⟩ := h
  exact lowerPin_of_leastCoord hlc

/-! ### At `S_E`: the least failing parameter is not two-sided pinned -/

/-- **If `S_E < C_E`, the least failing parameter `p*` is not both a lower and an upper pin
below `S_E`.** -/
theorem leastFailParam_not_twoSided (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ (LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap) ∧
        UpperPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨hL, hU⟩
  exact leastFailParam_not_fixedParam hreg hgap
    (fixedParam_of_twoSidedPin (fun q hq => fixedParam_of_lt_leastFailParam hreg hgap hq)
      (leastFailParam_lt_stageOne hreg hgap) ⟨_, botElem_lt_leastFailParam hreg hgap⟩ hL hU)

/-- If `S_E < C_E` and `p*` is a lower pin, then `p*` is not the reach length of a smaller
point. -/
theorem leastFailParam_not_reachLength_of_lowerPin (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hL : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    ¬ ∃ e < leastFailParam hreg hgap, Reach e (leastFailParam hreg hgap) ∧
        ∀ c, leastFailParam hreg hgap < c → ¬ Reach e c := by
  rintro ⟨e, hep, hR, hmax⟩
  exact leastFailParam_not_twoSided hreg hgap
    ⟨hL, (upperPin_of_reachLength hep hR hmax).below _⟩

/-- If `S_E < C_E` and `p*` is a successor, then `p*` is not the reach length of a smaller
point. -/
theorem leastFailParam_not_reachLength_of_covBy (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {q : Ω}
    (hq : q ⋖ leastFailParam hreg hgap) :
    ¬ ∃ e < leastFailParam hreg hgap, Reach e (leastFailParam hreg hgap) ∧
        ∀ c, leastFailParam hreg hgap < c → ¬ Reach e c :=
  leastFailParam_not_reachLength_of_lowerPin hreg hgap ((lowerPin_of_covBy hq).below _)

/-- If `S_E < C_E` and `p*` is pinned from below by a parameter-free demand, then `p*` is not the
reach length of a smaller point. -/
theorem leastFailParam_not_reachLength_of_pinnedBelow (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hP : PinnedBelow (leastFailParam hreg hgap)) :
    ¬ ∃ e < leastFailParam hreg hgap, Reach e (leastFailParam hreg hgap) ∧
        ∀ c, leastFailParam hreg hgap < c → ¬ Reach e c :=
  leastFailParam_not_reachLength_of_lowerPin hreg hgap ((lowerPin_of_pinnedBelow hP).below _)

/-- **Mixed covering criterion.**  `S_E = C_E` follows if every point strictly between the
bottom and `S_E` is either two-sided pinned below `S_E` or lies below a width-one restart cut
`D ≤ S_E`.  (Taking `D = S_E` for every point recovers `RelCut1 S_E → S_E = C_E`; the first
alternative lets stretches without restart cuts be covered point by point.) -/
theorem stageOne_eq_coreLimit_of_twoSided_or_relCut1 (hreg : OmegaRegular Ω)
    (hcov : ∀ p, botElem hreg < p → p < (iterCore hreg 1).1 →
      (LowerPinBelow (iterCore hreg 1).1 p ∧ UpperPinBelow (iterCore hreg 1).1 p) ∨
        ∃ D, p < D ∧ D ≤ (iterCore hreg 1).1 ∧ RelCut1 D) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  by_contra hne
  have hgap : (iterCore hreg 1).1 < coreLimit hreg :=
    lt_of_le_of_ne (iterCore_le_core hreg (coreLimit_isCore hreg) 1) hne
  rcases hcov _ (botElem_lt_leastFailParam hreg hgap) (leastFailParam_lt_stageOne hreg hgap) with
    h | ⟨D, hpD, hDS, hD⟩
  · exact leastFailParam_not_twoSided hreg hgap h
  · exact not_relCut1_of_gt_leastFailParam hreg hgap hpD hDS hD

end LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin

open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms fixedParam_of_twoSidedPin
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms upperPin_of_reachLength
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms lowerPin_of_covBy
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms lowerPin_of_leastCoord
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms leastFailParam_not_twoSided
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms leastFailParam_not_reachLength_of_lowerPin
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms leastFailParam_not_reachLength_of_covBy
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms leastFailParam_not_reachLength_of_pinnedBelow
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms stageOne_eq_coreLimit_of_twoSided_or_relCut1
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin in
#print axioms upperPin_of_rowLength

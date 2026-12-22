import LogicUnity.CrossRepo.RoadRankBNarrow
import LogicUnity.CrossRepo.RoadRankAChain
import LogicUnity.CrossRepo.BOPathProjectionUniform

/-!
# RANK (b): the display calibration is a question about row width

`t : Bare.Available`: full positive displays of every finite size exist in some ordinal image
systems (`Full` gives it).  `R = allRankSup`, `U = stableSup`, `bₙ = Bare.start t n`,
`w(n) = Bare.width t n`, `sup bₙ = Bare.stage t`.

* `calibrated_iff`, `calibrated_tapes`, `calibrated_iff_width`: the target `R = sup bₙ` in three
  equivalent forms.
* `unstable_refutes`: if `U < R` then one `bₙ` is above every rank.
* `Reaches n`: valid tapes whose rows have length at most `n` have ranks cofinal in `U`.
  `Reaches.refutes`: then `R < b_(n+2)`.  `calibrated_bounded`, `calibrated_not_reaches`:
  if `R = sup bₙ` then for every `n` the ranks of those tapes are bounded by `w(n) < R`.
  `never_reaches`: if no `n` reaches, then `R = U`.
* `Thin`: a supported base whose rows have length at most 6.  `base_below`,
  `height_le_first`: its first value above `C` and its Mixed height lie at or below the first
  point of every display of seven points, in every image system.  `height_lt_start`: they are
  below `b₇`.  `thin_eps`, `Thin.large`, `Thin.diag`, `thin_tower`, `thin_second`: the epsilon
  base, `largeRows`, the diagonal of RANK (a), its finite iterates and their limit are thin.
* `start_one`: `b₀ = 0` and `b₁ = 1`.
-/

namespace LogicUnity.CrossRepo.RoadRankB
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open LogicUnity.CrossRepo.BOPath.Interval
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open BOPath.Projection (calls rank_le_calls stableSup upper stable_below all_spectrum
  equal_of_width_bounds)
open JointPinsFullDemandReduction
open RoadRankA

variable {n : ℕ} {P : Pat} (t : Bare.Available)

/-! ### The target in equivalent forms -/

theorem calibrated_iff : allRankSup = Bare.stage t ↔ ∀ k, Bare.start t k < allRankSup := by
  constructor
  · intro e k
    rw [e]
    exact Bare.start_lt t k
  · intro h
    exact le_antisymm (Bare.lower t) (Ordinal.iSup_le fun k => (h k).le)

/-- `R = sup bₙ` iff every `bₙ` is at most the rank of a valid tape. -/
theorem calibrated_tapes : allRankSup = Bare.stage t ↔
    ∀ k, ∃ P a, Valid P ∧ HasRankRaw P a ∧ Bare.start t k ≤ a := by
  rw [calibrated_iff]
  constructor
  · intro h k
    obtain ⟨P, v, r⟩ := all_spectrum.mpr (h (k+1))
    exact ⟨P, _, v, r, (Bare.start_strict t (Nat.lt_succ_self k)).le⟩
  · intro h k
    obtain ⟨P, a, v, r, l⟩ := h (k+1)
    exact (Bare.start_strict t (Nat.lt_succ_self k)).trans_le
      (l.trans (all_spectrum.mp ⟨P, v, r⟩).le)

/-- `R = sup bₙ` iff `R` is additively principal and every bare width is below `R`. -/
theorem calibrated_iff_width : allRankSup = Bare.stage t ↔
    IsPrincipal (· + ·) allRankSup ∧ ∀ k, Bare.width t k < allRankSup := by
  constructor
  · intro e
    rw [e]
    exact ⟨Bare.principal t, Bare.width_lt t⟩
  · rintro ⟨p, b⟩
    refine le_antisymm (Bare.lower t) (Bare.stage_le t p ?_ b)
    exact (one_lt_omega0.trans ((omega0_lt_epsilon 0).trans epsilon_lt)).trans_le stable_below

theorem calibrated_stable (e : allRankSup = Bare.stage t) : allRankSup = stableSup :=
  collapse (by rw [e]; exact Bare.principal t)

/-- In the unstable alternative of A-R2047 one display start is above every rank. -/
theorem unstable_refutes (h : stableSup < allRankSup) : ∃ k, allRankSup < Bare.start t k :=
  Ordinal.lt_iSup_iff.mp
    ((Bare.lower t).lt_of_ne fun e => h.ne (calibrated_stable t e).symm)

/-! ### Row width -/

/-- The valid tapes whose rows have length at most `n` have ranks cofinal in the stable
supremum. -/
def Reaches (n : ℕ) : Prop :=
  ∀ x < stableSup, ∃ P a, Valid P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧ HasRankRaw P a ∧ x < a

theorem Reaches.width (h : Reaches n) (hn : 2 ≤ n) : stableSup ≤ Bare.width t n := by
  by_contra! l
  obtain ⟨P, a, w, nar, r, lt⟩ := h _ l
  exact (lt.trans ((rank_le_calls r).trans_lt (narrow_width t hn w nar))).false

/-- **One cofinal width refutes the calibration**: `b_(n+2)` is above every rank. -/
theorem Reaches.refutes (h : Reaches n) (hn : 2 ≤ n) : allRankSup < Bare.start t (n+2) := by
  have a := h.width t hn
  have b : stableSup ≤ Bare.width t (n+1) := a.trans (Bare.width_mono t (Nat.le_succ n))
  have c : stableSup ≤ Bare.start t (n+1) := a.trans (width_le_start t n)
  have e : (ε₀ : O) < 1 + stableSup := epsilon_lt.trans_le le_add_self
  have s : Bare.start t (n+2) = Bare.start t (n+1) + 1 + Bare.width t (n+1) := by
    rw [Bare.start]; rfl
  calc allRankSup ≤ stableSup + ε₀ := upper
    _ < stableSup + (1 + stableSup) := (isNormal_add_right _).strictMono e
    _ = stableSup + 1 + stableSup := (add_assoc _ _ _).symm
    _ ≤ Bare.start t (n+1) + 1 + Bare.width t (n+1) := add_le_add (add_le_add c le_rfl) b
    _ = Bare.start t (n+2) := s.symm

/-- If the calibration holds, each width is bounded strictly below `R`, by the bare width. -/
theorem calibrated_bounded (e : allRankSup = Bare.stage t) (hn : 2 ≤ n) :
    Bare.width t n < allRankSup ∧
      ∀ P a, Valid P → (∀ r ∈ P, r.1.length ≤ n) → HasRankRaw P a → a < Bare.width t n :=
  ⟨by rw [e]; exact Bare.width_lt t n,
    fun _ _ w nar r => (rank_le_calls r).trans_lt (narrow_width t hn w nar)⟩

theorem calibrated_not_reaches (e : allRankSup = Bare.stage t) (hn : 2 ≤ n) : ¬Reaches n := by
  intro h
  have l := (h.refutes t hn).trans (Bare.start_lt t (n+2))
  rw [e] at l
  exact l.false

/-- If no width is cofinal, the stable and the full rank suprema agree. No display hypothesis. -/
theorem never_reaches (h : ∀ n, ¬Reaches n) : allRankSup = stableSup := by
  apply equal_of_width_bounds
  intro n
  have k := h n
  unfold Reaches at k
  push Not at k
  obtain ⟨x, l, b⟩ := k
  exact ⟨x, l, fun P a v _ nar r => b P a v nar r⟩

/-! ### Every supported base with rows of length at most 6 -/

/-- All rows of the template have length at most 6. -/
def Thin (T : ℕ → Pat) : Prop := ∀ j, ∀ r ∈ T j, r.1.length ≤ 6

/-- All appended rows of a tail change have length at most 6. -/
def ThinOp (Φ : TailOp) : Prop := ∀ j q, ∀ r ∈ Φ.rows j q, r.1.length ≤ 6

theorem node_len (p j : ℕ) : (nodeRow p j).1.length ≤ 6 := by
  unfold nodeRow
  split <;> simp

theorem thin_eps : Thin epsStep := by
  intro j r m
  simp only [epsStep, List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with rfl | rfl
  · simp [BOGainMultiplication.stub]
  · exact node_len _ _

theorem ThinOp.op {Φ : TailOp} (h : ThinOp Φ) {T : ℕ → Pat} (k : Thin T) : Thin (Φ.op T) := by
  intro j r m
  rcases List.mem_append.mp m with m | m
  · exact k j r m
  · exact h _ _ r m

theorem thin_large : ThinOp large := by
  intro j q r m
  change r ∈ RoadRankA.tail j q at m
  simp only [RoadRankA.tail, List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact node_len _ _
    | simp [back, readAt]

theorem ThinOp.diag {Φ : TailOp} (h : ThinOp Φ) : ThinOp Φ.diag := by
  intro j q r m
  rcases List.mem_append.mp m with m | m
  · exact h j q r m
  · rw [List.mem_singleton.mp m]
    exact node_len _ _

theorem Thin.large {T : ℕ → Pat} (k : Thin T) : Thin (largeRows T) := by
  rw [← large_op]
  exact thin_large.op k

theorem Thin.lifted {T : ℕ → Pat} (k : Thin T) (m : ℕ) :
    Thin (PointerCover.Stack.lifted T m) := by
  induction m with
  | zero => exact k
  | succ m ih =>
    rw [show PointerCover.Stack.lifted T (m+1) = largeRows (PointerCover.Stack.lifted T m) from
      Function.iterate_succ_apply' _ _ _]
    exact ih.large

theorem Thin.diag {T : ℕ → Pat} (k : Thin T) : Thin (diagRows T) := by
  rw [diagRows_eq]
  exact thin_large.diag.op k

theorem thin_tower : ∀ k, ThinOp (RoadRankA.tower k)
  | 0 => thin_large
  | k+1 => (thin_tower k).diag

theorem thin_second : ThinOp second := by
  intro j q r m
  change r ∈ RoadRankA.tail j q ++ [nodeRow q (q+6)] ++ [nodeRow (q+6) (q+6+1)] at m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · exact thin_large j q r m
    · rw [List.mem_singleton.mp m]
      exact node_len _ _
  · rw [List.mem_singleton.mp m]
    exact node_len _ _

theorem stem_len : ∀ r ∈ stem, r.1.length ≤ 6 := by decide

theorem factor_len : ∀ r ∈ factorRows, r.1.length ≤ 6 := by decide

variable {T : ℕ → Pat} {F : O → O} {U : ImageSys O} {v : Fin (6+1) → O}

/-- **The first value of a thin supported base above `C` is below the first point of every
display of seven points.** -/
theorem base_below (g : Jumps T F) (k : Thin T) (d : Displays U v) :
    nextOf F coreBound < v 0 := by
  have b := g.step factor_block core_power (by decide)
  have nar : ∀ r ∈ stem ++ (factorRows ++ T (slot factorRows)), r.1.length ≤ 6 := by
    intro r m
    rcases List.mem_append.mp m with m | m
    · exact stem_len r m
    rcases List.mem_append.mp m with m | m
    · exact factor_len r m
    · exact k _ r m
  exact (rank_le_calls b.rank).trans_lt (narrow_calls d (by decide) b.root.valid nar)

/-- **The Mixed height of a thin supported base is at or below the first point of every
display of seven points.** -/
theorem height_le_first (g : Jumps T F) (k : Thin T) (d : Displays U v) : height F ≤ v 0 :=
  Ordinal.iSup_le fun m => (base_below (support g m).large (k.lifted m).large d).le

theorem first_lt_start {u : Fin (6+1) → O} (d : Displays U u)
    (e : u (Fin.last 6) ≤ Bare.width t 6) : u 0 < Bare.start t 7 :=
  ((d.1 (show (0 : Fin 7) < Fin.last 6 by decide)).trans_le e).trans_le (width_le_start t 6)

/-- The Mixed height of a thin supported base is below `b₇`. -/
theorem height_lt_start (g : Jumps T F) (k : Thin T) : height F < Bare.start t 7 := by
  obtain ⟨_, _, u, d, e⟩ := Bare.fits_width t 6
  exact (height_le_first g k d).trans_lt (first_lt_start t d e)

/-- The first value above `C` of a thin supported base is below `b₇`. -/
theorem base_lt_start (g : Jumps T F) (k : Thin T) : nextOf F coreBound < Bare.start t 7 := by
  obtain ⟨_, _, u, d, e⟩ := Bare.fits_width t 6
  exact (base_below g k d).trans (first_lt_start t d e)

/-- `H`, the height over the diagonal base, every finite iterate of the diagonal and their
limit, at the epsilon base, are all below `b₇`. -/
theorem known_below :
    height (fun x : O => ε_ x) < Bare.start t 7 ∧
    height (diagOn fun x : O => ε_ x) < Bare.start t 7 ∧
    (∀ k, nextOf ((RoadRankA.tower k).on fun x : O => ε_ x) coreBound < Bare.start t 7) ∧
    nextOf (second.on fun x : O => ε_ x) coreBound < Bare.start t 7 :=
  ⟨height_lt_start t epsilon_jump thin_eps,
    height_lt_start t (diag_jumps epsilon_jump) thin_eps.diag,
    fun k => base_lt_start t ((tower_sound k).jumps epsilon_jump) ((thin_tower k).op thin_eps),
    base_lt_start t (second_sound.jumps epsilon_jump) (thin_second.op thin_eps)⟩

/-! ### The first two starts -/

/-- The image system with no facts. -/
noncomputable def emptySys : ImageSys O :=
  ImageSys.ofNoSuitable ⟨fun _ _ => False, fun _ _ _ f => f.elim, fun _ _ _ _ _ _ f => f.elim⟩
    (fun _ _ f => f.elim)

theorem width_zero : Bare.width t 0 = 0 := by
  apply le_antisymm _ zero_le
  refine Bare.width_le t (T := emptySys) ⟨fun _ _ _ f => f.elim, fun _ => 0, ⟨?_, ?_⟩, le_rfl⟩
  · intro a b l
    have := b.2
    simp only [Fin.lt_def] at l
    omega
  · intro r m
    obtain ⟨p, q, s⟩ := mem_fullFactDemand_iff.mp m
    have c : r.1.length ≤ Fintype.card (Fin (0+1)) :=
      List.Nodup.length_le_card (p.imp fun h => h.ne)
    simp at c
    omega

/-- `b₀ = 0` and `b₁ = 1`. -/
theorem start_one : Bare.start t 0 = 0 ∧ Bare.start t 1 = 1 := by
  refine ⟨rfl, ?_⟩
  rw [Bare.start, width_zero]
  change Bare.start t 0 + 1 + 0 = 1
  simp [Bare.start]

end LogicUnity.CrossRepo.RoadRankB

#print axioms LogicUnity.CrossRepo.RoadRankB.calibrated_iff
#print axioms LogicUnity.CrossRepo.RoadRankB.calibrated_tapes
#print axioms LogicUnity.CrossRepo.RoadRankB.calibrated_iff_width
#print axioms LogicUnity.CrossRepo.RoadRankB.calibrated_stable
#print axioms LogicUnity.CrossRepo.RoadRankB.unstable_refutes
#print axioms LogicUnity.CrossRepo.RoadRankB.Reaches.width
#print axioms LogicUnity.CrossRepo.RoadRankB.Reaches.refutes
#print axioms LogicUnity.CrossRepo.RoadRankB.calibrated_bounded
#print axioms LogicUnity.CrossRepo.RoadRankB.calibrated_not_reaches
#print axioms LogicUnity.CrossRepo.RoadRankB.never_reaches
#print axioms LogicUnity.CrossRepo.RoadRankB.base_below
#print axioms LogicUnity.CrossRepo.RoadRankB.height_le_first
#print axioms LogicUnity.CrossRepo.RoadRankB.height_lt_start
#print axioms LogicUnity.CrossRepo.RoadRankB.base_lt_start
#print axioms LogicUnity.CrossRepo.RoadRankB.known_below
#print axioms LogicUnity.CrossRepo.RoadRankB.start_one

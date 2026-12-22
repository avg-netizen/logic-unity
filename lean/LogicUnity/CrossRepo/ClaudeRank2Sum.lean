import LogicUnity.CrossRepo.ClaudeRank2Linked
import LogicUnity.CrossRepo.RawIsolatedProduct
import LogicUnity.CrossRepo.RoadmapCone
import LogicUnity.CrossRepo.RoadRankBDecide
import LogicUnity.CrossRepo.BOPathProjectionDepth

/-!
# RANK: the stable supremum is closed under addition

Claude, 2026-12-21.  `lam P` is the linked copy of `OpusRankWidthLinked` (here
`ClaudeRank2Linked`).  Its rows after the two base rows, `body P`, are isolated, so they can be
attached above any valid stable tape and add their rank exactly (`RawIsolatedProduct`).

* `sum_tape`: from a valid stable tape `U` of rank `b` and a valid stable tape `P` of rank `a`
  whose linked copy has rank `c`: a valid stable tape of rank `b + c ≥ b + a`, with no row
  longer than the rows of `U` and of `lam P`.
* `stable_add`, `stable_principal`: if linked tapes over the stem are ranked, the supremum `U`
  of the ranks of valid stable tapes is closed under addition.  `stable_mul_omega`: and under
  `x ↦ x·ω`.
* `narrow_add`, `narrow_principal`: the same for `narrowSup n`, `6 ≤ n`, from rank existence
  for linked tapes of row length at most `n`.
* `principal_iff`: under the same hypothesis the supremum `R` of all ranks is additively
  principal iff `R = U`.
* `stable_add_iso`, `iso_add`, `iso_principal`, `isoTop_eq`: with no hypothesis at all, adding
  the rank of a stable tape whose rows after the base are isolated to a stable rank gives a
  stable rank, and at every row length the supremum of the ranks of such tapes is closed
  under addition; under the hypothesis above that supremum, over all row lengths, is `U`.
* `ranked_of_available`, `available_principal`, `calibrated_iff_stable`: displays of every
  finite size give the hypothesis, and then `R = sup bₙ` iff `R = U` and every bare width is
  below `U`.
Where a hypothesis appears it is rank existence only; displays are used in the last item only.
-/

namespace LogicUnity.CrossRepo.ClaudeRank2Sum
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open ReflectionCertificates ReflectionCompletion
open LogicUnity.CrossRepo.BOPath.Interval
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableCopy RawFrozenSuffixCopy RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product
open BOPath.Projection (stableSup below_stable stable_spectrum stable_below basic_profile)
open JointPinsFullDemandReduction
open RoadRankB RoadRankC ClaudeRank2Linked
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P U : Pat} {a b c x y : O} {n : ℕ}

/-- The rows of the linked copy after the two base rows. -/
def body (P : Pat) : Pat := Above.leaf ++ P.map la

theorem lam_body (P : Pat) : lam P = base ++ body P := by
  simp [lam, stem, body, List.append_assoc]

theorem body_pos (P : Pat) : 0 < (body P).length := by simp [body, Above.leaf]

theorem body_isolated (v : Valid P) : Isolated (body P) := by
  intro r m
  rcases List.mem_append.mp m with h | h
  · have e : r = ([0,1,2]++[3,4],2) := by simpa [Above.leaf, nodeRow] using h
    rw [e]
    exact .root rfl (by intro z hz; simp at hz; omega)
  · exact (lam_linked v r h).shell

theorem body_mem {r : Row×ℕ} (m : r ∈ body P) : r ∈ lam P := by
  rw [lam_body]
  exact List.mem_append_right _ m

/-- A valid stable tape `U` of rank `b`, and a valid stable tape `P` of rank `a` whose linked
copy has rank `c`: the linked copy attached above `U` is valid and stable of rank `b + c`,
which is at least `b + a`. -/
theorem sum_tape (u : Valid U) (su : Stable U) (ru : HasRankRaw U b)
    (v : Valid P) (st : Stable P) (rp : HasRankRaw P a) (rl : HasRankRaw (lam P) c) :
    Valid (inflate U (body P)) ∧ Stable (inflate U (body P)) ∧
      HasRankRaw (inflate U (body P)) (b + c) ∧ b + a ≤ b + c := by
  have vl : Valid (base ++ body P) := by rw [← lam_body]; exact lam_valid v
  have sl : Stable (base ++ body P) := by rw [← lam_body]; exact lam_stable v st
  have rl' : HasRankRaw (base ++ body P) c := by rw [← lam_body]; exact rl
  obtain ⟨d, dc, rd⟩ := le_lam v st rl
  have e : a = d := hasRankRaw_unique rp rd
  refine ⟨inflate_valid u vl, stable_after_copy vl sl u.starts su,
    add_isolated u su vl (body_isolated v) ru rl', ?_⟩
  exact add_le_add le_rfl (e ▸ dc)

theorem sum_width (wu : ∀ r ∈ U, r.1.length ≤ n) (wl : ∀ r ∈ lam P, r.1.length ≤ n) :
    ∀ r ∈ inflate U (body P), r.1.length ≤ n := by
  intro r m
  rcases List.mem_append.mp m with h | h
  · exact wu r h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    simpa [mapRow] using wl s (body_mem hs)

/-- Rank existence for the linked tapes over the stem. -/
def LinkedRanked : Prop :=
  ∀ W, Linked W → Valid (stem++W) → Stable (stem++W) → Ranked (stem++W)

/-- The same for rows of length at most `n`. -/
def LinkedRankedAt (n : ℕ) : Prop :=
  ∀ W, Linked W → Valid (stem++W) → Stable (stem++W) → (∀ r ∈ stem++W, r.1.length ≤ n) →
    Ranked (stem++W)

theorem LinkedRanked.at (H : LinkedRanked) (n : ℕ) : LinkedRankedAt n :=
  fun W l v s _ => H W l v s

/-- **Addition.**  If linked tapes are ranked, the stable supremum is closed under addition. -/
theorem stable_add (H : LinkedRanked) (hx : x < stableSup) (hy : y < stableSup) :
    x + y < stableSup := by
  obtain ⟨U, u, su, ru⟩ := stable_spectrum.mpr hx
  obtain ⟨P, v, st, rp⟩ := stable_spectrum.mpr hy
  obtain ⟨c, rl⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st)
  obtain ⟨vt, stt, rt, le⟩ := sum_tape u su ru v st rp rl
  exact le.trans_lt (below_stable vt stt rt)

theorem stable_principal (H : LinkedRanked) : IsPrincipal (· + ·) stableSup :=
  fun _ _ hx hy => stable_add H hx hy

/-- If linked tapes are ranked, the stable supremum is closed under `x ↦ x·ω`. -/
theorem stable_mul_omega (H : LinkedRanked) (hx : x < stableSup) : x * ω < stableSup := by
  obtain ⟨P, v, st, rp⟩ := stable_spectrum.mpr hx
  obtain ⟨c, rl⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st)
  obtain ⟨d, dc, rd⟩ := le_lam v st rl
  have e : x = d := hasRankRaw_unique rp rd
  have k : RoadmapCone.Block (body P) c :=
    ⟨body_pos P, by rw [← lam_body]; exact lam_valid v, by rw [← lam_body]; exact lam_stable v st,
      body_isolated v, by rw [← lam_body]; exact rl⟩
  have w := k.wraps
  exact (mul_le_mul' (e ▸ dc) le_rfl).trans_lt (below_stable w.ok w.st w.rank)

/-- **Addition at a fixed row length.**  For `6 ≤ n`, if linked tapes with rows of length at
most `n` are ranked, `narrowSup n` is closed under addition. -/
theorem narrow_add (six : 6 ≤ n) (H : LinkedRankedAt n) (hx : x < narrowSup n)
    (hy : y < narrowSup n) : x + y < narrowSup n := by
  obtain ⟨a, ⟨U, u, su, wu, ru⟩, xa⟩ := exists_lt_of_lt_csSup' hx
  obtain ⟨b, ⟨P, v, st, wp, rp⟩, yb⟩ := exists_lt_of_lt_csSup' hy
  have wl := lam_width six wp
  obtain ⟨c, rl⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st) wl
  obtain ⟨vt, stt, rt, le⟩ := sum_tape u su ru v st rp rl
  have top : a + c ≤ narrowSup n :=
    le_csSup ⟨_, narrow_upper n⟩ ⟨_, vt, stt, sum_width wu wl, rt⟩
  calc x + y ≤ a + y := add_le_add xa.le le_rfl
    _ < a + b := (add_lt_add_iff_left a).mpr yb
    _ ≤ a + c := le
    _ ≤ narrowSup n := top

theorem narrow_principal (six : 6 ≤ n) (H : LinkedRankedAt n) :
    IsPrincipal (· + ·) (narrowSup n) :=
  fun _ _ hx hy => narrow_add six H hx hy

/-- Under rank existence for linked tapes, the supremum of all ranks is additively principal
exactly when it equals the stable supremum. -/
theorem principal_iff (H : LinkedRanked) :
    IsPrincipal (· + ·) allRankSup ↔ allRankSup = stableSup :=
  ⟨collapse, fun e => by rw [e]; exact stable_principal H⟩

/-! ### Without any hypothesis: tapes whose rows after the base are isolated -/

/-- Ranks of the valid stable tapes `base ++ D` with `D` isolated and rows of length at most `n`. -/
def isoRanks (n : ℕ) : Set O :=
  {a | ∃ D, Isolated D ∧ Valid (base++D) ∧ Stable (base++D) ∧ (∀ r ∈ base++D, r.1.length ≤ n) ∧
    HasRankRaw (base++D) a}

/-- The same at every row length. -/
def isoAll : Set O :=
  {a | ∃ D, Isolated D ∧ Valid (base++D) ∧ Stable (base++D) ∧ HasRankRaw (base++D) a}

noncomputable def isoSup (n : ℕ) : O := sSup (isoRanks n)
noncomputable def isoTop : O := sSup isoAll

theorem iso_upper (n : ℕ) : stableSup ∈ upperBounds (isoRanks n) :=
  fun _ ⟨_, _, v, s, _, r⟩ => BOPath.Projection.stable_le v s r

theorem isoAll_upper : stableSup ∈ upperBounds isoAll :=
  fun _ ⟨_, _, v, s, r⟩ => BOPath.Projection.stable_le v s r

theorem isoTop_le : isoTop ≤ stableSup := csSup_le' isoAll_upper

/-- Attaching an isolated ranked tape above a valid stable tape adds its rank. -/
theorem attach {D : Pat} (u : Valid U) (su : Stable U) (ru : HasRankRaw U b)
    (iso : Isolated D) (v : Valid (base++D)) (s : Stable (base++D)) (r : HasRankRaw (base++D) a) :
    Valid (inflate U D) ∧ Stable (inflate U D) ∧ HasRankRaw (inflate U D) (b + a) :=
  ⟨inflate_valid u v, stable_after_copy v s u.starts su, add_isolated u su v iso ru r⟩

theorem inflate_base (D' D : Pat) :
    inflate (base++D') D = base ++ (D' ++ Lift D'.length D) := by
  simp [inflate, base]

theorem lift_isolated {D : Pat} (iso : Isolated D) (d : ℕ) : Isolated (Lift d D) := by
  intro r m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp m
  exact BOReactivatedPointer.shell_shift (iso s hs) le_rfl

/-- **Addition, no hypothesis.**  Adding a rank of an isolated tape to a stable rank gives a
stable rank. -/
theorem stable_add_iso (hx : x < stableSup) (hy : y < isoTop) : x + y < stableSup := by
  obtain ⟨U, u, su, ru⟩ := stable_spectrum.mpr hx
  obtain ⟨a, ⟨D, iso, v, s, r⟩, ya⟩ := exists_lt_of_lt_csSup' hy
  obtain ⟨vt, stt, rt⟩ := attach u su ru iso v s r
  exact ((add_lt_add_iff_left x).mpr ya).trans (below_stable vt stt rt)

/-- **Addition, no hypothesis.**  At every row length the supremum of the ranks of isolated
stable tapes is closed under addition. -/
theorem iso_add (hx : x < isoSup n) (hy : y < isoSup n) : x + y < isoSup n := by
  obtain ⟨a, ⟨D', iso', v', s', w', r'⟩, xa⟩ := exists_lt_of_lt_csSup' hx
  obtain ⟨b, ⟨D, iso, v, s, w, r⟩, yb⟩ := exists_lt_of_lt_csSup' hy
  obtain ⟨vt, stt, rt⟩ := attach v' s' r' iso v s r
  have wt : ∀ t ∈ inflate (base++D') D, t.1.length ≤ n := by
    intro t m
    rcases List.mem_append.mp m with h | h
    · exact w' t h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simpa [mapRow] using w q (List.mem_append_right _ hq)
  rw [inflate_base] at vt stt rt wt
  have top : a + b ≤ isoSup n :=
    le_csSup ⟨_, iso_upper n⟩
      ⟨_, isolated_append iso' (lift_isolated iso _), vt, stt, wt, rt⟩
  calc x + y ≤ a + y := add_le_add xa.le le_rfl
    _ < a + b := (add_lt_add_iff_left a).mpr yb
    _ ≤ isoSup n := top

theorem iso_principal (n : ℕ) : IsPrincipal (· + ·) (isoSup n) :=
  fun _ _ hx hy => iso_add hx hy

/-- If linked tapes are ranked, isolated tapes already give the whole stable supremum. -/
theorem isoTop_eq (H : LinkedRanked) : isoTop = stableSup := by
  apply le_antisymm isoTop_le
  apply Ordinal.iSup_le
  rintro ⟨P, v, st, a, r⟩
  rw [RawNumericLeaves.value_eq r]
  obtain ⟨c, rl⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st)
  obtain ⟨d, dc, rd⟩ := le_lam v st rl
  rw [hasRankRaw_unique r rd]
  refine dc.trans (le_csSup ⟨_, isoAll_upper⟩ ⟨body P, body_isolated v, ?_, ?_, ?_⟩)
  · rw [← lam_body]; exact lam_valid v
  · rw [← lam_body]; exact lam_stable v st
  · rw [← lam_body]; exact rl

/-! ### With displays -/

/-- Displays of every finite size give a rank to every valid tape. -/
theorem ranked_of_available (t : Bare.Available) (v : Valid P) : Ranked P := by
  obtain ⟨T, w, d⟩ := t (P.length+2)
  obtain ⟨θ, c, _⟩ := narrow_cert d (by omega) v (basic_profile v).width
  exact ranked_of_imageCert T v c

theorem available_linked (t : Bare.Available) : LinkedRanked :=
  fun _ _ v _ => ranked_of_available t v

theorem available_principal (t : Bare.Available) : IsPrincipal (· + ·) stableSup :=
  stable_principal (available_linked t)

/-- With displays of every finite size: `R = sup bₙ` iff `R = U` and every bare width is
below `U`.  The clause "`R` is additively principal" of `calibrated_iff_width` is `R = U`. -/
theorem calibrated_iff_stable (t : Bare.Available) : allRankSup = Bare.stage t ↔
    allRankSup = stableSup ∧ ∀ k, Bare.width t k < stableSup := by
  constructor
  · intro e
    have s := calibrated_stable t e
    refine ⟨s, fun k => ?_⟩
    rw [← s, e]
    exact Bare.width_lt t k
  · rintro ⟨s, b⟩
    rw [calibrated_iff_width]
    refine ⟨(principal_iff (available_linked t)).mpr s, fun k => ?_⟩
    rw [s]
    exact b k

end LogicUnity.CrossRepo.ClaudeRank2Sum

#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.sum_tape
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.stable_add
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.stable_principal
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.stable_mul_omega
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.narrow_add
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.narrow_principal
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.principal_iff
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.stable_add_iso
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.iso_add
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.iso_principal
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.isoTop_eq
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.ranked_of_available
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.available_principal
#print axioms LogicUnity.CrossRepo.ClaudeRank2Sum.calibrated_iff_stable

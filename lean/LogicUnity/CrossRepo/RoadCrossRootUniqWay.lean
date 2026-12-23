import LogicUnity.CrossRepo.RoadCrossRootUniqForm
/-!
# The reader by navigation adds no short block

On a path from a root to a tape of the same rank the number of rows does not decrease (`flat_len`). The leaf
reader `pathLeaf` names a tape in the cone of a chain root and reads the first digit `X` of the name with the
parser without leaves. The initial node of `X` lies in the same cone, so the tape is reached from `X`, and
`X` has at most as many rows (`pathLeaf_short`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Compose.Tm (expo pathLeaf readName)

theorem call_len {P : Pat} {a : O} (h : Root P) (ra : HasRankRaw P a) {c : Pat} (s : StepR rawStep c P)
    (rc : HasRankRaw c a) : P.length ≤ c.length := by
  obtain ⟨m,run⟩ := s
  by_contra! l
  rcases short_call h.valid run l with k|k
  swap
  · exact h.free.here k
  have e : P.dropLast = c := by
    by_cases z : m = 0
    · simpa [rawStep,k,z] using run
    · simp [rawStep,k,z] at run
  cases ra with
  | zero q => rw [k] at q; cases q
  | del q _ => rw [k] at q; cases q
  | succ q r => exact absurd (hasRankRaw_unique (e ▸ r) rc) (lt_add_one _).ne
  | lim _ _ q _ _ => rw [k] at q; cases q
  | trans q _ _ => rw [k] at q; cases q

theorem flat_len {P Q : Pat} {a : O} (w : Reaches P Q) (h : Root P) (ra : HasRankRaw P a) (rq : HasRankRaw Q a) :
    P.length ≤ Q.length := by
  obtain ⟨xs,hx⟩ := reach_walk w
  induction xs generalizing P with
  | nil => obtain rfl : P = Q := Option.some.inj hx; exact le_rfl
  | cons i xs ih =>
    obtain ⟨c,e,f⟩ := Option.bind_eq_some_iff.mp hx
    have s : StepR rawStep c P := ⟨i,e⟩
    have wc : Reaches c Q := walk_reach f
    obtain ⟨b,le,rb⟩ := rank_below_call ra s
    obtain ⟨d,le',rd⟩ := reach_rank wc rb
    obtain rfl := hasRankRaw_unique rq rd
    obtain rfl := le_antisymm le le'
    exact (call_len h ra s rb).trans (ih wc (h.reached (Reaches.call ⟨i,e⟩)) rb f)

/-- A block in the cone of a root is no shorter than the block of the same rank whose initial node lies there. -/
theorem cone_len {N U X : Pat} {a : O} (h : Root N) (w : Reaches N (stem++U)) (bU : Block U a)
    (d : Reaches N (stem++Calc.initial X)) (bX : Block X a) : X.length ≤ U.length := by
  obtain ⟨x,rx⟩ := h.ranked
  have lt : a < a*ω := lt_mul_of_one_lt_right bX.positive one_lt_omega0
  have r := cone_chain (raw_calls_accessible rx) h w d bU.rank bX.first.rank lt
  rcases reach_cases r with e|⟨c,⟨i,s⟩,rc⟩
  · exact absurd (hasRankRaw_unique bX.first.rank (e ▸ bU.rank)) lt.ne'
  have t := initial_exit bX.first s bU.linked rc
  have := flat_len t bX.root bX.rank bU.rank
  rw [List.length_append,List.length_append] at this
  omega

/-- **The leaf reader by navigation** gives what the parser without leaves reads on a block of the same rank
with at most as many rows. -/
theorem pathLeaf_short {n : ℕ} {U : Pat} {A : Compose.Tm} (h : pathLeaf epsStep n U = some A) :
    ∃ X, expo (fun _ => none) (X.length+1) X = some A ∧ X.length ≤ U.length := by
  have rd := Compose.Tm.pathLeaf_sound epsilon_jump n h
  unfold pathLeaf at h
  split at h
  swap
  · cases h
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,b,x,r,d⟩ := endpointE_sound epsilon_jump e
  obtain rfl := hasRankRaw_unique r rd.2.rank
  obtain ⟨⟨ds,ss⟩,e,h⟩ := Option.bind_eq_some_iff.mp h
  have f := digitsOf_sound epsilon_jump d (below_root epsilon_jump d (Nat.lt_succ_self _)) e
  cases ds with
  | nil => cases h
  | cons p ds =>
    obtain ⟨X,k⟩ := p
    refine ⟨X,h,?_⟩
    have rx := Compose.Tm.expo_reads (fun h => Compose.Tm.none_sound h) _ h
    have fits := f.fits
    generalize hv : (ω:O)^A.val = v at fits
    dsimp only at fits
    cases fits with
    | @cons _ _ x₁ y₁ _ _ b' t q =>
      have cr := rootAt epsilon_jump (i.1+1)
      have u : Reaches (family epsStep (i.1+1)) (stem++U) :=
        (reach_pre cr.1 (ordered (Nat.le_succ _)) (rootAt epsilon_jump i.1).1.valid.base_len).trans
          (cwalk_reach (rootAt epsilon_jump i.1).1 w)
      have bc : Block (ceilingRows epsStep (i.1+1)) _ := ceiling_block (support epsilon_jump (i.1+1))
      exact cone_len cr.1 u rd.2 (t.reaches bc) rx.2
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

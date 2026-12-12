import LogicUnity.CrossRepo.WideXDrain

/-! The actual second return supplies exactly the older frame
needed by the X countdown. The remaining endpoints are ordinary
limits of a copied window with no active X left. -/
namespace LogicUnity.CrossRepo.WideXEndpoints

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideWarmNormalize WideXDrain WideMixedLimit WideWarmExit
open LogicUnity.CrossRepo.WideNormalizationTrace WideSiblingDrain WideNextLimit
open LogicUnity.CrossRepo.WideCompletionWord

def xFrame {Q : Pat} (K : MixedShape Q) (n : ℕ) : XFrame K.u K.v n where
  older := K.windowData.older
  window := K.windowData.window
  owner := K.lastOwner
  start := K.start
  head_lo := K.lo
  head_order := K.uv
  owner_lo := by have := K.older; omega
  owner_at := K.windowData.owner_at
  start_at := K.windowData.start_at
  nonempty := K.windowData.nonempty
  bounded := K.windowData.bounded
  stableOlder := K.windowData.stableOlder
  localWindow := K.windowData.localWindow
  headDepth := 0
  history := K.native_history
  base_in_older := K.base_in_older

theorem xFrame_pattern {Q : Pat} (K : MixedShape Q) (n : ℕ) :
    (xFrame K n).pattern=K.prefixRows++xRows K.u K.v K.lastOwner K.start n++
      [nodeRow K.lastOwner (K.start+n)] := by
  simp only [xFrame,XFrame.pattern,XFrame.prefixRows,K.windowData.shape]

theorem mixed_to_x {Q : Pat} (K : MixedShape Q) (j : ℕ) :
    let n := 2^(j+1)-1
    ∃ B, E Q (j+1)=some B ∧ Replay 1 B (xFrame K n).pattern := by
  let n := 2^(j+1)-1
  have e : n+1=2^(j+1) := by dsimp [n]; have := Nat.two_pow_pos (j+1); omega
  have high : K.v+1<K.lastOwner := by have := K.older; omega
  refine ⟨K.prefixRows++xRows K.u K.v K.lastOwner K.start (n+1),?_,?_⟩
  · calc
      E Q (j+1)=E (mixedLimit K.prefixRows K.u K.v K.lastOwner K.start) (j+1) :=
        congrArg (fun R=>E R (j+1)) K.shape
      _ = _ := by
        rw [e]
        exact mixed_E K.prefixRows K.u K.v K.lastOwner K.start (j+1) K.start_at K.uv high K.before
  · rw [xFrame_pattern]
    exact (mixed_child K.prefixRows K.u K.v K.lastOwner K.start n K.lo K.uv high
      K.base_in_prefix K.stable K.native).1

def runXAt (depth : ℕ) : (n : ℕ) → Choices n → Pat → Option Pat
  | 0,_,Q => some Q
  | n+1,x,Q => (((E Q (x.1+1)).bind (normalize (depth+1)))).bind (runXAt depth n x.2)

theorem runXAt_eq {u v : ℕ} (depth : ℕ) :
    ∀ (n : ℕ) (F : XFrame u v n) (x : Choices n),F.headDepth=depth →
      runXAt depth n x F.pattern=some (xDrain n F x).pattern
  | 0,_,_,_ => rfl
  | n+1,F,x,hd => by
    obtain ⟨Q,e,hr⟩ := F.E_then_M x.1
    have length_eq : F.headDepth+1=depth+1 := congrArg (·+1) hd
    have replay : Replay (depth+1) Q (F.next x.1).pattern := length_eq ▸ hr
    rw [runXAt,e,Option.bind_some,normalize_eq replay,Option.bind_some]
    exact runXAt_eq depth n (F.next x.1) x.2 hd

abbrev runX := runXAt 0

theorem runX_eq {u v n : ℕ} (F : XFrame u v n) (x : Choices n) (hd : F.headDepth=0) :
    runX n x F.pattern=some (xDrain n F x).pattern :=
  runXAt_eq 0 n F x hd

def coldNext? (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    Option Pat :=
  ((E (mixedNext m l x) (j+1)).bind (normalize 1)).bind (runX _ y)

def coldNext (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) : Pat :=
  (coldNext? m l x j y).getD base

theorem coldNext_eq (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (K : MixedShape (mixedNext m l x)) :
    coldNext m l x j y=(xDrain (2^(j+1)-1) (xFrame K _) y).pattern := by
  obtain ⟨B,e,r⟩ := mixed_to_x K j
  rw [coldNext,coldNext?,e,Option.bind_some,normalize_eq r,Option.bind_some,runX_eq _ _ rfl]
  rfl

theorem coldNext_limit (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    case (coldNext m l x j y)=.limit := by
  obtain ⟨K⟩ := (mixedNext_spec m l x).2.2
  rw [coldNext_eq m l x j y K]
  exact (xDrain _ _ _).is_limit

theorem seed_rank_iff_cold :
    (∃ α, HasRankRaw seed α) ↔
      ∀ m l : ℕ, ∀ x : Choices (2^(l+1)), ∀ j : ℕ, ∀ y : Choices (2^(j+1)-1),
        ∃ α, HasRankRaw (coldNext m l x j y) α := by
  rw [seed_rank_iff_mixed]
  have each (m l : ℕ) (x : Choices (2^(l+1))) :
      (∃ α, HasRankRaw (mixedNext m l x) α) ↔
        ∀ j : ℕ, ∀ y : Choices (2^(j+1)-1), ∃ α, HasRankRaw (coldNext m l x j y) α := by
    obtain ⟨K⟩ := (mixedNext_spec m l x).2.2
    let Q := mixedNext m l x
    have E : Q=mixedLimit K.prefixRows K.u K.v K.lastOwner K.start := K.shape
    have high : K.v+1<K.lastOwner := by have := K.older; omega
    have he := mixed_rank_iff K.prefixRows K.u K.v K.lastOwner K.start K.start_at K.lo K.uv
      high K.before K.base_in_prefix K.stable K.native
    constructor
    · intro ha j y
      have hc := he.mp (E ▸ ha) j
      have h' : ∃ α, HasRankRaw (xFrame K (2^(j+1)-1)).pattern α := by
        simpa only [xFrame_pattern] using hc
      rw [coldNext_eq m l x j y K]
      exact (xDrain_rank_iff _ _).mp h' y
    · intro ha
      change ∃ α,HasRankRaw Q α
      rw [E]
      apply he.mpr
      intro j
      have h := (xDrain_rank_iff (2^(j+1)-1) (xFrame K _)).mpr (fun y=>by
        simpa only [coldNext_eq m l x j y K] using ha j y)
      simpa only [xFrame_pattern] using h
  exact ⟨fun s m l x=>(each m l x).mp (s m l x),fun s m l x=>(each m l x).mpr (s m l x)⟩

end LogicUnity.CrossRepo.WideXEndpoints

#print axioms LogicUnity.CrossRepo.WideXEndpoints.coldNext_eq
#print axioms LogicUnity.CrossRepo.WideXEndpoints.seed_rank_iff_cold

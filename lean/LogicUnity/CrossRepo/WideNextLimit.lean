import LogicUnity.CrossRepo.WideCleanupRun

/-! Executable normalization with an exact rank-transport
specification. No evaluator is used for asserting the rank
of the resulting limit. -/
namespace LogicUnity.CrossRepo.WideNextLimit

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNormalizationTrace WideCleanupRun WideCompletionWord

def normalize : ℕ → Pat → Option Pat
  | 0,P => some P
  | n+1,P =>
    match case P with
    | .M => (M P).bind (normalize n)
    | .del => normalize n P.dropLast
    | _ => none

theorem normalize_eq {n : ℕ} {P Q : Pat} (h : Replay n P Q) :
    normalize n P=some Q := by
  induction h with
  | done => rfl
  | transient hc hm _ ih =>
    simp only [normalize,hc,hm,Option.bind_some,ih]
  | remove hc _ ih => simp only [normalize,hc,ih]

theorem replay_of_normalize {n : ℕ} {P Q : Pat} (h : normalize n P=some Q) :
    Replay n P Q := by
  induction n generalizing P with
  | zero => obtain rfl := Option.some.inj h; exact .done _
  | succ n ih =>
    unfold normalize at h
    split at h
    · next kind =>
      obtain ⟨P',e,h'⟩ := Option.bind_eq_some_iff.mp h
      exact .transient kind e (ih h')
    · next kind => exact .remove kind (ih h)
    · contradiction

theorem replay_deterministic {n : ℕ} {P Q R : Pat}
    (hQ : Replay n P Q) (hR : Replay n P R) : Q=R :=
  Option.some.inj ((normalize_eq hQ).symm.trans (normalize_eq hR))

def nextLimit? (m : ℕ) : Option Pat :=
  (E seed (m+1)).bind (normalize (7*2^m+1))

def nextLimit (m : ℕ) : Pat := (nextLimit? m).getD base

theorem nextLimit_spec (m : ℕ) :
    ∃ P, E seed (m+1)=some P ∧ Replay (7*2^m+1) P (nextLimit m) ∧
      case (nextLimit m)=.limit := by
  obtain ⟨P,Q,hE,hReplay,hcase⟩ := positive_E_normalizes m
  have value : nextLimit m=Q := by
    simp [nextLimit,nextLimit?,hE,normalize_eq hReplay]
  rw [value]
  exact ⟨P,hE,hReplay,hcase⟩

noncomputable def child (m : ℕ) : Pat := Classical.choose (nextLimit_spec m)

/-- A computable family of literal next limits is the exact
remaining rank problem for the seed. Each provided rank
contributes through the original ordinal supremum. -/
theorem seed_rank_iff {α : Ordinal.{0}} :
    HasRankRaw seed α ↔
      ∃ f : ℕ → Ordinal.{0}, (∀ m, HasRankRaw (nextLimit m) (f m)) ∧ α=⨆ m,f m := by
  exact limit_rank_iff_replay (start:=child) candidate_is_limit
    (fun m=>(Classical.choose_spec (nextLimit_spec m)).1)
    (fun m=>(Classical.choose_spec (nextLimit_spec m)).2.1)

theorem seed_rank_exists_iff :
    (∃ α, HasRankRaw seed α) ↔ ∀ m, ∃ β, HasRankRaw (nextLimit m) β := by
  constructor
  · rintro ⟨α,h⟩
    obtain ⟨f,hf,_⟩ := seed_rank_iff.mp h
    exact fun m=>⟨f m,hf m⟩
  · intro h
    classical
    choose f hf using h
    exact ⟨⨆ m,f m,seed_rank_iff.mpr ⟨f,hf,rfl⟩⟩

theorem nextLimit_length (m : ℕ) :
    (nextLimit m).length=27*2^m*2^m+7*2^m+6 := by
  let r := 2^m-1
  have rp : r+1=2^m := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
  have choices : 2*r+2=2^(m+1) := by rw [pow_succ]; omega
  obtain ⟨Q,run,_,len⟩ := normalize_even_width_exact r
  rw [choices,show 7*r+8=7*2^m+1 by omega] at run
  have h := normalize_eq run
  have value : nextLimit m=Q := by
    rw [nextLimit,nextLimit?,candidate_E,Option.bind_some,h]
    rfl
  rw [value,len,rp]

end LogicUnity.CrossRepo.WideNextLimit

#print axioms LogicUnity.CrossRepo.WideNextLimit.nextLimit_length

#print axioms LogicUnity.CrossRepo.WideNextLimit.nextLimit_spec
#print axioms LogicUnity.CrossRepo.WideNextLimit.seed_rank_exists_iff

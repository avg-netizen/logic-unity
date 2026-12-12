import LogicUnity.CrossRepo.WideThirdNormalize

/-! A genuine retained bottom window and its head history
can launch another arbitrary-depth X countdown. -/
namespace LogicUnity.CrossRepo.WideWindowX

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmBottom WideWarmExit
open LogicUnity.CrossRepo.WideThirdNormalize WideHeadHistory
open LogicUnity.CrossRepo.WideMixedLimit WideXDrain WideXEndpoints WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord WideNextLimit
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def frameOfWindow {P : Pat} {u v a c depth : ℕ} (K : BottomWindow P a c)
    (history : History K.older u v depth) (older : v+2<a) (baseOld : base<+:K.older)
    (n : ℕ) : XFrame u v n where
  older := K.older
  window := K.window
  owner := a
  start := c
  head_lo := history.addresses.1
  head_order := history.addresses.2
  owner_lo := by omega
  owner_at := K.owner_at
  start_at := K.start_at
  nonempty := K.nonempty
  bounded := K.bounded
  stableOlder := K.stableOlder
  localWindow := K.localWindow
  headDepth := depth
  history := history
  base_in_older := baseOld

theorem frame_open {P : Pat} {u v a c depth : ℕ} (K : BottomWindow P a c)
    (h : History K.older u v depth) (older : v+2<a) (baseOld : base<+:K.older)
    (j : ℕ) :
    ∃ B, E (mixedLimit P u v a c) (j+1)=some B ∧
      Replay (depth+1) B (frameOfWindow K h older baseOld (2^(j+1)-1)).pattern := by
  let n := 2^(j+1)-1
  let F := frameOfWindow K h older baseOld n
  have len : P.length+1=c := by
    rw [K.shape,List.length_append]
    have := K.start_at
    have := K.owner_at
    omega
  have ep : K.older<+:P := ⟨K.window,K.shape.symm⟩
  have st : Stable P := K.shape.symm ▸ F.stablePrefix
  have en := mixed_E P u v a c (j+1) len h.addresses.2 (by omega) K.nonempty
  have eLen : n+1=2^(j+1) := by dsimp [n]; have := Nat.two_pow_pos (j+1); omega
  have played := (h.extend ep).mixed_child a c n (by omega) (baseOld.trans ep) st
  refine ⟨P++xRows u v a c (n+1),by rw [eLen]; exact en,?_⟩
  have T : F.pattern=P++xRows u v a c n++[nodeRow a (c+n)] := by
    rw [K.shape]
    rfl
  exact T.symm ▸ played

theorem frame_drains_after_open {P : Pat} {u v a c depth : ℕ} (K : BottomWindow P a c)
    (h : History K.older u v depth) (older : v+2<a) (baseOld : base<+:K.older)
    (j : ℕ) (x : Choices (2^(j+1)-1)) :
    let n := 2^(j+1)-1;
    let F := frameOfWindow K h older baseOld n;
    (((E (mixedLimit P u v a c) (j+1)).bind (normalize (depth+1))).bind
      (runXAt depth n x))=some (xDrain n F x).pattern := by
  obtain ⟨B,e,r⟩ := frame_open K h older baseOld j
  rw [e,Option.bind_some,normalize_eq r]
  exact runXAt_eq depth _ _ x rfl

theorem mixed_rank_iff_all_cold {P : Pat} {u v a c depth : ℕ} (K : BottomWindow P a c)
    (h : History K.older u v depth) (older : v+2<a) (baseOld : base<+:K.older) :
    (∃ α,HasRankRaw (mixedLimit P u v a c) α) ↔
      ∀ j : ℕ, ∀ x : Choices (2^(j+1)-1),
        ∃ α,HasRankRaw (xDrain _ (frameOfWindow K h older baseOld _) x).pattern α := by
  classical
  have ep : K.older<+:P := ⟨K.window,K.shape.symm⟩
  have lim : case (mixedLimit P u v a c)=.limit := by
    obtain ⟨D,e⟩ := (baseOld.trans ep).trans (List.prefix_append P [firstRow u v a c])
    change case ((P++[firstRow u v a c])++[nodeRow c (c+1)])=.limit
    rw [←e,case_node]
    have := K.nonempty
    simp [show c≠0 by omega]
  choose B e r using frame_open K h older baseOld
  have rule {α : Ordinal.{0}} : HasRankRaw (mixedLimit P u v a c) α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ j,HasRankRaw (frameOfWindow K h older baseOld (2^(j+1)-1)).pattern (f j))
        ∧ α=⨆ j,f j := limit_rank_iff_replay lim e r
  constructor
  · rintro ⟨α,ha⟩ j x
    obtain ⟨f,hf,_⟩ := rule.mp ha
    exact (xDrain_rank_iff _ _).mp ⟨f j,hf j⟩ x
  · intro hr
    have rankOne (j : ℕ) : ∃ α,HasRankRaw (frameOfWindow K h older baseOld (2^(j+1)-1)).pattern α :=
      (xDrain_rank_iff _ _).mpr (hr j)
    choose f hf using rankOne
    exact ⟨⨆ j,f j,rule.mpr ⟨f,hf,rfl⟩⟩

end LogicUnity.CrossRepo.WideWindowX

#print axioms LogicUnity.CrossRepo.WideWindowX.frame_open
#print axioms LogicUnity.CrossRepo.WideWindowX.frame_drains_after_open
#print axioms LogicUnity.CrossRepo.WideWindowX.mixed_rank_iff_all_cold

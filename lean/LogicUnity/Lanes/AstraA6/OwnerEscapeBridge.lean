import LogicUnity.Lanes.AstraA6.OwnerEscapeLinkReturn
import LogicUnity.Lanes.AstraA6.OwnerEscapeSix

/-! The exact A-R81 normalized BO children instantiate the reusable
next-limit owner-template rules; the site is not a surrogate. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

theorem EscapeSite.after_gap {d n : ℕ} (s : EscapeSite d n) (t : EscapeTemplate)
    (k : ℕ) (positive : 0<k) :
    (s.after t k).v-(s.after t k).h=t.length+1 := by
  induction k generalizing s with
  | zero=>omega
  | succ k ih=>
    rw [EscapeSite.after]
    by_cases z : k=0
    · subst k
      simp only [EscapeSite.after,EscapeSite.advance,Nat.zero_add,Nat.mul_one,Nat.mul_succ]
      omega
    · exact ih _ (by omega)

theorem firstLimitNormalizedEscapeChild_site (n m : ℕ) (c : WindowChoices (windowWidthIndex m))
    (j : ℕ) : ∃ (d : ℕ) (t : EscapeTemplate) (s : EscapeSite d n),
      TemplateFits 1 t ∧ firstLimitNormalizedEscapeChild n m c j=s.pattern t ∧
      (0<j → s.v-s.h=t.length+1) := by
  let a := (n+1)*(n+1+4)
  let w := windowWidthIndex m
  let U := Classical.choose (first_limit_child_opens_window n m)
  have ctx : OwnerWindowPrefix U a (a+3) (n+1) :=
    (Classical.choose_spec (first_limit_child_opens_window n m)).1
  obtain ⟨pre,d,t,plen,dh,st,ch,fit,starts,eq⟩ :=
    ownerWindowBoundary_actual_data w ctx c
  let s : EscapeSite d n :=
    ⟨pre,a,a+1,dh,by omega,by omega,st,ch,starts⟩
  let k := 2^j-1
  have pos : 0<2^j := by positivity
  have K : k+1=2^j := by dsimp [k]; omega
  have N : k+n+1=2^j+n := by omega
  have old := Classical.choose_spec (firstLimitOwnerBoundary_expansion n m c)
  have left : E (firstLimitOwnerBoundary n m c) j=some (firstLimitEscapedChild n m c j) := old.2.2.2.2 j
  have right : E (firstLimitOwnerBoundary n m c) j=
      some (s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) (t++[none]) (2^j)) := eq j
  have ec := Option.some.inj (left.symm.trans right)
  have move := firstLimitNormalizedEscapeChild_moves n m c j
  rw [ec,←N,←K] at move
  have norm := moves_escape_normalized t fit k s.dh s.hv s.size s.stable s.chain
  refine ⟨d,t,s.after t k,((templateFits_append 1 t [none]).mp fit).1,
    (Option.some.inj (move.symm.trans norm)).trans (s.after_eq t k).symm,?_⟩
  intro jp
  apply s.after_gap t k
  obtain ⟨t',rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  have pp : 0<(2:ℕ)^t' := by positivity
  dsimp [k]
  rw [pow_succ]
  omega

/-- The global BO rank-existence question is equivalent to the
appearance-accurate template state problem. -/
theorem bo_rank_iff_for_actual_escape_sites :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) j,
        ∃ (d : ℕ) (t : EscapeTemplate) (s : EscapeSite d n) (α : Ordinal.{0}),
          TemplateFits 1 t ∧ firstLimitNormalizedEscapeChild n m c (j+1)=s.pattern t ∧
          HasRankRaw (s.pattern t) α := by
  rw [bo_rank_iff_normalized_escape_children]
  constructor
  · intro h n m c j
    obtain ⟨d,t,s,fit,eq,_⟩ := firstLimitNormalizedEscapeChild_site n m c (j+1)
    obtain ⟨α,r⟩ := h n m c j
    exact ⟨d,t,s,α,fit,eq,eq ▸ r⟩
  · intro h n m c j
    obtain ⟨d,t,s,α,fit,eq,r⟩ := h n m c j
    exact ⟨α,eq.symm ▸ r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_for_actual_escape_sites

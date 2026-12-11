import LogicUnity.Lanes.AstraA6.OlderAnchorCapMixed

/-! The actual nonminimal positive anchor choices have a literal
two-anchor cap. This cap persists through the complete mixed and
stem phase and has a lower-pivot next-return theorem. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.afterAnchor_two_final_rolls {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧
      s.afterAnchor (k+2)=(u.advanceAnchor 2).advanceAnchor 1 := by
  induction k generalizing s with
  | zero=>exact ⟨s,B,rfl⟩
  | succ k ih=>
    simpa only [EscapeSite.afterAnchor] using ih (s.advanceAnchor (k+3)) (s.advanceAnchor_endBound (k+3) B)

theorem EscapeSite.positive_afterAnchor_two_capped {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.AnchorCapped 2 ∧
      s.afterAnchor (2^(k+2)-1)=t.advanceAnchor 1 := by
  have four : 4≤(2:ℕ)^(k+2) := by
    rw [pow_add]
    have w : 0<(2:ℕ)^k := by positivity
    norm_num
    omega
  obtain ⟨u,bu,eq⟩ := s.afterAnchor_two_final_rolls B (2^(k+2)-3)
  rw [show 2^(k+2)-3+2=2^(k+2)-1 by omega] at eq
  exact ⟨u.advanceAnchor 2,u.advanceAnchor_endBound 2 bu,⟨u,bu,rfl⟩,eq⟩

theorem EscapeSite.earlier_bare_of_capped_rank {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {j : ℕ} (A : s.AnchorCapped j) (r : ℕ)
    (rank : ∀ z : EscapeSite d n, z.AnchorCapped j → ∃ α, HasRankRaw (z.olderStemCut 0) α) :
    s.EarlierBareRanks r := by
  intro w k h y ymem v bv eq z reach
  have here := (s.walkPairWord w).olderStemLeaves_anchor_cap
    (s.walkPairWord_bound B w) ⟨s,B,A,rfl⟩ ymem
  obtain ⟨u,bu,uc,ueq⟩ := here
  have vu : v=u := EscapeSite.walkPairWord_injective w (eq.symm.trans ueq)
  exact rank z (reach.anchor_cap bv (vu.symm ▸ uc))

theorem EscapeSite.two_cap_bare_rank_at_base {d n : ℕ} (u : EscapeSite d n)
    (bu : EntriesBounded u.pre) :
    (∃ α, HasRankRaw ((u.advanceAnchor 2).olderStemCut 0) α) ↔
      ∀ m : ℕ, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=u.h ∧
        E ((u.advanceAnchor 2).olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧
        ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1) := by
  let x := u.advanceAnchor 2
  have XC : Raw.case (x.olderStemCut 0)=.limit := x.olderStemCut_case 0
  have path (t : EscapeSite d n) :
      moves (1+n+1) (t.anchorInput 1)=some (t.advanceAnchor 1).anchorTerminal := t.moves_anchor_normalized 1
  have split (t : EscapeSite d n) (bt : EntriesBounded t.pre) :
      (∃ α, HasRankRaw (t.advanceAnchor 1).anchorTerminal α) ↔
        ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1) := by
    constructor
    · rintro ⟨a,h⟩ p
      obtain ⟨f,rf,_⟩ := (t.advanceAnchor 1).linkReturn_rank.mp h
      have R := rf p
      rw [t.advanceAnchor_one_linkReturn] at R
      exact (t.pairLinkCut_rank_iff_earlier_bare bt _).mp ⟨f p,R⟩
    · intro all
      have HH (p : ℕ) : ∃ a, HasRankRaw ((t.advanceAnchor 1).linkReturn (p+1)) a := by
        rw [t.advanceAnchor_one_linkReturn]
        exact (t.pairLinkCut_rank_iff_earlier_bare bt _).mpr (all p)
      choose f rf using HH
      exact ⟨_,(t.advanceAnchor 1).linkReturn_rank.mpr ⟨f,rf,rfl⟩⟩
  constructor
  · rintro ⟨a,h⟩ m
    obtain ⟨t,bt,eq,_,cp⟩ := u.older_bare_anchor_child bu 1 m
    have H := below_E m XC cp h
    obtain ⟨b,_,rb⟩ := H
    exact ⟨t,bt,eq,cp,(split t bt).mp ⟨b,(moves_rank_iff (path t)).mp rb⟩⟩
  · intro all
    have H (m : ℕ) : ∃ t : EscapeSite d n, ∃ a : Ordinal.{0},
        E (x.olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧ HasRankRaw (t.anchorInput 1) a := by
      obtain ⟨t,bt,_,cp,R⟩ := all m
      obtain ⟨a,h⟩ := (split t bt).mpr R
      exact ⟨t,a,cp,(moves_rank_iff (path t)).mpr h⟩
    choose t a H using H
    exact ⟨_,HasRankRaw.lim a _ XC (fun m=>(H m).1) (fun m=>(H m).2)⟩

theorem EscapeSite.earlier_bare_two_anchor_next {d n : ℕ} (s : EscapeSite d n)
    (A : s.AnchorCapped 2) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s=u.advanceAnchor 2 ∧
      ((∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
        ∀ m : ℕ, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=u.h ∧
          E (s.olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧
          ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1)) := by
  obtain ⟨u,bu,rfl⟩ := A
  exact ⟨u,bu,rfl,u.two_cap_bare_rank_at_base bu⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.positive_afterAnchor_two_capped
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.earlier_bare_two_anchor_next

import LogicUnity.Lanes.AstraA6.BOAnchorCapOwner

/-! The actual two-anchor cap can be popped to an earlier-owner
pair-return problem without losing the old literal address. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem EscapeSite.two_cap_bare_rank_at_owner {d n : ℕ} (s : EscapeSite d n)
    {a : ℕ} (A : s.AnchorCapOwner 2 a) :
    (∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
      ∀ m : ℕ, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=a ∧
        E (s.olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧
        ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1) := by
  obtain ⟨u,bu,hu,rfl⟩ := A
  rw [←hu]
  exact u.two_cap_bare_rank_at_base bu

theorem EscapeSite.two_cap_earlier_bare_iff {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {a : ℕ} (A : s.AnchorCapOwner 2 a) (r : ℕ) :
    s.EarlierBareRanks r ↔
      ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
        ∀ y∈(s.walkPairWord w).olderStemLeaves k,
          ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
            ∀ z, MixedBareReach v w z → ∀ m,
              ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=a ∧ t.h<s.h ∧
                E (z.olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧
                ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1) := by
  have base (w k : _) (y : EscapeSite d n) (hy : y∈(s.walkPairWord w).olderStemLeaves k)
      (v : EscapeSite d n) (bv : EntriesBounded v.pre) (eq : y=v.walkPairWord w)
      (z : EscapeSite d n) (reach : MixedBareReach v w z) : z.AnchorCapOwner 2 a := by
    let Inv := anchorCapOwner_controlledCopyInvariant (d:=d) (n:=n) 2 a
    obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
      (s.walkPairWord_bound B w) Inv ⟨s,B,A,rfl⟩ hy
    have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
    exact reach.controlled_copy Inv bv (vt.symm ▸ ct)
  constructor
  · intro H w k mem y hy v bv e z reach m
    obtain ⟨t,bt,ht,step,ranks⟩ :=
      (z.two_cap_bare_rank_at_owner (base w k y hy v bv e z reach)).mp (H w k mem y hy v bv e z reach) m
    exact ⟨t,bt,ht,ht ▸ A.older,step,ranks⟩
  · intro H w k mem y hy v bv e z reach
    apply (z.two_cap_bare_rank_at_owner (base w k y hy v bv e z reach)).mpr
    intro m
    obtain ⟨t,bt,ht,_,step,ranks⟩ := H w k mem y hy v bv e z reach m
    exact ⟨t,bt,ht,step,ranks⟩

theorem EscapeSite.two_cap_earlier_bare_of_older_owners {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {a : ℕ} (A : s.AnchorCapOwner 2 a) (r : ℕ)
    (older : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=a →
      ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1)) :
    s.EarlierBareRanks r := by
  intro w k mem y hy v bv e z reach
  let Inv := anchorCapOwner_controlledCopyInvariant (d:=d) (n:=n) 2 a
  obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) Inv ⟨s,B,A,rfl⟩ hy
  have vt := EscapeSite.walkPairWord_injective w (e.symm.trans te)
  have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
  apply (z.two_cap_bare_rank_at_owner cz).mpr
  intro m
  obtain ⟨u,bu,hu,eq⟩ := cz
  rw [eq]
  obtain ⟨t,bt,ht,_,step⟩ := u.older_bare_anchor_child bu 1 m
  have ha : t.h=a := ht.trans hu
  exact ⟨t,bt,ha,step,older t bt ha⟩

/-- Every nonminimal positive branch has an explicit final cap owner
and can be checked using only the pair-return obligations at the
fixed strictly earlier owner of that cap. -/
theorem EscapeSite.nonminimal_child_rank_of_cap_owner {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ (t : EscapeSite d n) (a : ℕ), EntriesBounded t.pre ∧ t.AnchorCapOwner 2 a ∧
      s.afterAnchor (2^(k+2)-1)=t.advanceAnchor 1 ∧
      ((∀ u : EscapeSite d n, EntriesBounded u.pre → u.h=a →
        ∀ p : ℕ, u.EarlierBareRanks (2^(p+1)-1)) →
        ∃ p b, E (s.pattern []) (k+2)=some p ∧ HasRankRaw p b) := by
  classical
  obtain ⟨t,a,bt,cap,eq⟩ := s.positive_afterAnchor_two_cap_owner B k
  refine ⟨t,a,bt,cap,eq,?_⟩
  intro older
  have L (j : ℕ) : ∃ b, HasRankRaw ((t.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [t.advanceAnchor_one_linkReturn]
    exact (t.pairLinkCut_rank_iff_earlier_bare bt _).mpr
      (t.two_cap_earlier_bare_of_older_owners bt cap _ older)
  choose f r using L
  have R := (t.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor (k+2)
  rw [eq] at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.nonminimal_child_rank_of_cap_owner

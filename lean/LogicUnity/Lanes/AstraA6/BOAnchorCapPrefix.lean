import LogicUnity.Lanes.AstraA6.BOAnchorCapScope

/-! Copying a cap preserves every older row, including an entire
earlier anchor tape between the old owner and the active cut. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.AnchorCapPrefix {d n : ℕ} (s : EscapeSite d n) (k a : ℕ) (old : Pat) : Prop :=
  s.AnchorCapOwner k a ∧ old.length<s.h ∧ old<+:s.pre

theorem anchorCapPrefix_controlledCopyInvariant {d n : ℕ} (k a : ℕ) (old : Pat) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.AnchorCapPrefix k a old) := by
  intro s A _ T _ st bd m
  obtain ⟨t,bt,cap,ho,vo,cp⟩ := s.replicate_anchor_cap_owner_tail A.1 T st bd m
  have e := s.older_copy_preserves_prefix T bd A.2.1 cp
  have aT : old.length<t.h := by rw [ho]; have := A.2.1; omega
  have fit : old.length≤t.pre.length := by have := t.hv; have := t.size; omega
  rw [List.take_append_of_le_length fit,←List.prefix_iff_eq_take.mp A.2.2] at e
  exact ⟨t,bt,⟨cap,aT,List.prefix_iff_eq_take.mpr e.symm⟩,ho,vo,cp⟩

theorem EscapeSite.two_cap_bare_child_keeps_prefix {d n : ℕ} (s : EscapeSite d n)
    {a : ℕ} {old : Pat} (A : s.AnchorCapPrefix 2 a old) (m : ℕ) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=a ∧ old<+:t.pre ∧
      E (s.olderStemCut 0) (m+1)=some (t.anchorInput 1) := by
  obtain ⟨⟨u,bu,uh,rfl⟩,oldCut,oldSub⟩ := A
  let z := u.advanceAnchor 2
  obtain ⟨t,bt,ht,tv,E₀⟩ := u.older_bare_anchor_child bu 1 m
  have ez : z.olderStemCut 0=(z.pre++[])++[nodeRow z.h ((z.pre++[]).length+1)] := by
    simp [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows]
  change E (z.olderStemCut 0) (m+1)=some (t.anchorInput 1) at E₀
  have bd : EntriesBounded (z.pre++[]) := by
    change EntriesBounded ((u.advanceAnchor 2).pre++[])
    rw [List.append_nil]
    exact u.advanceAnchor_endBound 2 bu
  have ex := z.older_copy_preserves_prefix [] bd oldCut (ez ▸ E₀)
  have fit : old.length≤t.pre.length := by
    have S := t.size
    change old.length<u.v at oldCut
    omega
  rw [EscapeSite.anchorInput,EscapeSite.anchorPrefix,List.append_assoc,List.take_append_of_le_length fit,
    ←List.prefix_iff_eq_take.mp oldSub] at ex
  exact ⟨t,bt,ht.trans uh,List.prefix_iff_eq_take.mpr ex.symm,E₀⟩

theorem EscapeSite.two_cap_earlier_bare_of_previous_prefix {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {a : ℕ} {old : Pat} (A : s.AnchorCapPrefix 2 a old) (r : ℕ)
    (rank : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=a → old<+:t.pre →
      ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1)) :
    s.EarlierBareRanks r := by
  intro w k mem y hy v bv eq z reach
  let Inv := anchorCapPrefix_controlledCopyInvariant (d:=d) (n:=n) 2 a old
  obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) Inv ⟨s,B,A,rfl⟩ hy
  have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
  have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
  apply (z.two_cap_bare_rank_at_owner cz.1).mpr
  intro m
  obtain ⟨u,bu,hu,pre,step⟩ := z.two_cap_bare_child_keeps_prefix cz m
  exact ⟨u,bu,hu,step,rank u bu hu pre⟩

theorem EscapeSite.nonminimal_child_rank_of_previous_prefix {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧
      s.afterAnchor (2^(k+2)-1)=(u.advanceAnchor 2).advanceAnchor 1 ∧
      ((∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=u.h → u.pre<+:t.pre →
        ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1)) →
        ∃ p b, E (s.pattern []) (k+2)=some p ∧ HasRankRaw p b) := by
  classical
  obtain ⟨t,a,bt,⟨u,bu,uh,rfl⟩,eq⟩ := s.positive_afterAnchor_two_cap_owner B k
  refine ⟨u,bu,eq,?_⟩
  intro older
  let t := u.advanceAnchor 2
  have cap : t.AnchorCapPrefix 2 u.h u.pre := by
    refine ⟨⟨u,bu,rfl,rfl⟩,?_,?_⟩
    · change u.pre.length<u.v
      have := u.size
      omega
    · change u.pre<+:u.anchorPrefix 2
      simp only [EscapeSite.anchorPrefix,List.append_assoc]
      exact List.prefix_append ..
  have L (j : ℕ) : ∃ b, HasRankRaw ((t.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [t.advanceAnchor_one_linkReturn]
    exact (t.pairLinkCut_rank_iff_earlier_bare bt _).mpr
      (t.two_cap_earlier_bare_of_previous_prefix bt cap _ older)
  choose f r using L
  have R := (t.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor (k+2)
  rw [eq] at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.nonminimal_child_rank_of_previous_prefix

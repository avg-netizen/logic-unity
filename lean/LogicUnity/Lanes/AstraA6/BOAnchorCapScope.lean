import LogicUnity.Lanes.AstraA6.BOAnchorCapNext

/-! The nonminimal return keeps the entire literal prefix at its
recorded earlier owner, not just the number of that owner. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.older_copy_preserves_prefix {d n : ℕ} (s : EscapeSite d n)
    (T : Pat) (B : EntriesBounded (s.pre++T)) {a m : ℕ} (A : a<s.h) {p : Pat}
    (E₀ : E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) m=some p) :
    p.take a=s.pre.take a := by
  have H := s.hv
  have L := s.size
  have hi : s.h≤(s.pre++T).length := by simp only [List.length_append]; omega
  have three : 3≤s.h := by have := s.dh; omega
  have takea : a≤s.pre.length := by omega
  have len : a≤((s.pre++T).take (s.h-1)).length := by
    rw [List.length_take]
    have : a≤(s.pre++T).length := by simpa only [List.length_append] using takea.trans le_self_add
    omega
  have eq := Option.some.inj (E₀.symm.trans (E_at_older_literal_pivot _ three hi B m))
  rw [eq,List.take_append_of_le_length len,List.take_take,min_eq_left (by omega),
    List.take_append_of_le_length takea]

def EscapeSite.AnchorCapScope {d n : ℕ} (s : EscapeSite d n) (k a : ℕ) (oldPrefix : Pat) : Prop :=
  s.AnchorCapOwner k a ∧ s.pre.take a=oldPrefix

theorem anchorCapScope_controlledCopyInvariant {d n : ℕ} (k a : ℕ) (oldPrefix : Pat) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.AnchorCapScope k a oldPrefix) := by
  intro s capScope _ T _ st bd m
  obtain ⟨t,bt,cap,ho,vo,E₀⟩ := s.replicate_anchor_cap_owner_tail capScope.1 T st bd m
  have eq := s.older_copy_preserves_prefix T bd capScope.1.older E₀
  have bt' : a≤t.pre.length := by have := cap.older; have := t.hv; have := t.size; omega
  rw [List.take_append_of_le_length bt'] at eq
  exact ⟨t,bt,⟨cap,eq.trans capScope.2⟩,ho,vo,E₀⟩

theorem EscapeSite.two_cap_bare_rank_at_scope {d n : ℕ} (s : EscapeSite d n)
    {a : ℕ} {oldPrefix : Pat} (A : s.AnchorCapScope 2 a oldPrefix) :
    (∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
      ∀ m : ℕ, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=a ∧ t.pre.take a=oldPrefix ∧
        E (s.olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧
        ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1) := by
  have B : EntriesBounded s.pre := by
    obtain ⟨u,bu,_,rfl⟩ := A.1
    exact u.advanceAnchor_endBound 2 bu
  rw [s.two_cap_bare_rank_at_owner A.1]
  constructor
  · intro H m
    obtain ⟨t,bt,ht,E₀,ranks⟩ := H m
    have e : s.olderStemCut 0=(s.pre++[])++[nodeRow s.h ((s.pre++[]).length+1)] := by
      simp [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows]
    rw [e] at E₀
    have eq := s.older_copy_preserves_prefix [] (by simpa using B) A.1.older E₀
    have ht' : a≤t.pre.length := by have := t.hv; have := t.size; omega
    rw [EscapeSite.anchorInput,EscapeSite.anchorPrefix,List.append_assoc,List.take_append_of_le_length ht'] at eq
    exact ⟨t,bt,ht,eq.trans A.2,by simpa [e] using E₀,ranks⟩
  · intro H m
    obtain ⟨t,bt,ht,_,E₀,ranks⟩ := H m
    exact ⟨t,bt,ht,E₀,ranks⟩

theorem EscapeSite.two_cap_earlier_bare_iff_scoped {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {a : ℕ} {oldPrefix : Pat} (A : s.AnchorCapScope 2 a oldPrefix) (r : ℕ) :
    s.EarlierBareRanks r ↔
      ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
        ∀ y∈(s.walkPairWord w).olderStemLeaves k,
          ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
            ∀ z, MixedBareReach v w z → ∀ m,
              ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=a ∧ t.h<s.h ∧ t.pre.take a=oldPrefix ∧
                E (z.olderStemCut 0) (m+1)=some (t.anchorInput 1) ∧
                ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1) := by
  have base (w k : _) (y : EscapeSite d n) (hy : y∈(s.walkPairWord w).olderStemLeaves k)
      (v : EscapeSite d n) (bv : EntriesBounded v.pre) (eq : y=v.walkPairWord w)
      (z : EscapeSite d n) (reach : MixedBareReach v w z) :
      z.AnchorCapScope 2 a oldPrefix := by
    let Inv := anchorCapScope_controlledCopyInvariant (d:=d) (n:=n) 2 a oldPrefix
    obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
      (s.walkPairWord_bound B w) Inv ⟨s,B,A,rfl⟩ hy
    have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
    exact reach.controlled_copy Inv bv (vt.symm ▸ ct)
  constructor
  · intro H w k mem y hy v bv e z reach m
    have cz := base w k y hy v bv e z reach
    obtain ⟨t,bt,ht,pref,step,ranks⟩ :=
      (z.two_cap_bare_rank_at_scope cz).mp (H w k mem y hy v bv e z reach) m
    exact ⟨t,bt,ht,ht ▸ A.1.older,pref,step,ranks⟩
  · intro H w k mem y hy v bv e z reach
    have cz := base w k y hy v bv e z reach
    apply (z.two_cap_bare_rank_at_scope cz).mpr
    intro m
    obtain ⟨t,bt,ht,_,pref,step,ranks⟩ := H w k mem y hy v bv e z reach m
    exact ⟨t,bt,ht,pref,step,ranks⟩

end LogicUnity.Lanes.AstraA6
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.two_cap_earlier_bare_iff_scoped

import LogicUnity.Lanes.AstraA2.Endpoint
import LogicUnity.Lanes.AstraA2.Several

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- Each new root starts with n distinct owners. Each owner's marker has two successive
bare K children. An arbitrary U5 child forest follows under the same root. -/
inductive OwnerForest
  | start (t : TailTerm)
  | root (p : OwnerForest) (n : ℕ) (k : U5) (hk : Kids5 k)

def OwnerForest.extra : OwnerForest → Pat
  | .start t => t.rows.drop 2
  | .root p n k _ => let R := p.extra
    R ++ ((owners n).withKids k).atRow ((base ++ R).length+1)

def OwnerForest.rows (p : OwnerForest) := base ++ p.extra

noncomputable def OwnerForest.value : OwnerForest → O
  | .start t => t.value
  | .root p n k _ => p.value + ω^(siblingOrdinal*n + t5 k)

theorem OwnerForest.rank (p : OwnerForest) : Stable p.rows ∧ HasRankRaw p.rows p.value := by
  induction p with
  | start t => exact (Several.start t).rank
  | root p n k hk ih =>
    simp only [rows,extra,value,← List.append_assoc]
    exact (owners n).adds_withKids (owners_adds n) (owners_floor n).le hk rfl ih.1 ih.2

theorem OwnerForest.rank_iff (p : OwnerForest) (α : O) : HasRankRaw p.rows α ↔ α = p.value :=
  ⟨fun h => hasRankRaw_unique h p.rank.2,fun e => e ▸ p.rank.2⟩

theorem lambda_lt_ownerLimit : siblingOrdinal < ownerLimit := by
  have he : ω^siblingOrdinal = siblingOrdinal := sibling_least.1 0
  exact he ▸ (opow_lt_opow_iff_right one_lt_omega0).2 above_lambda

theorem OwnerForest.lt_limit (p : OwnerForest) : p.value < ownerLimit := by
  induction p with
  | start t => exact (tailTerm_upper t).trans_lt lambda_lt_ownerLimit
  | root p n k _ ih =>
    apply (isPrincipal_add_omega0_opow _) ih
    apply (opow_lt_opow_iff_right one_lt_omega0).2
    exact Ordinal.lt_mul_iff.2 ⟨(n : O),natCast_lt_omega0 n,t5 k,(u5_bound k).1,rfl⟩

/-- Exact literal range for arbitrary finite lists of these roots, including all TailTerm inputs. -/
theorem ownerForest_raw_range (α : O) : (∃ p : OwnerForest, HasRankRaw p.rows α) ↔ α < ownerLimit := by
  refine ⟨fun ⟨p,h⟩ => (p.rank_iff _).1 h ▸ p.lt_limit, ?_⟩
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro h
    rcases eq_or_ne α 0 with rfl | h0
    · exact ⟨.start (.core .nil .nil),HasRankRaw.zero rfl⟩
    obtain ⟨z,c,e,hz⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨p,hp⟩ := ih z hz (hz.trans h)
    have hc : c < siblingOrdinal*ω := by
      apply (opow_lt_opow_iff_right one_lt_omega0).1
      exact (show ω^c ≤ α by rw [e]; exact le_add_self).trans_lt h
    obtain ⟨q,hq,t,ht,eq⟩ := Ordinal.lt_mul_iff.1 hc
    obtain ⟨n,rfl⟩ := lt_omega0.1 hq
    obtain ⟨k,hk,hv⟩ := Range.kids_surjective t ht
    refine ⟨.root p n k hk,(OwnerForest.rank_iff _ _).2 ?_⟩
    change α = p.value + ω^(siblingOrdinal*n+t5 k)
    rw [hv,← eq,← (p.rank_iff _).1 hp,e]

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.OwnerForest.rank_iff
#print axioms LogicUnity.Lanes.AstraA2.lambda_lt_ownerLimit
#print axioms LogicUnity.Lanes.AstraA2.ownerForest_raw_range

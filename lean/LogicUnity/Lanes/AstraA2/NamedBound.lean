import LogicUnity.Lanes.AstraA2.PairMoves
import LogicUnity.Lanes.AstraA2.Endpoint

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open PairMoves

def paired (n : ℕ) := Named.prefix4 ++ Named.pairs 5 n

theorem paired_history (n : ℕ) : paired n = base ++ history n := by
  simp [paired,Named.prefix4,history,List.append_assoc]

theorem paired_stable (n : ℕ) : Stable (paired n) := by
  rw [paired_history]
  intro tail r hr hs
  rcases List.mem_append.mp hr with h | h
  · simp [base] at h
    rcases h with rfl | rfl <;> contradiction
  · obtain ⟨j,rfl⟩ := (history_info n).2.1 r h hs
    exact triv_root _ (by simp only [List.append_assoc]; rfl) j

theorem two_pairs_lower {α : O} (h : HasRankRaw (paired 2) α) : ownerLimit*2 ≤ α := by
  obtain ⟨β,_,hp⟩ := below_prefix (paired_stable 1) (by decide) (q := paired 2) (by decide) h
  have lower := bo_pair_lower_power hp
  have cert : Below (paired 1 ++ ownerLeaf 7) (paired 2) :=
    run_sound (ss := [.move 2,.cut 11,.move 5,.expand 1,.cut 13] ++ toOwnerLeaf 13) (by decide)
  obtain ⟨γ,hγ,hq⟩ := cert h
  have hr := rank_ownerLeaf (R := history 1) (α := β) (a := 7) rfl
    (paired_history 1 ▸ paired_stable 1) (paired_history 1 ▸ hp)
  rw [← paired_history] at hr
  rw [hasRankRaw_unique hq hr] at hγ
  rw [show (2 : O) = 1+1 by norm_num,mul_add_one,mul_one]
  exact (add_le_add lower le_rfl).trans hγ

private theorem next_root {n : ℕ} {α : O} (h : HasRankRaw (paired (n+1)) α) :
    ∃ β, HasRankRaw (paired n) β ∧ β+1 ≤ α := by
  let j := 5+2*n
  let p := paired n ++ [nodeRow 0 j]
  have e : paired (n+1) = p ++ [([2,j,j+1,j+2],1)] := by
    simp [paired,Named.pairs,Named.pair,p,j,List.append_assoc]
  have stable : Stable p := by
    intro t r hr hs
    rcases List.mem_append.mp hr with hm | hm
    · change Triv (((paired n) ++ _) ++ _) r
      rw [List.append_assoc]; exact paired_stable n _ r hm hs
    · obtain rfl := List.mem_singleton.mp hm
      exact triv_root _ (by simp only [p,paired_history,List.append_assoc]; rfl) j
  obtain ⟨γ,hγ,hr⟩ := rank_prefix stable (by simp [p,paired_history,base]) h
    (show p <+: paired (n+1) by rw [e]; exact List.prefix_append ..)
  have hc : Raw.case p = .successor := by
    dsimp [p]; rw [paired_history,case_node]; rfl
  cases hr with
  | zero e | del e _ | trans e _ _ | lim _ _ e _ _ => rw [hc] at e; cases e
  | succ _ hr => exact ⟨_,by simpa only [p,List.dropLast_concat] using hr,hγ⟩

theorem later_pairs_lower {n : ℕ} {α : O} (h : HasRankRaw (paired (2+n)) α) :
    ownerLimit*2+n ≤ α := by
  induction n generalizing α with
  | zero => simpa using two_pairs_lower h
  | succ n ih =>
    obtain ⟨β,hr,hle⟩ := next_root (n := 2+n) h
    rw [Nat.cast_succ,← add_assoc]
    exact (add_le_add (ih hr) le_rfl).trans hle

theorem bo_lower_strict {α : O} (h : HasRankRaw Named.bo α) : ownerLimit*2+ω ≤ α := by
  rw [← iSup_natCast,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨γ,hγ,hp⟩ := below_E (p := Named.bo) (n+1) Named.named_cases.1 (Named.E_bo (n+1+1)) h
  have hn : 2+n ≤ 2^(n+1+1) := by
    have h1 := Nat.lt_two_pow_self (n := n+1)
    exact (show 2+n ≤ 2^(n+1) by omega).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have pf : ∀ i k, i ≤ k → paired i <+: paired k := by
    intro i k hi
    induction hi with
    | refl => exact List.prefix_rfl
    | step _ ih =>
      apply ih.trans
      unfold paired
      rw [Named.pairs,← List.append_assoc]; exact List.prefix_append ..
  obtain ⟨β,hβ,hr⟩ := rank_prefix (paired_stable (2+n)) (by simp [paired_history,base])
    hp (pf _ _ hn)
  exact (later_pairs_lower hr).trans (hβ.trans hγ)

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.two_pairs_lower
#print axioms LogicUnity.Lanes.AstraA2.bo_lower_strict

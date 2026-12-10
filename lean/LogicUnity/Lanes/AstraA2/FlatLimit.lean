import LogicUnity.Lanes.AstraA2.Four

namespace LogicUnity.Lanes.AstraA2
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

private def emptySite : Flat.Site := ⟨.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil⟩

private theorem stable_flat (d : ℕ) : Stable (CopyChild.flat d) := emptySite.stable_rows d

theorem flat_prefix {d e : ℕ} (h : d ≤ e) : CopyChild.flat d <+: CopyChild.flat e := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step e h ih =>
    apply ih.trans
    change emptySite.rows e <+: emptySite.rows (e+1)
    rw [Flat.Site.rows_succ]; exact List.prefix_append ..

theorem ranked_flats_mono {f : ℕ → O} (hf : ∀ d, HasRankRaw (CopyChild.flat d) (f d)) : Monotone f := by
  intro i j h
  obtain ⟨β,hle,hr⟩ := rank_prefix (stable_flat i) (by simp [CopyChild.flat,CopyChild.before,beforeMarker,base])
    (hf j) (flat_prefix h)
  rwa [hasRankRaw_unique hr (hf i)] at hle

theorem rank_of_all_flats {f : ℕ → O} (hf : ∀ d, HasRankRaw (CopyChild.flat d) (f d)) :
    HasRankRaw copyWithChild (⨆ d, f d) := by
  have e : (⨆ d, f d) = ⨆ m : ℕ, f (2^(m+1)) := by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      have hn : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      exact (ranked_flats_mono hf hn).trans (Ordinal.le_iSup (fun m : ℕ => f (2^(m+1))) n)
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup f _
  rw [e]
  exact .lim _ _ (by decide) (fun m => CopyChild.E_child (m+1)) (fun m => hf _)

theorem child_rank_iff (α : O) : HasRankRaw copyWithChild α ↔
    ∃ f : ℕ → O, (∀ d, HasRankRaw (CopyChild.flat d) (f d)) ∧ α = ⨆ d, f d := by
  constructor
  · intro h
    have all (d : ℕ) : ∃ β : O, HasRankRaw (CopyChild.flat d) β := by
      obtain ⟨γ,_,hr⟩ := below_E d (by decide) (CopyChild.E_child (d+1)) h
      have hn : d ≤ 2^(d+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))
      obtain ⟨β,_,hβ⟩ := rank_prefix (stable_flat d)
        (by simp [CopyChild.flat,CopyChild.before,beforeMarker,base]) hr (flat_prefix hn)
      exact ⟨β,hβ⟩
    choose f hf using all
    exact ⟨f,hf,hasRankRaw_unique h (rank_of_all_flats hf)⟩
  · rintro ⟨f,hf,rfl⟩
    exact rank_of_all_flats hf

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.ranked_flats_mono
#print axioms LogicUnity.Lanes.AstraA2.child_rank_iff

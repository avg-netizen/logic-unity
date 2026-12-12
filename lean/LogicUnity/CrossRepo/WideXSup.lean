import LogicUnity.CrossRepo.WideWindowX

/-! The X phases take the supremum of all their endpoints'
ranks. No raw successor is charged in these replays. -/
namespace LogicUnity.CrossRepo.WideXSup

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideHeadHistory WideWarmBottom WideWarmExit
open LogicUnity.CrossRepo.WideXDrain WideWindowX WideNormalizationTrace
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

theorem xDrain_sup {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (a : Choices n→Ordinal.{0}),
      (∀ x,HasRankRaw (xDrain n F x).pattern (a x)) →
      HasRankRaw F.pattern (⨆ x,a x)
  | 0,F,a,h => by simpa [xDrain] using h PUnit.unit
  | n+1,F,a,h => by
    classical
    choose B e replay using F.E_then_M
    let f : ℕ→Ordinal.{0} := fun m=>⨆ x : Choices n,a (m,x)
    have all (m : ℕ) : HasRankRaw (F.next m).pattern (f m) :=
      xDrain_sup n (F.next m) (fun x=>a (m,x)) (fun x=>h (m,x))
    have rank := (limit_rank_iff_replay F.is_limit e replay).mpr ⟨f,all,rfl⟩
    have flatten : (⨆ m,f m)=(⨆ p,a p) := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup a (m,x)))
      · apply Ordinal.iSup_le
        rintro ⟨m,x⟩
        exact (Ordinal.le_iSup (fun x : Choices n=>a (m,x)) x).trans (Ordinal.le_iSup f m)
    exact flatten ▸ rank

theorem mixed_sup {P : Pat} {u v a c depth : ℕ} (K : BottomWindow P a c)
    (h : History K.older u v depth) (older : v+2<a) (baseOld : base<+:K.older)
    (f : (Σ m : ℕ,Choices (2^(m+1)-1))→Ordinal.{0})
    (hr : ∀ i,HasRankRaw (xDrain _ (frameOfWindow K h older baseOld _) i.2).pattern (f i)) :
    HasRankRaw (mixedLimit P u v a c) (⨆ i,f i) := by
  classical
  have ep : K.older<+:P := ⟨K.window,K.shape.symm⟩
  have lim : case (mixedLimit P u v a c)=.limit := by
    obtain ⟨D,e⟩ := (baseOld.trans ep).trans (List.prefix_append P [firstRow u v a c])
    change case ((P++[firstRow u v a c])++[nodeRow c (c+1)])=.limit
    rw [←e,case_node]
    have := K.nonempty
    simp [show c≠0 by omega]
  choose B e replay using frame_open K h older baseOld
  let g : ℕ→Ordinal.{0} := fun m=>⨆ x : Choices (2^(m+1)-1),f ⟨m,x⟩
  have all (m : ℕ) : HasRankRaw (frameOfWindow K h older baseOld (2^(m+1)-1)).pattern (g m) :=
    xDrain_sup _ _ (fun x=>f ⟨m,x⟩) (fun x=>hr ⟨m,x⟩)
  have raw := (limit_rank_iff_replay lim e replay).mpr ⟨g,all,rfl⟩
  have flatten : (⨆ m,g m)=(⨆ i,f i) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup f ⟨m,x⟩))
    · apply Ordinal.iSup_le
      rintro ⟨m,x⟩
      exact (Ordinal.le_iSup (fun x : Choices (2^(m+1)-1)=>f ⟨m,x⟩) x).trans (Ordinal.le_iSup g m)
  exact flatten ▸ raw

end LogicUnity.CrossRepo.WideXSup

#print axioms LogicUnity.CrossRepo.WideXSup.xDrain_sup
#print axioms LogicUnity.CrossRepo.WideXSup.mixed_sup

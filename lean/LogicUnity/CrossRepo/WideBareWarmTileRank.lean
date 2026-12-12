import LogicUnity.CrossRepo.WideBareWarmTileReturn

/-! The finite moving-word count is a genuine descent.
It reduces every tile to its retained one-atom boundary,
without introducing any ordinal charge for a copied word. -/
namespace LogicUnity.CrossRepo.WideBareWarmTileRank

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareWarmTileReturn WideBareWarmTile WideBareWarmFan
open LogicUnity.CrossRepo.WideNormalizationTrace RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

noncomputable def next {r : ℕ} (T : Tile (2*r)) (q m : ℕ) : Tile (2*r) :=
  Classical.choose (WideBareWarmTileReturn.Tile.child T q m)

theorem next_replay {r : ℕ} (T : Tile (2*r)) (q m : ℕ) :
    ∃ B n, E (T.pattern (q+1)) (m+1)=some B ∧ Replay n B ((next T q m).pattern q) :=
  Classical.choose_spec (WideBareWarmTileReturn.Tile.child T q m)

theorem next_numeric {r : ℕ} (T : Tile (2*r)) (q : ℕ) {α : Ordinal.{0}} :
    HasRankRaw (T.pattern (q+1)) α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ m,HasRankRaw ((next T q m).pattern q) (f m)) ∧ α=⨆ m,f m := by
  classical
  choose B n e run using next_replay T q
  exact limit_rank_iff_replay (T.is_limit (q+1)) e run

noncomputable def terminal {r : ℕ} : (q : ℕ) → Tile (2*r) → Choices q → Pat
  | 0,T,_ => T.stamp.atomPrefix
  | q+1,T,x => terminal q (next T q x.1) x.2

theorem tile_rank_iff_terminal {r : ℕ} : ∀ (q : ℕ) (T : Tile (2*r)),
    Ranked (T.pattern q) ↔ ∀ x : Choices q,Ranked (terminal q T x)
  | 0,T => ⟨fun ⟨α,h⟩ _=>⟨α,T.zero_rank.mp h⟩,fun h=>by
      obtain ⟨α,hr⟩ := h PUnit.unit
      exact ⟨α,T.zero_rank.mpr hr⟩⟩
  | q+1,T => by
    classical
    constructor
    · rintro ⟨α,h⟩ ⟨m,x⟩
      obtain ⟨f,hf,_⟩ := (next_numeric T q).mp h
      exact (tile_rank_iff_terminal q (next T q m)).mp ⟨f m,hf m⟩ x
    · intro h
      have all (m : ℕ) : Ranked ((next T q m).pattern q) :=
        (tile_rank_iff_terminal q (next T q m)).mpr (fun x=>h (m,x))
      choose f hf using all
      exact ⟨⨆ m,f m,(next_numeric T q).mpr ⟨f,hf,rfl⟩⟩

theorem tile_sup {r : ℕ} :
    ∀ (q : ℕ) (T : Tile (2*r)) (a : Choices q→Ordinal.{0}),
      (∀ x,HasRankRaw (terminal q T x) (a x)) → HasRankRaw (T.pattern q) (⨆ x,a x)
  | 0,T,a,h => by
    have hr := T.zero_rank.mpr (h PUnit.unit)
    have e : (⨆ x,a x)=a PUnit.unit := by
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro x
        cases x
        exact le_rfl
      · exact Ordinal.le_iSup a PUnit.unit
    exact e ▸ hr
  | q+1,T,a,h => by
    let f (m : ℕ) : Ordinal.{0} := ⨆ x : Choices q,a (m,x)
    have hr (m : ℕ) : HasRankRaw ((next T q m).pattern q) (f m) :=
      tile_sup q (next T q m) (fun x=>a (m,x)) (fun x=>h (m,x))
    have exactRank := (next_numeric T q).mpr ⟨f,hr,rfl⟩
    have e : (⨆ m,f m)=(⨆ x,a x) := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup a (m,x)))
      · apply Ordinal.iSup_le
        rintro ⟨m,x⟩
        exact (Ordinal.le_iSup (fun x : Choices q=>a (m,x)) x).trans (Ordinal.le_iSup f m)
    exact e ▸ exactRank

theorem tile_numeric {r : ℕ} (T : Tile (2*r)) (q : ℕ) {α : Ordinal.{0}} :
    HasRankRaw (T.pattern q) α ↔
      (∀ x : Choices q,Ranked (terminal q T x)) ∧ α=⨆ x : Choices q,value (terminal q T x) := by
  constructor
  · intro h
    have all := (tile_rank_iff_terminal q T).mp ⟨α,h⟩
    exact ⟨all,hasRankRaw_unique h (tile_sup q T _ (fun x=>value_rank (all x)))⟩
  · rintro ⟨all,rfl⟩
    exact tile_sup q T _ (fun x=>value_rank (all x))

end LogicUnity.CrossRepo.WideBareWarmTileRank

#print axioms LogicUnity.CrossRepo.WideBareWarmTileRank.tile_numeric

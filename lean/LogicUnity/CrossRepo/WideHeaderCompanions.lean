import LogicUnity.CrossRepo.WideHeaderLanding

/-! A fresh tile's positive fan ends in certified passive
header calls. Compose the active and passive countdowns;
the resulting companions still require independent ranks. -/
namespace LogicUnity.CrossRepo.WideHeaderCompanions

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead
open LogicUnity.CrossRepo.WideBareWarmFan WideHeaderTileView WideHeaderCountdown WideHeaderLanding
open LogicUnity.CrossRepo.WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

noncomputable def companion {r : ℕ} :
    (q : ℕ) → (T : Tile (2*r)) → HeaderBase T → Choices (q+1) → Pat
  | 0,T,B,x => exposed (Chart.extra x.1) ((pick T 0 x.1).last_call B)
  | q+1,T,_,x =>
    let L := pick T (q+1) x.1
    companion q L.tile L.base x.2

theorem companion_succ {r q : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (m : ℕ)
    (x : Choices (q+1)) :
    companion (q+1) T B (m,x)=companion q (pick T (q+1) m).tile (pick T (q+1) m).base x := rfl

theorem tile_companion_ranked {r : ℕ} :
    ∀ (q : ℕ) (T : Tile (2*r)) (B : HeaderBase T),
      Ranked (T.pattern (q+1)) ↔ ∀ x : Choices (q+1),Ranked (companion q T B x)
  | 0,T,B => by
    classical
    constructor
    · rintro ⟨α,h⟩ ⟨m,x⟩
      obtain ⟨f,hf,_⟩ := (landing_numeric T 0).mp h
      exact ⟨f m,((pick T 0 m).last_numeric B).mp (hf m)⟩
    · intro all
      have a (m : ℕ) : Ranked ((pick T 0 m).tile.pattern 0) := by
        obtain ⟨α,h⟩ := all (m,PUnit.unit)
        exact ⟨α,((pick T 0 m).last_numeric B).mpr h⟩
      choose f hf using a
      exact ⟨⨆ m,f m,(landing_numeric T 0).mpr ⟨f,hf,rfl⟩⟩
  | q+1,T,B => by
    classical
    constructor
    · rintro ⟨α,h⟩ ⟨m,x⟩
      obtain ⟨f,hf,_⟩ := (landing_numeric T (q+1)).mp h
      exact (tile_companion_ranked q (pick T (q+1) m).tile (pick T (q+1) m).base).mp ⟨f m,hf m⟩ x
    · intro all
      have a (m : ℕ) : Ranked ((pick T (q+1) m).tile.pattern (q+1)) :=
        (tile_companion_ranked q (pick T (q+1) m).tile (pick T (q+1) m).base).mpr (fun x=>all (m,x))
      choose f hf using a
      exact ⟨⨆ m,f m,(landing_numeric T (q+1)).mpr ⟨f,hf,rfl⟩⟩

theorem tile_companion_sup {r : ℕ} :
    ∀ (q : ℕ) (T : Tile (2*r)) (B : HeaderBase T) (a : Choices (q+1)→Ordinal.{0}),
      (∀ x,HasRankRaw (companion q T B x) (a x)) → HasRankRaw (T.pattern (q+1)) (⨆ x,a x)
  | 0,T,B,a,h => by
    let f (m : ℕ) := a (m,PUnit.unit)
    have rank (m : ℕ) : HasRankRaw ((pick T 0 m).tile.pattern 0) (f m) :=
      ((pick T 0 m).last_numeric B).mpr (h (m,PUnit.unit))
    have eq : (⨆ m,f m)=(⨆ x,a x) := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun m=>Ordinal.le_iSup a (m,PUnit.unit))
      · apply Ordinal.iSup_le
        rintro ⟨m,u⟩
        cases u
        exact Ordinal.le_iSup f m
    exact eq ▸ (landing_numeric T 0).mpr ⟨f,rank,rfl⟩
  | q+1,T,B,a,h => by
    let f (m : ℕ) := ⨆ x : Choices (q+1),a (m,x)
    have rank (m : ℕ) : HasRankRaw ((pick T (q+1) m).tile.pattern (q+1)) (f m) :=
      tile_companion_sup q (pick T (q+1) m).tile (pick T (q+1) m).base (fun x=>a (m,x)) (fun x=>h (m,x))
    have eq : (⨆ m,f m)=(⨆ x,a x) := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup a (m,x)))
      · apply Ordinal.iSup_le
        rintro ⟨m,x⟩
        exact (Ordinal.le_iSup (fun x : Choices (q+1)=>a (m,x)) x).trans (Ordinal.le_iSup f m)
    exact eq ▸ (landing_numeric T (q+1)).mpr ⟨f,rank,rfl⟩

theorem tile_companion_numeric {r : ℕ} (q : ℕ) (T : Tile (2*r)) (B : HeaderBase T) {α : Ordinal.{0}} :
    HasRankRaw (T.pattern (q+1)) α ↔
      (∀ x : Choices (q+1),Ranked (companion q T B x)) ∧ α=⨆ x : Choices (q+1),value (companion q T B x) := by
  constructor
  · intro h
    have all := (tile_companion_ranked q T B).mp ⟨α,h⟩
    exact ⟨all,hasRankRaw_unique h (tile_companion_sup q T B _ (fun x=>value_rank (all x)))⟩
  · rintro ⟨all,rfl⟩
    exact tile_companion_sup q T B _ (fun x=>value_rank (all x))

end LogicUnity.CrossRepo.WideHeaderCompanions

#print axioms LogicUnity.CrossRepo.WideHeaderCompanions.tile_companion_numeric

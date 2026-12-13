import LogicUnity.Lanes.AstraA8.HistoryFreshRelayAncestor
import LogicUnity.Lanes.AstraA8.HistoryFreshRelaySourceForkExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private def roots (first count : ℕ) : Pat :=
  (List.range count).map (fun k=>nodeRow 0 (first+k))

def shelfReturn : R := ([3,4,6,20,23,24],2)
def shelfOlder : R := ([3,4,6,20,21,22],2)
def shelfArchive : Pat :=
  P₅++roots 6 9++[([3,5,9,10,15,16],3)]++roots 16 3++
    [([3,4,6,16,19,20],3),nodeRow 0 20,shelfOlder,nodeRow 0 22,shelfReturn]
def shelfOuter : R := ([3,5,6,16,24,25],2)
def shelfP₁ : Pat := shelfArchive++roots 24 9
def shelfRelay₁ : R := ([6,16,27,28,33,34],3)
def shelfP₂ : Pat := shelfP₁++roots 33 3++
  [([3,4,28,33,36,37],3),nodeRow 0 37,([3,4,28,37,38,39],2),nodeRow 0 39]
def shelfMiddle : R := ([3,4,28,37,40,41],2)
def shelfP₃ : Pat := shelfP₂++roots 40 8
def shelfRelay₂ : R := ([28,37,40,45,48,49],3)
def shelfLast : R := ([3,4,45,48,49,50],2)

/-- All four actual calls are Fresh; both returned
callers stay at width six. Root pops expose the
middle call. Right room spends 8 → 3 → 1 despite both
sources advancing. The second donor at 38 traces to
native row 21, earlier than the first donor at 23. -/
theorem two_literal_advances_spend_ancestral_right_room :
    rawStep (shelfArchive++[shelfOuter]) 0=some (shelfP₁++[shelfRelay₁]) ∧
    rawStep (shelfP₁++[shelfRelay₁]) 0=some (shelfP₂++[shelfMiddle]++roots 41 3) ∧
    rawStep (shelfP₂++[shelfMiddle]++roots 41 3) 0=some (shelfP₂++[shelfMiddle]++roots 41 2) ∧
    rawStep (shelfP₂++[shelfMiddle]++roots 41 2) 0=some (shelfP₂++[shelfMiddle]++roots 41 1) ∧
    rawStep (shelfP₂++[shelfMiddle]++roots 41 1) 0=some (shelfP₂++[shelfMiddle]) ∧
    rawStep (shelfP₂++[shelfMiddle]) 0=some (shelfP₃++[shelfRelay₂]) ∧
    rawStep (shelfP₃++[shelfRelay₂]) 0=some (shelfP₃++[nodeRow 0 48,shelfLast,nodeRow 0 50]) ∧
    History.needsTarget [6,5,3] shelfArchive shelfOuter ∧
    History.needsTarget [16,6,5,3] shelfP₁ shelfRelay₁ ∧
    History.needsTarget [28,4,3] shelfP₂ shelfMiddle ∧
    History.needsTarget [37,28,4,3] shelfP₃ shelfRelay₂ ∧
    Worlds.rightRoom shelfOuter=8 ∧ Worlds.rightRoom shelfMiddle=3 ∧
    Worlds.rightRoom shelfLast=1 ∧
    (shelfP₂.drop (cutHi shelfMiddle-1)) =
      [nodeRow 0 20,shelfOlder,nodeRow 0 22].map (mapRow (act shelfRelay₁)) ∧
    Worlds.rightRoom shelfLast<Worlds.rightRoom shelfMiddle ∧
    Worlds.rightRoom shelfMiddle<Worlds.rightRoom shelfOuter := by
  have v : Valid shelfArchive := valid_iff_syntax.mpr (by decide)
  have v₁ : Valid (shelfArchive++[shelfOuter]) := valid_iff_syntax.mpr (by decide)
  have p₁ : Valid (shelfArchive++roots 24 9) := valid_iff_syntax.mpr (by decide)
  have r₁ : Valid (shelfArchive++roots 24 9++[shelfRelay₁]) :=
    valid_iff_syntax.mpr (by decide)
  have v₂ : Valid shelfP₂ := valid_iff_syntax.mpr (by decide)
  have c₂ : Valid (shelfP₂++[shelfMiddle]) := valid_iff_syntax.mpr (by decide)
  have p₃ : Valid (shelfP₂++roots 40 8) := valid_iff_syntax.mpr (by decide)
  have r₂ : Valid (shelfP₂++roots 40 8++[shelfRelay₂]) :=
    valid_iff_syntax.mpr (by decide)
  have less₁ : Worlds.rightRoom shelfMiddle<Worlds.rightRoom shelfOuter :=
    Worlds.advancing_bounce_shrinks_right_room (t:=shelfReturn) v v₁ p₁ r₁
      (by decide) (by decide) (by decide) (fits_of_copy v₁ (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fits_of_copy r₁ (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  have less₂ : Worlds.rightRoom shelfLast<Worlds.rightRoom shelfMiddle :=
    Worlds.advancing_bounce_shrinks_right_room (t:=mapRow (act shelfRelay₁) shelfOlder)
      v₂ c₂ p₃ r₂ (by decide) (by decide) (by decide)
      (fits_of_copy c₂ (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fits_of_copy r₂ (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    ⟨([3,5,9,10,15,16],3),by decide,by decide,by decide,by decide⟩,
    ⟨shelfReturn,by decide,by decide,by decide,by decide⟩,
    ⟨([3,4,28,33,36,37],3),by decide,by decide,by decide,by decide⟩,
    ⟨mapRow (act shelfRelay₁) shelfOlder,by decide,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,by decide,less₂,less₁⟩

#print axioms two_literal_advances_spend_ancestral_right_room
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

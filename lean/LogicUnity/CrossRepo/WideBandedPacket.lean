import LogicUnity.CrossRepo.WideLinkedPacked
import LogicUnity.CrossRepo.WidePacketMacro

/-! The packet grammar can resume any nonempty linked
word with a certified band. Singleton-origin metadata
is not needed for this raw endpoint rule. -/
namespace LogicUnity.CrossRepo.WideBandedPacket

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideRibbonSeedLink WideLinkedPacked
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedX WidePackedWord WidePackedLocal
open LogicUnity.CrossRepo.WideBareBandBuild WidePacketMacro RawMacroLeaves RawNumericLeaves

def OpenPacket.coldShell {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ}
    {T : LastPacked L k d} (V : OpenPacket T) :
    ColdWord ((V.earlier++V.window)++[nodeRow V.owner (V.owner+V.window.length)]) k (H.depth+1) where
  older := V.earlier
  window := V.window
  u := H.anchor
  v := H.site
  owner := V.owner
  start := V.owner+V.window.length
  packed := V.packing
  base_in_older := V.baseIn
  owner_at := V.atOwner
  start_at := rfl
  bounded := by
    intro r hr z hz
    have h := (Packed.guard V.packing).names r hr z hz
    rw [V.packing.length_eq,←Nat.add_assoc]
    exact h.2
  stableOlder := V.stable
  localWindow := packed_local V.packing V.atOwner
  shape := rfl

def OpenPacket.live {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ}
    {T : LastPacked L k d} (V : OpenPacket T) : Opened (OpenPacket.coldShell V) where
  older := V.earlier
  window := V.window
  owner := V.owner
  older_at := V.atOwner
  stable := V.stable
  earlier := ⟨[],by simp [OpenPacket.coldShell]⟩
  packed := V.packing

def OpenPacket.state {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ}
    {T : LastPacked L k d} (V : OpenPacket T) : State k := .opened (OpenPacket.live V)

theorem OpenPacket.ready {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ}
    {T : LastPacked L k d} (V : OpenPacket T) (nonempty : T.packing.word≠[]) :
    (OpenPacket.state V).WeakReady :=
  ⟨⟨V.band⟩,fun e=>nonempty (V.word.symm.trans e)⟩

theorem all_caps {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.WeakReady)
    (x : Leaves (compiled even) s) : Nonempty (HeadExit x.1) := by
  obtain ⟨Q,t,path,exit⟩ := x
  exact weak_head_at_exit even (weak_before even path ready) exit

noncomputable def leafReader {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.WeakReady)
    (x : Leaves (compiled even) s) : HeadExit x.1 :=
  Classical.choice (all_caps even ready x)

theorem packed_exact {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.WeakReady)
    {α : Ordinal.{0}} : HasRankRaw s.code α ↔
      (∀ x : Leaves (compiled even) s,Ranked (leafReader even ready x).read) ∧
      α=⨆ x : Leaves (compiled even) s,value (leafReader even ready x).read := by
  let K := compiled even
  have existsRank : Ranked s.code ↔ ∀ x : Leaves K s,Ranked (leafReader even ready x).read := by
    rw [packet_rank_iff_bare even s]
    constructor
    · intro all x
      obtain ⟨t,path,exit⟩ := x.property
      obtain ⟨a,h⟩ := all t x.1 path exit
      exact ⟨a,(leafReader even ready x).rank_iff.mp h⟩
    · intro all t P path exit
      let x : Leaves K s := ⟨P,t,path,exit⟩
      obtain ⟨a,h⟩ := all x
      exact ⟨a,(leafReader even ready x).rank_iff.mpr h⟩
  have formula (β : Ordinal.{0}) (h : HasRankRaw s.code β) :
      β=⨆ x : Leaves K s,value (leafReader even ready x).read := by
    rw [packet_rank_sup_bare even s h]
    apply congrArg (fun f : Leaves K s→Ordinal.{0}=>⨆ x,f x)
    funext x
    have a := existsRank.mp ⟨β,h⟩ x
    exact value_eq ((leafReader even ready x).rank_iff.mpr (value_rank a))
  constructor
  · intro h
    exact ⟨existsRank.mp ⟨α,h⟩,formula α h⟩
  · rintro ⟨all,e⟩
    obtain ⟨β,h⟩ := existsRank.mpr all
    exact (formula β h |>.trans e.symm) ▸ h

theorem linked_exact {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d r : ℕ}
    {T : LastPacked L k d} (V : OpenPacket T) (even : k=2*r)
    (nonempty : T.packing.word≠[]) {α : Ordinal.{0}} :
    HasRankRaw P α ↔
      (∀ x : Leaves (compiled even) (OpenPacket.state V),
        Ranked (leafReader even (OpenPacket.ready V nonempty) x).read) ∧
      α=⨆ x : Leaves (compiled even) (OpenPacket.state V),
        value (leafReader even (OpenPacket.ready V nonempty) x).read :=
  V.rank_iff.trans (packed_exact even (OpenPacket.ready V nonempty))

end LogicUnity.CrossRepo.WideBandedPacket

#print axioms LogicUnity.CrossRepo.WideBandedPacket.packed_exact
#print axioms LogicUnity.CrossRepo.WideBandedPacket.linked_exact

import LogicUnity.Lanes.AstraA8.HistoryPhysicalRootRealization
import LogicUnity.Lanes.AstraA8.HistorySparseGapDilation
import LogicUnity.Lanes.AstraA8.HistorySparseDescent
import LogicUnity.Lanes.AstraA8.HistoryHardFresh

/-! Exact comparison of the original total-move
Clean Six saved worlds with sparse reindexing.
The archive enlargement is internal to the proof:
it is not an assertion that the original sparse
map extends in its unchanged receiving world. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {i n : ℕ} {D P : Pat}

def SameSixWorlds (n : ℕ) : Prop :=
  ∀ Γ : List ℕ, Γ.length=n → ∀ P : Pat, History.Real Γ P ↔ Worlds.Real Six Γ P

theorem six_blocks_equivalent_at_level (same : SameSixWorlds Γ.length) :
    History.Block Γ i D ↔ Worlds.Block Six Γ i D := by
  constructor
  · intro cert
    refine ⟨cert.1,?_⟩
    intro B sub f move K pin recv ok
    obtain ⟨after, h, total, agree⟩ := move.dilates
    let g := stretchArchive i (f i)
    have afterCut : Move (K.length+1) g := pin.symm ▸ after
    let V := B.map (mapRow f)
    let Q := rootRealization g K
    have kl := (Worlds.Real.base recv).1
    have kSix := six_closed.pre ok (List.prefix_append ..)
      (List.prefix_of_prefix_length_le ok.1.starts (List.prefix_append ..) kl)
    have src : Unbounded.Tape (K++V) := ⟨ok.1,ok.2.1⟩
    have old : Unbounded.Tape K := ⟨kSix.1,kSix.2.1⟩
    have padded : Unbounded.Tape Q := rootRealization_tape afterCut.mono afterCut.fix old
    have rq := root_padded_worlds_for six_root_policy (rootRealization_shadow afterCut.mono afterCut.fix)
      rootRealization_padding old padded recv
    obtain ⟨shadow,roots,target⟩ := rootRealization_append afterCut src kl
    have sixTarget := rootRealization_append_six afterCut ok kl
    have sameSaved : (Γ.map f).map g=Γ.map h := by
      rw [List.map_map]
      exact List.map_congr_left (fun x hs=>(agree x (.inr (.inl hs))).symm)
    have sameRows : V.map (mapRow g)=B.map (mapRow h) := by
      unfold V
      rw [List.map_map]
      apply List.map_congr_left
      intro r mr
      apply Prod.ext
      · simp only [Function.comp_apply,mapRow,List.map_map]
        exact List.map_congr_left (fun x mx=>(agree x (.inr (.inr (.inr ⟨r,mr,mx⟩)))).symm)
      rfl
    have bound : 0 < g (K.length+1) := by
      have gge : K.length+1 ≤ g (K.length+1) := afterCut.mono.id_le _
      omega
    have qp : Q.length+1=h i := by
      unfold Q
      rw [rootRealization_length,Nat.sub_add_cancel (by omega),pin,
        agree _ (.inr (.inr (.inl le_rfl)))]
    have real : History.Real (Γ.map h) Q := (same _ (List.length_map ..) _).mpr (sameSaved ▸ rq)
    have sixAt : Six (Q++B.map (mapRow h)) := sameRows ▸ sixTarget
    have ranked := cert.2 _ sub h total Q qp real sixAt
    have paddedRank : A (Q++V.map (mapRow g)) := sameRows.symm ▸ ranked
    exact (root_padded_rank_iff ⟨K++V,Q++V.map (mapRow g),g,shadow,src,target⟩ roots).mp paddedRank
  · intro cert
    refine ⟨cert.1,?_⟩
    intro B sub f total K pin recv ok
    have lo : 3 ≤ i := by
      have size := (History.Real.base recv).1
      by_contra! notHigh
      rw [total.fix _ (by omega)] at pin
      omega
    exact cert.2 _ sub f (SparseMove.total total lo) K pin
      ((same _ (List.length_map ..) _).mp recv) ok

/-- This is genuinely level-uniform: the induction
hypothesis is used at every remapped list of the
same length, not merely the original coordinates. -/
theorem six_worlds_equivalent_at_every_level (n : ℕ) : SameSixWorlds n := by
  induction n with
  | zero =>
    intro Γ h P
    have nil : Γ=[] := List.length_eq_zero_iff.mp h
    subst Γ
    rfl
  | succ n ih =>
    intro Γ h P
    cases Γ with
    | nil => simp at h
    | cons i Γ =>
      have level : Γ.length=n := by simpa using h
      rw [History.pushed,Worlds.pushed]
      have all : SameSixWorlds Γ.length := level.symm ▸ ih
      have block := six_blocks_equivalent_at_level (i:=i) (D:=P.drop (i-1)) all
      change
        (History.Real Γ P ∧ 3 ≤ i ∧ i ≤ P.length ∧ History.Real Γ (P.take (i-1)) ∧ History.Block Γ i (P.drop (i-1))) ↔
        (Worlds.Real Six Γ P ∧ 3 ≤ i ∧ i ≤ P.length ∧ Worlds.Real Six Γ (P.take (i-1)) ∧ Worlds.Block Six Γ i (P.drop (i-1)))
      rw [ih Γ level P,ih Γ level (P.take (i-1)),block]

theorem six_real_iff_sparse : History.Real Γ P ↔ Worlds.Real Six Γ P :=
  six_worlds_equivalent_at_every_level Γ.length Γ rfl P

theorem six_block_iff_sparse : History.Block Γ i D ↔ Worlds.Block Six Γ i D :=
  six_blocks_equivalent_at_level (six_worlds_equivalent_at_every_level Γ.length)

theorem sparse_six_stage_eq (n : ℕ) :
    stage n=Worlds.stage Six n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stage,Worlds.stage,ih]
    rfl

theorem sparse_six_real_eq : Real Γ P ↔ Worlds.Real Six Γ P := by
  unfold Real Worlds.Real
  rw [sparse_six_stage_eq]

theorem total_real_iff_legacy_sparse : History.Real Γ P ↔ Real Γ P :=
  six_real_iff_sparse.trans sparse_six_real_eq.symm

theorem total_block_iff_legacy_sparse : History.Block Γ i D ↔ Block Γ i D := by
  rw [six_block_iff_sparse]
  unfold Block Moves Worlds.Block Worlds.Moves
  simp only [sparse_six_real_eq]

/-- The exact HardFresh problem can be stated using
the actual sparse Six saved worlds. No unbounded
clean-width rank test is silently introduced. -/
theorem hardFresh_iff_sparse :
    History.HardFresh ↔
      ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
        Six (W++[q]) → 3≤hd q → q.1.length=6 → Raw.case (W++[q])=.M →
        (∃ t∈spanRows W q,src t < cutLo q ∧ cutLo q < act q (src t) ∧
          ∀ y∈Γ,y < act q (src t)) →
        ¬History.SimpleStem W q Γ → Ranked (W++[q]) := by
  unfold History.HardFresh
  simp only [total_real_iff_legacy_sparse]

#print axioms six_real_iff_sparse
#print axioms six_block_iff_sparse
#print axioms hardFresh_iff_sparse
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

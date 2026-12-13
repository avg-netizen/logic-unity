import LogicUnity.Lanes.AstraA8.HistorySixSparseEquivalence
import LogicUnity.Lanes.AstraA8.HistoryArchiveGuardRootPadding

/-! Padding makes a compressed sparse test total
without changing its live-receipt measure or hiding
its exact archive-only obstruction. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q D : Pat} {g : ℕ→ℕ} {Γ : List ℕ} {L : Finset ℕ} {r : R} {i x : ℕ}

theorem singleton_archive_probe (paid : x∈Γ) (high : 3≤x) :
    archiveDormantGuard [x] ∅ (hd r) P r=true ↔ x∉liveLowerReceipts Γ P r := by
  rw [archiveDormantGuard_iff]
  apply Iff.not
  constructor
  · rintro ⟨s,ms,y,my,⟨_,earlier,eq,_⟩,_⟩
    obtain rfl := List.mem_singleton.mp eq
    exact liveLowerReceipts_mem.mpr ⟨paid,earlier,s,ms,my⟩
  · intro active
    obtain ⟨_,earlier,s,ms,used⟩ := liveLowerReceipts_mem.mp active
    exact ⟨s,ms,x,used,⟨high,earlier,by simp,by simp⟩,earlier⟩

theorem root_padding_transports_live_receipts
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (vp : Valid P) (vq : Valid Q) (row : RowAt i r) (pos : 0 < cutLo r)
    (high : ∀ x∈Γ,3≤x) :
    liveLowerReceipts (Γ.map g) Q (roleRow g r)=(liveLowerReceipts Γ P r).image g := by
  have test (x : ℕ) (mx : x∈Γ) :
      g x∈liveLowerReceipts (Γ.map g) Q (roleRow g r) ↔ x∈liveLowerReceipts Γ P r := by
    have core := root_padding_preserves_dormant_archive_guard
      (Δ:=[x]) (L:=∅) (b:=hd r) h roots vp vq row pos
    rw [show [x].map g=[g x] from rfl,Finset.image_empty,←role_head (g:=g) row] at core
    have a := singleton_archive_probe (P:=Q) (r:=roleRow g r) (List.mem_map_of_mem mx)
      ((high _ mx).trans (h.mono.id_le _))
    have b := singleton_archive_probe (P:=P) (r:=r) mx (high _ mx)
    exact not_iff_not.mp (a.symm.trans ((congrArg (·=true) core).to_iff.trans b))
  ext y
  constructor
  · intro my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (liveLowerReceipts_mem.mp my).1
    exact Finset.mem_image_of_mem _ ((test x mx).mp my)
  · rintro m
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp m
    exact (test x (liveLowerReceipts_mem.mp mx).1).mpr mx

theorem root_padding_preserves_live_mass
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (vp : Valid P) (vq : Valid Q) (row : RowAt i r) (pos : 0 < cutLo r)
    (high : ∀ x∈Γ,3≤x) :
    liveMass (Γ.map g) Q (roleRow g r)=liveMass Γ P r := by
  unfold liveMass
  rw [root_padding_transports_live_receipts h roots vp vq row pos high,
    Finset.card_image_of_injective _ h.mono.injective]
  have ar : arity (roleRow g r)=arity r := by
    unfold arity
    rw [role_length (by have := row.nontrivial;omega)]
    rfl
  rw [ar]

theorem tileFields_map (D : Pat) (g : ℕ→ℕ) :
    tileFields (D.map (mapRow g))=(tileFields D).image g := by
  ext y
  rw [tileFields_mem,Finset.mem_image]
  constructor
  · rintro ⟨s,ms,m⟩
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ms
    obtain ⟨x,mx,e⟩ := List.mem_map.mp m
    exact ⟨x,tileFields_mem.mpr ⟨t,mt,mx⟩,e⟩
  · rintro ⟨x,mx,rfl⟩
    obtain ⟨s,ms,used⟩ := tileFields_mem.mp mx
    exact ⟨mapRow g s,List.mem_map_of_mem ms,List.mem_map_of_mem used⟩

/-- In an affine-tail physical realization, the
same complete guard checks the original sparse
counterexample and its padded total test. -/
theorem archiveMassGuard_realization
    (move : Move (P.length+1) g) (v : Unbounded.Tape P)
    (row : RowAt i r) (late : P.length+1≤ i) (pos : 0 < cutLo r) :
    archiveMassGuard (Γ.map g) (L.image g) (rootRealization g P) (D.map (mapRow g)) (mapRow g r)=
      archiveMassGuard Γ L P D r := by
  have sh : RoleShadow g P (rootRealization g P) := rootRealization_shadow move.mono move.fix
  have root : RootPadding g P (rootRealization g P) := rootRealization_padding
  have w := rootRealization_tape move.mono move.fix v
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le late
  have adj : g (i+1)=g i+1 := by rw [e,show P.length+1+a+1=P.length+1+(a+1) by omega,move.add,move.add];omega
  have core := root_padding_preserves_dormant_archive_guard
    (Δ:=Γ) (L:=L∪tileFields D) (b:=hd r) sh root v.1 w.1 row pos
  rw [←role_head (g:=g) row,role_eq_map row adj,Finset.image_union,←tileFields_map] at core
  exact core

#print axioms root_padding_transports_live_receipts
#print axioms root_padding_preserves_live_mass
#print axioms archiveMassGuard_realization
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

import LogicUnity.CrossRepo.RoadCrossRootPlainBlocks

/-! # Leaves given by their rows, and small blocks (appendix B of the exposition): assembled blocks, or read by `describe` -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open BOPath.Above.Product (epsStep epsilon_jump)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Tm)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix note_exists)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc (rootZero)
open PointerCover.Stack.Mixed.Normal (describe)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo pathLeaf Reads Sound nat_val)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (smallG leafG toNote toNote_repr)

private abbrev O := Ordinal.{0}
variable {U V X : Tape} {k n : ℕ} {x : O} {A B : Tm} {L : Tape → Option Tm}

/-- **The blocks that the reader of the library accepts, for a large enough number n, are the assembled blocks of appendix C.** -/
theorem read_iff : (∃ n A, expo (pathLeaf epsStep n) (U.length+1) U = some A ∧ x = ω^Tm.val A) ↔ Assembled U x := by
  rw [assembled_iff]
  constructor
  · rintro ⟨n,A,h,rfl⟩
    obtain ⟨y,p⟩ := Calc.Gen.expo_assembled (fun h => Tm.pathLeaf_sound epsilon_jump n h) (fun h => Calc.Gen.path_assembled h) _ h
    have r := Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump n h) _ h
    rwa [Raw.hasRankRaw_unique r.2.rank p.block.rank]
  · intro p
    have q := p.block
    obtain ⟨_,b,_⟩ := p
    obtain ⟨N,h⟩ := Tm.builds_ex b
    obtain ⟨A,e,r⟩ := (h N le_rfl).get (Tm.pathLeaf_sound epsilon_jump N) (Nat.lt_succ_self _)
    exact ⟨N,A,e,Raw.hasRankRaw_unique q.rank r.2.rank⟩

/-- **The small blocks are the assembled blocks with rank below ε₀.** -/
theorem small_iff : (∃ n f, smallG n X = some f ∧ x = ω^f.repr) ↔ Assembled X x ∧ x < ε₀ := by
  constructor
  · rintro ⟨n,f,h,rfl⟩
    obtain ⟨A,e,h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨read_iff.mp ⟨n,A,e,by rw [toNote_repr h]⟩,?_⟩
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (Calc.Gen.note_lt f)).trans_eq (eps_fix 0)
  · rintro ⟨p,l⟩
    obtain ⟨n,A,e,rfl⟩ := read_iff.mpr p
    have q := (Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump n h) _ e).1
    obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp (Calc.Gen.toNote_some q ((right_le_opow _ one_lt_omega0).trans_lt l))
    exact ⟨n,f,by rw [smallG,e]; exact h,by rw [toNote_repr h]⟩

/-- **The leaves.** The block of a leaf that is given by its rows is a block read by `describe`, or an assembled block whose rank is an epsilon number. -/
theorem leaf_iff : (∃ n, (leafG n U).isSome = true) ↔
    (describe (epsStep 5) (stem ++ U)).isSome = true ∨ ∃ x, Assembled U x ∧ ω^x = x := by
  rw [stem_eq]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    rcases Tm.orElse_cases h with h|h
    · obtain ⟨u,h,_⟩ := Option.map_eq_some_iff.mp h
      exact .inl (by rw [h]; rfl)
    · obtain ⟨A,e,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next f =>
        refine .inr ⟨_,read_iff.mp ⟨n,_,e,rfl⟩,?_⟩
        rw [Tm.val_atom,eps_fix,eps_fix]
      next => cases h
  · rintro (h|⟨x,p,fx⟩)
    · exact ⟨0,Tm.orElse_left (by rw [Option.isSome_map]; exact h)⟩
    · obtain ⟨n,A,e,q⟩ := read_iff.mpr p
      have nf := (Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump n h) _ e).1
      obtain ⟨b,rfl⟩ : ∃ b, ε_ b = x := by
        obtain ⟨b,h⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr fx
        exact ⟨b,(epsilon_eq_deriv _).trans h⟩
      have lb : b < (ω:O)^(ω:O) := epsilon_jump.normal.strictMono.lt_iff_lt.mp (assembled_iff.mp p).bound
      obtain ⟨f,rfl⟩ := note_exists (lb.trans (((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)).trans_eq (eps_fix 0)))
      have q : Tm.val A = Tm.val (.ep f .z) := by
        rw [Tm.val_atom]
        exact (isNormal_opow one_lt_omega0).strictMono.injective (q.symm.trans (eps_fix _).symm)
      obtain rfl := Tm.val_inj nf (Tm.nf_atom f) q
      refine ⟨n,Tm.orElse_right ?_⟩
      rw [e]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.read_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.small_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.leaf_iff

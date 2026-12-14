import LogicUnity.CrossRepo.ReflectionLockedCompletion
import LogicUnity.CrossRepo.ReflectionNoncanonicalExcess

/-! The generic locked-completion theorem has a literal witness with
a suitable high row, forbidden by Clean. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves
open SingleChain

/-- A contiguous singleton active row satisfies the empty ordinal
gap condition, including when the row is suitable. -/
noncomputable def lockedSingle (n s : ℕ) (nPos : 0 < n) :
    LockedSys (Ω := Carrier) where
  toSys := system n s nPos
  locked := by
    rintro xs l ⟨rfl,rfl⟩ length steps lo hi lh hh ⟨x,xlo,xhi⟩
    have nlen : n+1=2*l+1 := by simpa [chain] using length
    have bL : l-1<n+1 := by omega
    have bR : l<n+1 := by omega
    have eqL : high (l-1)=lo := by
      simpa [chain,List.getElem?_map,List.getElem?_range bL] using lh
    have eqR : high l=hi := by
      simpa [chain,List.getElem?_map,List.getElem?_range bR] using hh
    rw [← eqL] at xlo
    rw [← eqR] at xhi
    cases x with
    | inl j => exact Sum.Lex.not_inr_lt_inl xlo
    | inr j =>
      have a : l-1<j := Sum.Lex.inr_lt_inr_iff.mp xlo
      have b : j<l := Sum.Lex.inr_lt_inr_iff.mp xhi
      omega

def suitableProbe : Pat :=
  base ++ [([0,1,2,3,4],2),([0,1,2,4,5],2),([0,1,2,5,6],2),([3,4,5,6,7],2)]

theorem suitableProbe_valid : Valid suitableProbe := valid_iff_syntax.mpr (by decide)

theorem suitableProbe_mild : MildTape suitableProbe := by
  intro r hr h
  simp only [suitableProbe,base,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [fromEnd] at h
  · simp [fromEnd] at h
  · exact .inl ⟨3,4,rfl⟩
  · exact .inl ⟨4,5,rfl⟩
  · exact .inl ⟨5,6,rfl⟩
  · exact .inr (.inr (by decide))

theorem suitableProbe_cert : Cert (lockedSingle 4 2 (by decide)).toSys suitableProbe chart := by
  refine ⟨fun _ _ lt _ => chart_strictMono lt,?_⟩
  intro r hr
  simp only [suitableProbe,base,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · intro _
    exact ⟨rfl,rfl⟩
  · simp

theorem suitableProbe_not_clean : ¬ Clean suitableProbe := by
  intro h
  have bad := h ([3,4,5,6,7],2) (by decide) (by decide)
  rcases bad with ⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩ | ⟨_,even⟩
  · simp at eq
  · simp at eq
  · contradiction

theorem suitableProbe_ranked : Ranked suitableProbe := by
  letI : WellFoundedLT Carrier := ⟨Sum.lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf⟩
  exact ranked_of_locked (lockedSingle 4 2 (by decide)) suitableProbe_valid
    suitableProbe_mild suitableProbe_cert

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.lockedSingle
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.suitableProbe_not_clean
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.suitableProbe_ranked

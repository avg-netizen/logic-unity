import LogicUnity.CrossRepo.ReflectionLayeredLocked
import LogicUnity.CrossRepo.ReflectionLockedSingleton
import LogicUnity.CrossRepo.ReflectionLockedFamily

/-! A literal limit tape outside Clean and with a suitable high hull
strictly inside (not disjoint from) its pointer hull. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves
open RecursiveTriples SingleChain Ordinal Cardinal


def nested : Pat :=
  base ++ [([0,1,2,3,4],2),([0,1,2,4,5],2),([0,1,2,5,6],2),([0,1,2,6,7],2),
    ([4,5,6,7,8],2),([0,1,2,8,9],2),([0,1,2,3,9,10],3)]

theorem nested_valid : Valid nested := valid_iff_syntax.mpr (by decide)
theorem nested_limit : LogicUnity.TrackA.Raw.case nested = .limit := by decide

theorem nested_mild : MildTape nested := by
  intro r hr w
  simp only [nested,base,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [fromEnd] at w
  · simp [fromEnd] at w
  · exact .inl ⟨3,4,rfl⟩
  · exact .inl ⟨4,5,rfl⟩
  · exact .inl ⟨5,6,rfl⟩
  · exact .inl ⟨6,7,rfl⟩
  · exact .inr (.inr (by decide))
  · exact .inl ⟨8,9,rfl⟩
  · exact .inr (.inl ⟨3,9,10,by decide,rfl⟩)

theorem nested_not_clean : ¬ Clean nested := by
  intro h
  have e := h ([4,5,6,7,8],2) (by decide) (by decide)
  change Nice ([4,5,6,7,8],2) at e
  simp [Nice,suitable] at e

theorem nested_not_separated :
    ¬ ∀ u ∈ NativeWindows nested, ∀ w ∈ NativeWindows nested,
      u≠w → Separated.Before u w ∨ Separated.Before w u := by
  intro H
  let u : Separated.Window := ⟨[4,5,6,7],8,2⟩
  let w : Separated.Window := ⟨[3,9],10,1⟩
  have uN : u∈NativeWindows nested := Or.inl ⟨([4,5,6,7,8],2),by decide,by decide,rfl⟩
  have wN : w∈NativeWindows nested := Or.inr ⟨3,9,10,by decide,rfl⟩
  have ne : u≠w := by intro h; have bad : (8:ℕ)=10 := congrArg Separated.Window.top h; omega
  rcases H _ uN _ wN ne with uw | wu
  · exact (by decide : ¬ (8:ℕ)<3) (uw 8 (by decide) 3 (by decide))
  · exact (by decide : ¬ (10:ℕ)<4) (wu 10 (by decide) 4 (by decide))

private noncomputable abbrev κ : Cardinal.{0} := ℵ_ (0+1)
private abbrev I := RegPoint κ
private abbrev Inner := SingleChain.Carrier
private abbrev Outer := Layered.Carrier I Inner
private theorem unc : ℵ₀<κ := by simp

private noncomputable def place (X : ℕ → I) (n : ℕ) : Outer :=
  if 3 < n ∧ n < 9 then fiber (X 3) (high (n-4)) else
    if n=10 then anchor (regSucc unc (X 9)) else anchor (X n)

private theorem place_inc {X : ℕ → I} (inc : StrictMono X)
    (gap : ∀ i, regSucc unc (X i)<X (i+1)) : StrictMono (place X) := by
  intro n m nm
  have low (i : ℕ) (h : ¬ (3 < i ∧ i < 9)) (g : i≠10) : place X i=anchor (X i) := by
    simp [place,h,g]
  have inner (i : ℕ) (h : 3 < i ∧ i < 9) : place X i=fiber (X 3) (high (i-4)) := by
    simp [place,h]
  have cap : place X 10=anchor (regSucc unc (X 9)) := by simp [place]
  by_cases hn : 3 < n ∧ n < 9 <;> by_cases hm : 3 < m ∧ m < 9
  · rw [inner _ hn,inner _ hm]
    apply (ReflectionCompletion.BlockSum.lt_iff ..).2
    refine Or.inr ⟨rfl,?_⟩
    change (↑(high (n-4)) : WithBot Inner)<↑(high (m-4))
    exact WithBot.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mpr (by omega))
  · rw [inner _ hn]
    have m9 : 9≤m := by omega
    by_cases e : m=10
    · subst m
      rw [cap]
      exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl ((inc (by decide : 3 < 9)).trans (point_lt_succ unc _)))
    · rw [low _ hm e]
      exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (inc (by omega)))
  · have n3 : n≤3 := by omega
    rw [low _ hn (by omega),inner _ hm]
    rcases lt_or_eq_of_le n3 with h | rfl
    · exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (inc h))
    · exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inr ⟨rfl,WithBot.bot_lt_coe _⟩)
  · by_cases en : n=10
    · subst n
      rw [cap,low _ hm (by omega)]
      exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl ((gap 9).trans (inc (by omega))))
    · rw [low _ hn en]
      by_cases em : m=10
      · subst m
        rw [cap]
        exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl ((inc.monotone (by omega : n≤9)).trans_lt (point_lt_succ unc _)))
      · rw [low _ hm em]
        exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (inc nm))

theorem nested_ranked : Ranked nested := by
  let q : I := ⟨0,ord_pos.mpr (zero_le.trans_lt unc)⟩
  obtain ⟨X,_,inc,gap,_,edges⟩ := countable_marked_ladder q
  letI : WellFoundedLT Inner := ⟨Sum.lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf⟩
  letI : WellFoundedLT Outer := ⟨(wellFounded_lt (α := I)).prod_lex (wellFounded_lt (α := WithBot Inner))⟩
  let S := lockedSingle 4 2 (by decide)
  apply ranked_of_locked (system S) nested_valid nested_mild (θ := place X)
  refine ⟨fun i j ij _ => place_inc inc gap ij,?_⟩
  intro r hr
  simp only [nested,base,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Holds,hd]
  · have f : S.Act (chain 4) 2 := ⟨rfl,rfl⟩
    have term := local_fact S (X 3) f
    simpa [place,chain,List.range_succ] using term
  · have t := top_down (edges 3 9 (by decide))
      (point_lt_succ unc (X 9)) (point_lt_succ unc (regSucc unc (X 9)))
    simpa [place] using horizontal_fact S t

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered.nested_ranked

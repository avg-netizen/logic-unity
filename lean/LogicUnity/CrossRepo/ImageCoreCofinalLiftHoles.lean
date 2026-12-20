import LogicUnity.CrossRepo.ImageCoreCofinalLiftDemand

/-!
# Cofinal failures of one fixed positive terminal sign

If the first marked obstruction is later than D, one true terminal
row at D fails arbitrarily late below D. The head of that very row
reaches every point before the positive jump threshold. In the
proper limit case, every failure of cofinal signed copying must
therefore force D itself to stay high.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "B" => reachBound reg

def Holes (d : Ω) (xs : List Ω) (l : ℕ) : Prop :=
  Fact (xs ++ [d]) l ∧ ∀ b < d, ∃ y < d, b < y ∧ ¬ Fact (xs ++ [y]) l

theorem TailSplit.holes (t : TailSplit reg d) (e : D < d) :
    ∃ xs l, Holes D xs l := by
  classical
  obtain ⟨F,_,j⟩ := t.fails reg e
  by_contra! no
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have bound (i : List Ω × ℕ) : ∃ b < D, Fact (i.1 ++ [D]) i.2 →
      ∀ y < D, b < y → Fact (i.1 ++ [y]) i.2 := by
    by_cases h : Fact (i.1 ++ [D]) i.2
    · have n : ¬∀ b < D, ∃ y < D, b < y ∧ ¬Fact (i.1 ++ [y]) i.2 :=
        fun k => no _ _ ⟨h,k⟩
      push Not at n
      obtain ⟨b,x,v⟩ := n
      exact ⟨b,x,fun _ => v⟩
    exact ⟨_,botI_lt_leastPosCoreI reg,fun k => (h k).elim⟩
  choose w v using bound
  let M := insert (botI reg) (T.image w)
  have a : M.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have low : M.max' a < D := by
    rcases Finset.mem_insert.mp (M.max'_mem a) with h|h
    · exact h.trans_lt (botI_lt_leastPosCoreI reg)
    obtain ⟨i,_,p⟩ := Finset.mem_image.mp h
    exact p.symm.trans_lt (v i).1
  obtain ⟨y,g,b,k⟩ := j _ low
  apply k
  intro xs l h
  have sh := fact_shape h.2
  have sel := sorted_test (List.pairwise_append.mp sh.1).1 h.1
  have z := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
  rw [Finset.length_sort] at z
  have ln : l < F.card+1 := by
    have r := sh.2.2
    simp only [List.length_append,List.length_singleton] at r
    omega
  have i : (xs,l) ∈ T := Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr ln⟩
  exact ⟨h.1,(v (xs,l)).2 h.2 _ g ((M.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i))).trans_lt b)⟩

theorem Holes.long (v : Holes D xs l) : l+2 ≤ (xs ++ [D]).length := by
  let M := insert (botI reg) xs.toFinset
  have a : M.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have low : M.max' a < D := (Finset.mem_insert.mp (M.max'_mem a)).elim
    (fun k => k.trans_lt (botI_lt_leastPosCoreI reg))
    (fun k => before_last v.1 _ (List.mem_toFinset.mp k))
  obtain ⟨y,_,h,j⟩ := v.2 _ low
  by_contra! n
  exact j ((fact_iff_shape_of_len_lt (by simpa using n)).mpr (shape_smaller (fact_shape v.1)
    (fun _ i => (M.le_max' _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr i))).trans_lt h)))

theorem Holes.band (v : Holes D xs l) :
    ∃ x y, xs.head? = some x ∧ Beyond reg x y D ∧ J ≤ B x ∧ B x < D := by
  have n := v.long reg
  have len : l < xs.length := by simp only [List.length_append,List.length_singleton] at n;omega
  have q := pivot_triple v.1 n (c:=D) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left len] at q
  let x := xs[0]'(by omega)
  have h : xs.head? = some x := by rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
  have xd : x < D := before_last v.1 _ (List.getElem_mem _)
  have bd := reachBound_lt_D reg xd
  refine ⟨x,_,h,⟨xd,q,reachMax_lt_D reg xd⟩,?_,bd⟩
  by_contra! m
  have t := posNext_lt_D_of_lt_jumpThreshold reg m
  have safe : Safe x (B x) := safe_of_stop (reachBound_mem reg xd).1 (reachBound_mem reg xd).2
  have w (y) (i : y ∈ xs) : y < B x := by
    have r : Reach x y := by
      have g := reach_member v.1 n (p:=y) (by rw [List.dropLast_concat];exact i)
      rw [List.getElem_append_left (by omega)] at g
      exact g
    exact (reach_le_reachMax reg xd r).trans_lt (reachMax_lt_reachBound reg xd)
  have cb := (Iio_leastPosCoreI_countable reg).mono
    (show Set.Iio (B x) ⊆ Set.Iio D from fun _ l => l.trans bd)
  have k := (posNext_spec reg cb).2.1
  obtain ⟨y,_,u,o⟩ := v.2 _ t
  exact o (change (posCovers_mono_right u.le k) (posCovers_mono_right t.le k)
    safe h w v.1)

theorem TailSplit.jump (t : TailSplit reg d) (e : D < d) : J < D := by
  obtain ⟨_,_,v⟩ := t.holes reg e
  obtain ⟨_,_,_,_,k,w⟩ := v.band reg
  exact k.trans_lt w

theorem cofinal_marked_iff (eq : J = D) :
    ¬CofinalSignedCopy reg D ↔ Marked reg D := by
  refine ⟨?_,fun h => (marked_iff reg).mpr ⟨D,h⟩⟩
  intro n
  obtain ⟨d,t,_,k,w,_⟩ := marked_stage reg n
  rcases t.eq_or_lt with r|r
  · rwa [r]
  exact (eq.not_lt (w.jump reg r)).elim

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TailSplit.holes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.band
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TailSplit.jump
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_marked_iff

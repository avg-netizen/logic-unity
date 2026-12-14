import LogicUnity.CrossRepo.RawCompleteReduction
import LogicUnity.CrossRepo.ReflectionTernaryTerminalTapes

/-! Completing the last row in advance is not a numerical-rank
invariant, despite exact normalization for genuine limit openings.
The extra source pin changes which address reads are legal. -/
namespace LogicUnity.CrossRepo.RawCompletionRankShift

open LogicUnity.TrackA LogicUnity.TrackA.Raw Ordinal
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawStableCopy
open RawCompletionNormal RawNormalizationReduction RawLiteralReach RawRankBound RawMacroLeaves
open RawStableSweep RawSpineCompletion
open RawStablePrefixAccess RawCallOrder RawTransientClosure RawOrderedCopy
open LogicUnity.Lanes.AstraA8 LogicUnity.Lanes.AstraA2
open ReflectionCertificates.RecursiveTriples

private def root (i : ℕ) : Row × ℕ := ([0,1,2,i,i+1],2)
private def leaf (p i : ℕ) : Row × ℕ := ([0,1,2,p,i,i+1],3)
private def prefixTape : Pat :=
  base ++ [root 3,root 4,root 5,root 6,leaf 5 7,root 8,leaf 6 9]

def uncompleted : Pat := prefixTape ++ [([3,4,9,10,11],2)]
def onlyEven : Pat := prefixTape ++ [([3,4,6,9,10,11],3)]
def normalized : Pat := onlyEven ++ [([3,4,6,9,10,11,12],3)]

def longChild : Pat := prefixTape ++ [root 10,root 11,root 12,leaf 11 13,root 14]
def shortChild : Pat := prefixTape ++ [root 10,root 11]

theorem uncompleted_valid : Valid uncompleted := valid_iff_syntax.mpr (by decide)
theorem normalized_valid : Valid normalized := valid_iff_syntax.mpr (by decide)
theorem longChild_valid : Valid longChild := valid_iff_syntax.mpr (by decide)
theorem shortChild_valid : Valid shortChild := valid_iff_syntax.mpr (by decide)
theorem precomplete : fullcomp uncompleted 10 = normalized := by decide
theorem uncompleted_M : case uncompleted = .M ∧ M uncompleted=some longChild := by decide
theorem normalized_delete : case normalized = .del ∧ normalized.dropLast=onlyEven := by decide
theorem onlyEven_M : case onlyEven = .M ∧ M onlyEven=some shortChild := by decide
theorem longChild_succ : case longChild = .successor := by decide
theorem short_prefix : longChild.dropLast.take shortChild.length = shortChild := by decide

private theorem long_clean : Clean longChild := by
  intro r hr pos
  simp only [longChild,prefixTape,base,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | done | (exfalso; exact (by decide : ¬ 3≤fromEnd _ 2) pos) | decide

private theorem long_terminal : TerminalTriples longChild := by
  constructor
  · intro r hr high
    simp only [longChild,prefixTape,base,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact (by decide : ¬ 3≤hd _) high |>.elim
  · intro a b c edge
    have hdemand (x y z : ℕ) (d : Demand longChild x y z) :
        (x=5 ∧ y=7 ∧ z=8) ∨ (x=6 ∧ y=9 ∧ z=10) ∨ (x=11 ∧ y=13 ∧ z=14) := by
      rcases d with ⟨hx,hm⟩ | hm
      · simp [longChild,prefixTape,root,leaf,base] at hm
        omega
      · simpa [longChild,prefixTape,root,leaf,base] using hm
    have shape := hdemand _ _ _ edge
    refine ⟨?_,?_⟩
    · rintro ⟨x,y,d⟩
      have alt := hdemand _ _ _ d
      rcases shape with h|h|h <;> rcases alt with k|k|k <;> omega
    · rintro ⟨x,y,d⟩
      have alt := hdemand _ _ _ d
      rcases shape with h|h|h <;> rcases alt with k|k|k <;> omega

private theorem stableBeforeLast : Stable longChild.dropLast := by
  intro D r hr awake
  simp only [longChild,prefixTape,base,List.cons_append,List.nil_append,
    List.dropLast_cons_cons,List.dropLast_singleton,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try simp [root,leaf,suitable] at awake
  all_goals
    apply triv_of_predecessor (by decide)
    change fromEnd ((longChild.dropLast ++ D).getD (2-1) ([],0)).1 3 ≤ 1
    simp [longChild,prefixTape,base,fromEnd]

theorem rank_shift :
    ∃ α β : Ordinal.{0}, HasRankRaw normalized α ∧ HasRankRaw uncompleted β ∧ HasRankRaw longChild β ∧ α<β := by
  have longRank := ranked_of_terminalTriples longChild_valid long_clean long_terminal
  obtain ⟨β,pre⟩ := ranked_on_call (p := longChild) (q := longChild.dropLast)
    ⟨0,by simp [rawStep,longChild_succ]⟩ longRank
  have bound : Bounded β longChild.dropLast := ⟨β,pre,le_rfl⟩
  have dv := longChild_valid.dropLast (by decide)
  have reaches := complete_prefix_reached dv stableBeforeLast bound.ranked
    (k := shortChild.length) (by decide) (by decide)
  rw [short_prefix] at reaches
  obtain ⟨α,small,le⟩ := bound_on_path reaches bound
  have nr : HasRankRaw normalized α := .del normalized_delete.1
    (normalized_delete.2 ▸ (.trans onlyEven_M.1 onlyEven_M.2 small))
  have pr : HasRankRaw uncompleted (β+1) :=
    .trans uncompleted_M.1 uncompleted_M.2 (.succ longChild_succ pre)
  exact ⟨α,β+1,nr,pr,.succ longChild_succ pre,le.trans_lt (lt_add_one _)⟩

theorem no_literal_simulation : ¬ Reaches normalized longChild := by
  intro path
  obtain ⟨α,β,n,_,long,ab⟩ := rank_shift
  obtain ⟨γ,r,bound⟩ := bound_on_path path (show Bounded α normalized from ⟨α,n,le_rfl⟩)
  rw [hasRankRaw_unique r long] at bound
  exact (not_lt_of_ge bound) ab

/-- The witness really is the decreasing completion normal form,
not merely an arbitrary intermediate face. -/
private theorem sweep_result {P : Pat} (v : Valid P) :
    let Q := (schedule P P.length).foldl (fun X i => fullcomp X (i+1)) P
    Normalizes P Q ∧ Stable Q := by
  dsimp
  have go : Normalizes P ((schedule P P.length).foldl (fun X i=>fullcomp X (i+1)) P) :=
    sweep_normalizes P P.length le_rfl rfl
  exact ⟨go,to_stable (completes_valid go v)
    (sweep_ready P P.length v le_rfl rfl (fun j ge lt => (Nat.not_lt_of_ge ge lt).elim))⟩

theorem normalized_complete : Normalizes uncompleted normalized ∧ Stable normalized := by
  have computed : (schedule uncompleted uncompleted.length).foldl
      (fun X i => fullcomp X (i+1)) uncompleted = normalized := by decide
  simpa only [computed] using sweep_result uncompleted_valid

private def risePrefix : Pat :=
  base ++ [root 3,root 4,leaf 4 5,root 6,root 7,root 8,leaf 7 9]
def riseRaw : Pat := risePrefix ++ [([3,5,9,10,11],2)]
def riseEven : Pat := risePrefix ++ [([3,5,7,9,10,11],3)]
def riseNorm : Pat := riseEven ++ [([3,5,7,9,10,11,12],3)]
def riseChild : Pat := riseEven ++ [root 11,root 12]

theorem rise_normalized : Normalizes riseRaw riseNorm ∧ Stable riseNorm := by
  have v : Valid riseRaw := valid_iff_syntax.mpr (by decide)
  have computed : (schedule riseRaw riseRaw.length).foldl
      (fun X i => fullcomp X (i+1)) riseRaw = riseNorm := by decide
  simpa only [computed] using sweep_result v

private theorem risePrefix_clean : Clean risePrefix := by
  intro r mem pos
  simp only [risePrefix,base,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | (exfalso; exact (by decide : ¬ 3≤fromEnd _ 2) pos) | decide

private theorem risePrefix_terminal : TerminalTriples risePrefix := by
  constructor
  · intro r mem high
    simp only [risePrefix,base,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact (by decide : ¬ 3≤hd _) high |>.elim
  · have heads (a b c : ℕ) (h : Demand risePrefix a b c) :
        (a=4 ∧ b=5 ∧ c=6) ∨ (a=7 ∧ b=9 ∧ c=10) := by
      rcases h with ⟨ha,hm⟩ | hm
      · simp [risePrefix,base,root,leaf] at hm
        omega
      · simpa [risePrefix,base,root,leaf] using hm
    intro a b c h
    have shapes := heads _ _ _ h
    refine ⟨?_,?_⟩
    · rintro ⟨x,y,d⟩
      have d' := heads _ _ _ d
      rcases d' with hd|hd <;> rcases shapes with hs|hs <;> omega
    · rintro ⟨x,y,d⟩
      have d' := heads _ _ _ d
      rcases d' with hd|hd <;> rcases shapes with hs|hs <;> omega

theorem rank_rise :
    ∃ α : Ordinal.{0}, HasRankRaw riseRaw α ∧ HasRankRaw riseNorm ((α+1)+1) := by
  have v : Valid risePrefix := valid_iff_syntax.mpr (by decide)
  obtain ⟨α,h⟩ := ranked_of_terminalTriples v risePrefix_clean risePrefix_terminal
  have raw : HasRankRaw riseRaw α := .del (by decide) h
  have even : HasRankRaw riseEven α := .del (by decide) h
  have s1 : HasRankRaw (riseEven++[root 11]) (α+1) := .succ (by decide) even
  have s2 : HasRankRaw riseChild ((α+1)+1) := .succ (by decide) s1
  exact ⟨α,raw,.trans (by decide) (by decide) s2⟩

private def roots (i n : ℕ) : Pat := (List.range' i n).map root

private theorem roots_append (i n k : ℕ) :
    roots i (n+k) = roots i n ++ roots (i+n) k := by
  rw [roots,roots,roots,← List.map_append,List.range'_append_1]

private theorem roots_rank {P : Pat} (baseP : base<+:P) {α : Ordinal.{0}}
    (rank : HasRankRaw P α) (start n : ℕ) :
    HasRankRaw (P++roots start n) (α+(n : Ordinal)) := by
  induction n with
  | zero => simpa [roots] using rank
  | succ n ih =>
    rw [roots_append,← List.append_assoc,(show (↑(n+1):Ordinal.{0})=(n:Ordinal)+1 from Nat.cast_add_one n),← add_assoc]
    apply HasRankRaw.succ
    · obtain ⟨B,rfl⟩ := baseP
      simpa only [← List.append_assoc,roots,List.range'_succ,List.range'_zero,List.map_cons,
        List.map_nil,root,nodeRow,if_true] using case_node (B++roots start n) 0 (start+n)
    · simpa [roots] using ih

private theorem root_copies (k : ℕ) : RawTransientClosure.copies 11 [root 11,root 12] k = roots 11 (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,ih,Nat.mul_succ,roots_append]
    have e1 : 11+(2*k)=11+([root 11,root 12] : Pat).length*k := by rfl
    have e2 : 12+(2*k)=11+2*k+1 := by omega
    have e3 : 13+(2*k)=11+2*k+1+1 := by omega
    simp [root,mapRow,sh,roots,List.range'_succ,Nat.add_assoc,e2,e3]

private theorem beforeLast_E (m : ℕ) :
    E longChild.dropLast (m+1)=some ((prefixTape++[root 10])++roots 11 (2*2^(m+1))) := by
  let Y := prefixTape ++ [root 10,root 11,root 12]
  have same : Y++[nodeRow 11 (Y.length+1)] = longChild.dropLast := by decide
  have v : Valid (Y++[nodeRow 11 (Y.length+1)]) := same.symm ▸ longChild_valid.dropLast (by decide)
  have go := node_step v (by decide : 3≤11) (by decide : 11≤Y.length) m
  have lim : case longChild.dropLast = .limit := by decide
  have low : Y.take (11-1)=prefixTape++[root 10] := by decide
  have clip : Y.drop (11-1)=[root 11,root 12] := by decide
  rw [same,rawStep,lim,low,clip,root_copies] at go
  exact go

private theorem dyadic_sup (α : Ordinal.{0}) :
    (⨆ m : ℕ, (α+1)+((2*2^(m+1):ℕ) : Ordinal)) = α+ω := by
  have cofinal : (⨆ m : ℕ, ((2*2^(m+1):ℕ) : Ordinal)) = ω := by
    apply le_antisymm (Ordinal.iSup_le (fun _ => (natCast_lt_omega0 _).le))
    apply omega0_le.mpr
    intro n
    have pow : n≤(2:ℕ)^n := (Nat.lt_two_pow_self (n := n)).le
    have high : n≤2*2^(n+1) := by rw [pow_succ]; omega
    exact (show (n:Ordinal)≤((2*2^(n+1):ℕ):Ordinal) from by exact_mod_cast high).trans
      (Ordinal.le_iSup (fun m : ℕ => ((2*2^(m+1):ℕ):Ordinal)) n)
  rw [← Ordinal.add_iSup,cofinal,add_assoc]
  simpa only [Nat.cast_one] using congrArg (fun z => α+z) (natCast_add_omega0 1)

/-- Exact distortion of the first witness: completing in advance
loses a whole ω block, not just a transient address or a zero-cost
move. The arbitrary initial ordinal is the rank of the shared prefix. -/
theorem exact_fall :
    ∃ γ : Ordinal.{0}, HasRankRaw prefixTape γ ∧
      HasRankRaw normalized (γ+2) ∧ HasRankRaw uncompleted ((γ+ω)+1) := by
  have longRank := ranked_of_terminalTriples longChild_valid long_clean long_terminal
  have dv := longChild_valid.dropLast (by decide)
  have pref : longChild.dropLast.take prefixTape.length=prefixTape := by decide
  have rs := complete_prefix_reached dv stableBeforeLast
    (ranked_on_call (p := longChild) (q := longChild.dropLast)
      ⟨0,by simp [rawStep,longChild_succ]⟩ longRank)
    (k := prefixTape.length) (by decide) (by decide)
  rw [pref] at rs
  obtain ⟨γ,hγ⟩ := rs.ranked (ranked_on_call (p := longChild) (q := longChild.dropLast)
      ⟨0,by simp [rawStep,longChild_succ]⟩ longRank)
  have st : HasRankRaw shortChild (γ+2) :=
    roots_rank (P := prefixTape) ⟨_,rfl⟩ hγ 10 2
  have nr : HasRankRaw normalized (γ+2) := .del normalized_delete.1
    (normalized_delete.2 ▸ (.trans onlyEven_M.1 onlyEven_M.2 st))
  have start : HasRankRaw (prefixTape++[root 10]) (γ+1) := .succ (by decide) hγ
  have cap : HasRankRaw longChild.dropLast (γ+ω) := by
    rw [← dyadic_sup γ]
    exact .lim (fun m => (γ+1)+((2*2^(m+1):ℕ):Ordinal))
      (fun m => (prefixTape++[root 10])++roots 11 (2*2^(m+1)))
      (by decide) beforeLast_E
      (fun m => roots_rank ⟨[root 3,root 4,root 5,root 6,leaf 5 7,root 8,leaf 6 9,root 10],rfl⟩ start 11 _)
  exact ⟨γ,hγ,nr,.trans uncompleted_M.1 uncompleted_M.2 (.succ longChild_succ cap)⟩

/-- This seed's actual M does complete two high suitable rows.
The advance-completion examples above do not by themselves imply
this: their last row is removed by Copy before the completion fold. -/
def doubleSeed : Pat := uncompleted ++ [([10,11,12],1)]
def doubleChild : Pat := normalized ++
  [([3,4,6,9,12,13],3),([3,4,6,9,12,13,14],3)]
def doubleEven : Pat := normalized ++ [([3,4,6,9,12,13],3)]
def doubleExit : Pat := normalized ++ [root 12,root 13]

theorem double_completion_checked :
    Valid doubleSeed ∧ case doubleSeed = .M ∧ M doubleSeed=some doubleChild ∧
    (copied doubleSeed).map List.length = some 11 ∧ doubleChild.length=13 := by
  exact ⟨valid_iff_syntax.mpr (by decide),by decide,by decide,by decide,by decide⟩

theorem double_seed_ranked :
    ∃ γ, HasRankRaw prefixTape γ ∧ HasRankRaw doubleSeed (((γ+2)+1)+1) := by
  obtain ⟨γ,baseRank,normRank,_⟩ := exact_fall
  have s1 : HasRankRaw (normalized++[root 12]) ((γ+2)+1) := .succ (by decide) normRank
  have s2 : HasRankRaw doubleExit (((γ+2)+1)+1) := .succ (by decide) s1
  have ev : HasRankRaw doubleEven (((γ+2)+1)+1) := .trans (by decide) (by decide) s2
  have done : HasRankRaw doubleChild (((γ+2)+1)+1) := .del (by decide) ev
  exact ⟨γ,baseRank,.trans (by decide) (by decide) done⟩

end LogicUnity.CrossRepo.RawCompletionRankShift

#print axioms LogicUnity.CrossRepo.RawCompletionRankShift.rank_shift
#print axioms LogicUnity.CrossRepo.RawCompletionRankShift.no_literal_simulation

#print axioms LogicUnity.CrossRepo.RawCompletionRankShift.normalized_complete
#print axioms LogicUnity.CrossRepo.RawCompletionRankShift.rank_rise

#print axioms LogicUnity.CrossRepo.RawCompletionRankShift.exact_fall

#print axioms LogicUnity.CrossRepo.RawCompletionRankShift.double_seed_ranked

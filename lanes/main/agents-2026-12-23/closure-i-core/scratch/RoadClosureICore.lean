import LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut
import LogicUnity.CrossRepo.DotIClosureRelativeReachForest

/-!
# A failure of `S = K` with a last cut and `S` a positive core: one gained row

This does not decide `S = K`. Assume that S is a positive core and that a finite set F has no signed
copy below S fixing its points below S. Then one row over F, false, becomes true under positive
S-copies of F that put the points of F from S on arbitrarily late below S (`gained_row`). Its head is
S or later, or a positive core below `stageJump`, or no positive core; in the last case only the last
point of the row is S or later, S is reached from the head in two positive stages, and a request
escapes there. `last_cut_row` puts this together with the first failing step above a last cut;
`last_cut_row_of_stageJump_eq` is the case where S is reached by no positive stage from below, and there
the third kind of head does not occur.

Used: `stageJump`, `closedHead_of_noncore_posNext_two_lt` (Gemini), `terminal_above_core`,
`proper_core_forces_head_core`, `bound_strictly_before_core` (Dot).
-/

namespace LogicUnity.CrossRepo.RoadClosureICore

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open GeminiClosureIPosCoreLastCut DotIClosureRelativeReach
open Filter

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-- Where the head p of a gained row can lie, if it lies below S. -/
def HeadBelow (xs : List Ω) (l : ℕ) (p : Ω) : Prop :=
  (PosCoreI p ∧ p < stageJump reg) ∨
  (¬PosCoreI p ∧ (∀ x ∈ xs.dropLast, x < S) ∧ Recurs S xs.dropLast l ∧ EscapeAt S p ∧
    posNext (posNext p) = S)

/-- One false row over F that late positive S-copies of F make true. -/
structure GainedRow (F : Finset Ω) (xs : List Ω) (l : ℕ) : Prop where
  mem : ∀ x ∈ xs, x ∈ F
  strict : xs.Pairwise (· < ·)
  len : l + 2 ≤ xs.length
  fails : ¬Fact xs l
  high : ∃ x ∈ xs, S ≤ x
  gained : ∀ t < S, ∃ f, PosCopy S F f ∧ (∀ x ∈ F, f x < S) ∧ (∀ x ∈ F, S ≤ x → t < f x) ∧
    Fact (xs.map f) l
  head : ∀ p, xs.head? = some p → p < S → HeadBelow reg xs l p

theorem gained_row (c : PosCoreI S) {F : Finset Ω}
    (no : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x) : ∃ xs l, GainedRow reg F xs l := by
  classical
  obtain ⟨U,h⟩ := coherent_iff.mp c
  -- one extra row, the same for almost all copies
  obtain ⟨xs,l,mem,fails,lim⟩ : ∃ xs l, (∀ x ∈ xs, x ∈ F) ∧ ¬Fact xs l ∧ LimitFact U xs l := by
    by_contra! e
    obtain ⟨f,⟨k,low⟩,r⟩ := ((h F).and (h.realize F)).exists
    obtain ⟨x,i,j⟩ := no f ⟨k.1,k.2.1,fun xs l s => ⟨k.2.2 xs l s,fun a =>
      of_not_not fun n => e xs l s n ((r xs l s).mp a)⟩⟩
    exact (low x i).not_ge j
  have sh := h.shape lim
  have len : l + 2 ≤ xs.length := by
    by_contra! s
    exact fails ((fact_iff_shape_of_len_lt s).mpr sh)
  have high : ∃ x ∈ xs, S ≤ x := by
    by_contra! low
    exact fails ((h.fixed low).mp lim)
  have gained (t) (ht : t < S) : ∃ f, PosCopy S F f ∧ (∀ x ∈ F, f x < S) ∧
      (∀ x ∈ F, S ≤ x → t < f x) ∧ Fact (xs.map f) l := by
    have w : ∀ᶠ f in U.toFilter, ∀ x ∈ F, S ≤ x → t < f x :=
      (eventually_all_finset F).mpr fun x _ => by
        by_cases j : S ≤ x
        · exact (h.above ht j).mono fun _ k _ => k.1
        · exact Eventually.of_forall fun _ k => (j k).elim
    obtain ⟨f,⟨⟨a,b⟩,d⟩,e⟩ := (((h F).and w).and lim).exists
    exact ⟨f,a,b,d,e⟩
  refine ⟨xs,l,mem,sh.1,len,fails,high,gained,?_⟩
  intro p hd pS
  by_cases pc : PosCoreI p
  · exact .inl ⟨pc,posCoreI_lt_stageJump reg pS pc⟩
  have ne : xs ≠ [] := by rintro rfl; simp at len
  obtain ⟨w,e⟩ := List.head?_eq_some_iff.mp hd
  have pm : p ∈ xs := by rw [e]; exact List.mem_cons_self
  -- only the last point can be S or later
  have low : ∀ x ∈ xs.dropLast, x < S := by
    intro x i
    by_contra! j
    obtain ⟨f,k,_,v,t⟩ := gained _ (bound_strictly_before_core reg pc pS c)
    have fp : f p = p := k.2.1 p (mem p pm) pS
    have hd' : (xs.map f).head? = some p := by rw [List.head?_map,hd]; simp [fp]
    have r := DotIClosureSignedSplice.fact_head_reach t (by simpa using len) hd'
      (z := f x) (by rw [← List.map_dropLast]; exact List.mem_map_of_mem i)
    exact ((global_reach_iff reg pc).mp r).2.not_gt
      (v x (mem x (List.dropLast_subset _ i)) j)
  let ys := xs.dropLast
  let q := xs.getLast ne
  have eq : ys ++ [q] = xs := List.dropLast_append_getLast ne
  have hq : S ≤ q := by
    obtain ⟨x,i,j⟩ := high
    rw [← eq] at i
    rcases List.mem_append.mp i with i | i
    · exact ((low x i).not_ge j).elim
    · rwa [← List.mem_singleton.mp i]
  have yhd : ys.head? = some p := by
    have : ys ≠ [] := by
      intro z
      have := congrArg List.length z
      simp only [ys,List.length_dropLast,List.length_nil] at this
      omega
    rw [← eq,List.head?_append_of_ne_nil _ this] at hd
    exact hd
  have qF : q ∈ F := mem q (List.getLast_mem ne)
  have late : Recurs S ys l := by
    intro G hG
    obtain ⟨t,ht,hGt⟩ : ∃ t < S, ∀ x ∈ G, x ≤ t := by
      by_cases g : G.Nonempty
      · exact ⟨G.max' g,hG _ (G.max'_mem g),fun x i => G.le_max' x i⟩
      · exact ⟨p,pS,fun x i => (g ⟨x,i⟩).elim⟩
    obtain ⟨f,k,b,v,a⟩ := gained t ht
    refine ⟨f q,b q qF,fun x i => (hGt x i).trans_lt (v q qF hq),?_⟩
    have m : ys.map f = ys := (List.map_congr_left (g := id) fun x i =>
      k.2.1 x (mem x (List.dropLast_subset _ i)) (low x i)).trans (List.map_id _)
    rwa [← eq,List.map_append,m,List.map_singleton] at a
  have open' : ¬ClosedHead S p := fun cl => fails (eq ▸
    (terminal_above_core pc pS c yhd low hq).mpr (cl ys l yhd late))
  have cp : (Set.Iio p).Countable :=
    ((next_spec reg (Iio_botI_countable reg)).2.2.1).mono fun _ i => lt_trans i pS
  have le1 : posNext p ≤ S := (posNext_spec reg cp).2.2.1 S (posCovers_mono_left pS.le c)
  have le2 : posNext (posNext p) ≤ S :=
    (posNext_spec reg (posNext_spec reg cp).2.2.2).2.2.1 S (posCovers_mono_left le1 c)
  exact .inr ⟨pc,low,late,(escape_iff c pS).mpr open',le2.antisymm
    (le_of_not_gt fun s => open' (closedHead_of_noncore_posNext_two_lt reg cp pc s))⟩

/-- **A last cut a, S a positive core, S < K.** At the first failing step b there is a finite F from a on,
with b in F, that has no signed copy below S fixing its points up to b, and over F a gained row. -/
theorem last_cut_row {a : Ω} (s : LastCut a S) (c : PosCoreI S) (n : S < K) :
    ∃ b F xs l, a ≤ b ∧ b < S ∧ Covers b S ∧ b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧
      (∀ f, Copy (stepUp reg b) F f → ∃ x ∈ F, S ≤ f x) ∧ GainedRow reg F xs l := by
  obtain ⟨b,i,j,w,h⟩ := s.least_step reg n
  obtain ⟨F,_,_,_,_,m,_⟩ := s.step_arrays reg i j w h
  have up : stepUp reg b ≤ S := le_of_not_gt fun x => (cov_step reg b).2 j x
  have no : ∀ f, Copy (stepUp reg b) F f → ∃ x ∈ F, S ≤ f x := by
    intro f k
    by_contra! low
    exact m.2.2 f k low
  obtain ⟨xs,l,g⟩ := gained_row reg c (F := F) fun f k => no f (copy_param k up)
  exact ⟨b,F,xs,l,i,j,w,m.1,m.2.1,no,g⟩

/-- **Class I** (`stageJump` = S): the head of the gained row is a positive core in [a, S), or S or later. -/
theorem last_cut_row_of_stageJump_eq (j : stageJump reg = S) (n : S < K) :
    ∃ a b F xs l p, LastCut a S ∧ a ≤ b ∧ b < S ∧ Covers b S ∧ b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧
      (∀ f, Copy (stepUp reg b) F f → ∃ x ∈ F, S ≤ f x) ∧ GainedRow reg F xs l ∧
      xs.head? = some p ∧ a ≤ p ∧ (S ≤ p ∨ PosCoreI p) := by
  obtain ⟨c,⟨a,s,_⟩,_⟩ := classI_leastFailParam_purely_negative reg j n
  obtain ⟨b,F,xs,l,i,k,w,m,lo,no,g⟩ := last_cut_row reg s c n
  cases xs with
  | nil => exact absurd g.len (by simp)
  | cons p ys =>
    refine ⟨a,b,F,p :: ys,l,p,s,i,k,w,m,lo,no,g,rfl,lo p (g.mem p List.mem_cons_self),?_⟩
    refine (le_or_gt S p).imp id fun pS => ?_
    rcases g.head p rfl pS with ⟨pc,_⟩ | ⟨_,_,_,_,e⟩
    · exact pc
    · have t := (stageJump_eq_stageOneI_iff reg).mp j
      exact absurd e (t _ (t p pS)).ne

/-- Conversely the clause on F alone gives S < K. The gained row by itself is only necessary. -/
theorem gap_of_no_copy {F : Finset Ω} (no : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x) : S < K := by
  refine (stageOneI_le_leastCoreI reg).lt_of_ne fun e => ?_
  obtain ⟨f,k,low⟩ := (stageOneI_eq_leastCoreI_iff reg).mp e F
  obtain ⟨x,i,j⟩ := no f k
  exact (low x i).not_ge j

end LogicUnity.CrossRepo.RoadClosureICore

#print axioms LogicUnity.CrossRepo.RoadClosureICore.gained_row
#print axioms LogicUnity.CrossRepo.RoadClosureICore.last_cut_row
#print axioms LogicUnity.CrossRepo.RoadClosureICore.last_cut_row_of_stageJump_eq
#print axioms LogicUnity.CrossRepo.RoadClosureICore.gap_of_no_copy

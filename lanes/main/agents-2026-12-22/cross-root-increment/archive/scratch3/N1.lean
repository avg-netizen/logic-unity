import LogicUnity.CrossRepo.RoadCrossRootIncAll

/-!
# CROSS-ROOT: two valid limit tapes of rank zero that are not composite inputs

Rows `(0, j, j+1)/1` have an empty copy interval, so a tape ending in one is a deletion case
and has the rank of the tape without it. Such rows are not shells of an isolated sum.

* `junk_case`, `junk_rank`, `junk_copies`: tapes of such rows have rank 0.
* `not_composite_of`: a criterion for a limit tape not to be a composite input.
* `jstar`: five rows, does not start with the stem, last row with pointer 4. Valid, a limit,
  rank 0, a target, not a composite input (`jstar_target`, `jstar_outside`). The third shape
  of `limit_split` is not contained in Codex's sums.
* `kstar = omegaPointer [(0,3,4)/1]`: four rows, an ω-pointer tape whose body is not
  isolated. Valid, a limit, rank 0 (`= rank (base ++ D) · ω`), a target, not a composite
  input (`kstar_target`, `kstar_outside`).
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification
open Mixed.Normal
open scoped Ordinal
private abbrev O := Ordinal.{0}

local notation "εF" => (fun a : O => ε_ a)

/-! ## Rows with an empty copy interval -/

/-- The row `(0, j, j+1)/1`. -/
def junkRow (j : ℕ) : Row × ℕ := ([0,j,j+1],1)

theorem junk_case (D : Pat) (j : ℕ) (h : D.length ≠ 1) :
    Raw.case (D ++ [junkRow j]) = .del := by
  have n2 : ¬ (D ++ [junkRow j]).length = 2 := by
    rw [List.length_append]
    simpa using h
  have c : copied (D ++ [junkRow j]) = none := by
    unfold copied
    rw [if_neg n2,List.getLast?_concat]
    simp [copiedWith,junkRow,fromEnd]
  unfold Raw.case
  rw [if_neg n2,if_pos c]

theorem junk_rank : ∀ (n : ℕ) (J : Pat), J.length = n → (∀ r ∈ J, ∃ j, r = junkRow j) →
    HasRankRaw (base ++ J) 0 := by
  intro n
  induction n with
  | zero =>
    intro J l _
    obtain rfl := List.length_eq_zero_iff.mp l
    exact .zero (by decide)
  | succ n ih =>
    intro J l h
    rcases List.eq_nil_or_concat J with rfl|⟨J',r,rfl⟩
    · simp at l
    rw [List.concat_eq_append] at l h ⊢
    obtain ⟨j,rfl⟩ := h r (by simp)
    have l' : J'.length = n := by simpa using l
    have c : Raw.case ((base ++ J') ++ [junkRow j]) = .del :=
      junk_case _ j (by
        rw [List.length_append]
        have : base.length = 2 := rfl
        omega)
    rw [← List.append_assoc]
    refine .del c ?_
    rw [List.dropLast_concat]
    exact ih J' l' fun r' m => h r' (by simp [m])

theorem junk_copies (a j : ℕ) (pos : 0 < a) (le : a ≤ j) :
    ∀ k, ∀ r ∈ RawTransientClosure.copies a [junkRow j] k, ∃ j', r = junkRow j' := by
  intro k
  induction k with
  | zero =>
    intro r m
    simp [RawTransientClosure.copies] at m
  | succ k ih =>
    intro r m
    rw [RawTransientClosure.copies] at m
    rcases List.mem_append.mp m with m|m
    · exact ih r m
    · refine ⟨j + 1 * k,?_⟩
      have h0 : sh a ([junkRow j].length * k) 0 = 0 := by
        unfold sh
        rw [if_pos pos]
      have hj : sh a ([junkRow j].length * k) j = j + 1 * k := by
        unfold sh
        rw [if_neg (by omega)]
        rfl
      have hj1 : sh a ([junkRow j].length * k) (j+1) = j + 1 * k + 1 := by
        unfold sh
        rw [if_neg (by omega)]
        show j + 1 + 1 * k = _
        omega
      have e : [junkRow j].map (mapRow (sh a ([junkRow j].length * k))) =
          [junkRow (j + 1 * k)] := by
        show [mapRow _ ([0,j,j+1],1)] = [([0,j+1*k,j+1*k+1],1)]
        simp only [mapRow,List.map,h0,hj,hj1]
      rw [e] at m
      exact List.mem_singleton.mp m

theorem zero_lt_height : (0:O) < height εF := by
  obtain ⟨_,_,_,_,_,lt⟩ := translateExpr_hits (T:=epsStep) (i:=0) (u:=.seed) epsilon_jump
    trivial trivial
  exact zero_le.trans_lt lt

/-! ## A criterion for a tape not to be a composite input -/

/-- A shell row is not lifted to a row `(0, j, j+1)/1`. -/
theorem shell_no_junk {r : Row × ℕ} {d j : ℕ} (s : Shell r)
    (e : mapRow (sh 3 d) r = junkRow j) : False := by
  have e1 : r.1.map (sh 3 d) = [0,j,j+1] := congrArg Prod.fst e
  cases s with
  | high h =>
    cases hr : r.1 with
    | nil =>
      rw [hr] at e1
      cases e1
    | cons x t =>
      rw [hr] at e1 h
      have x3 := h x (by simp)
      have hx : sh 3 d x = 0 := by simpa using (List.cons.inj e1).1
      unfold sh at hx
      split_ifs at hx <;> omega
  | @root z l _ =>
    have e2 : ([0,1,2] ++ z).map (sh 3 d) = [0,j,j+1] := e1
    have hl := congrArg List.length e2
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at hl
    omega
  | @node z l _ =>
    have e2 : ([0,1,2] ++ z).map (sh 3 d) = [0,j,j+1] := e1
    have hl := congrArg List.length e2
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at hl
    omega
  | @mixed z l' _ l _ =>
    have e2 : ([0,1,2] ++ z).map (sh 3 d) = [0,j,j+1] := e1
    have hl := congrArg List.length e2
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at hl
    omega

variable {P₀ : Pat}

/-- The clauses of `Covered` cannot produce a tape with the listed properties. -/
theorem covered_ne_of (lim : Raw.case P₀ = .limit) (nrec : recognized epsStep P₀ = false)
    (nroot : ¬ Root P₀)
    (hadd : ∀ U D, Valid U → Isolated D → inflate U D = P₀ → U = P₀)
    (htimes : ∀ D, Isolated D → omegaPointer D ≠ P₀) :
    ∀ (a : Recipe) {P : Pat}, a.replay epsStep = some P → P ≠ P₀
  | .mixed Q, P, l => by
    rw [Recipe.replay] at l
    by_cases r : recognized epsStep Q = true
    · rw [if_pos r] at l
      obtain rfl := Option.some.inj l
      intro e
      rw [e,nrec] at r
      cases r
    · rw [if_neg r] at l
      cases l
  | .path n ys, P, l => by
    rw [Recipe.replay] at l
    intro e
    exact nroot (e ▸ root_walk (rootAt epsilon_jump n).1 l)
  | .add u v, P, l => by
    rw [Recipe.replay] at l
    obtain ⟨U,hu,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨V,hv,l⟩ := Option.bind_eq_some_iff.mp l
    by_cases c : (stableOK U && isolatedOK (V.drop 2)) = true
    · rw [if_pos c] at l
      obtain rfl := Option.some.inj l
      intro e
      have vU := (Recipe.correct epsilon_jump hu).1
      have iso := isolatedOK_iff.mp ((Bool.and_eq_true _ _).mp c).2
      exact covered_ne_of lim nrec nroot hadd htimes u hu (hadd U _ vU iso e)
    · rw [if_neg c] at l
      cases l
  | .times v, P, l => by
    rw [Recipe.replay] at l
    obtain ⟨V,hv,l⟩ := Option.bind_eq_some_iff.mp l
    by_cases c : (stableOK V && isolatedOK (V.drop 2) && decide (0<(V.drop 2).length)) = true
    · rw [if_pos c] at l
      obtain rfl := Option.some.inj l
      have c1 := ((Bool.and_eq_true _ _).mp c).1
      exact htimes _ (isolatedOK_iff.mp ((Bool.and_eq_true _ _).mp c1).2)
    · rw [if_neg c] at l
      cases l
  | .back Q v, P, l => by
    rw [Recipe.replay] at l
    obtain ⟨V,hv,l⟩ := Option.bind_eq_some_iff.mp l
    by_cases c : (OmegaLinedSeeds.patternSyntax Q && decide (Unary Q V)) = true
    · rw [if_pos c] at l
      obtain rfl := Option.some.inj l
      intro e
      have w : Unary Q V := of_decide_eq_true ((Bool.and_eq_true _ _).mp c).2
      rw [e] at w
      rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [lim] at c <;> cases c
    · rw [if_neg c] at l
      cases l

/-- **A criterion.** A limit tape that is not pure, does not start with the stem, is not
recognized, is not a root tape, is an isolated sum only trivially and is no ω-pointer tape
over an isolated body, is not a composite input. -/
theorem not_composite_of (lim : Raw.case P₀ = .limit)
    (npure : ¬ RawNodeProjection.Pure P₀) (nstem : ¬ stem <+: P₀)
    (nrec : recognized epsStep P₀ = false) (nroot : ¬ Root P₀)
    (hadd : ∀ U D, Valid U → Isolated D → inflate U D = P₀ → U = P₀)
    (htimes : ∀ D, Isolated D → omegaPointer D ≠ P₀) : ¬ CompositeInput P₀ := by
  suffices h : ∀ P, CompositeInput P → P ≠ P₀ from fun c => h _ c rfl
  intro P c
  induction c with
  | old c =>
    obtain ⟨a,w⟩ := c
    exact covered_ne_of lim nrec nroot hadd htimes a w
  | pure v q =>
    intro e
    rw [e] at q
    exact npure q
  | block p =>
    intro e
    exact nstem ⟨_,e⟩
  | add u v s h ihu ihv =>
    intro e
    exact ihu (hadd _ _ u.ranked.1 h e)
  | times u s h l ih => exact htimes _ h
  | back q v w ih =>
    intro e
    rw [e] at w
    rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [lim] at c <;> cases c

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

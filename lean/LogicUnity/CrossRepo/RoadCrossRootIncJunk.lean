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
/-! ## The tape `jstar`: the third shape of `limit_split` is not contained in the sums -/

/-- Five rows; the third row is not the leaf row; the last row has pointer 4. -/
def jstar : Pat := base ++ [junkRow 3,junkRow 4,nodeRow 4 5]

theorem jstar_case : Raw.case jstar = .limit := by decide

theorem jstar_valid : Valid jstar := LogicUnity.CrossRepo.RawBLPWellFormed.valid_iff_syntax.mpr (by decide)

theorem jstar_shape : ¬ stem <+: jstar ∧
    ∃ (D : Pat) (p : ℕ), 4 ≤ p ∧ jstar = D ++ [nodeRow p (D.length+1)] :=
  ⟨by decide,base ++ [junkRow 3,junkRow 4],4,le_rfl,rfl⟩

theorem jstar_rank : HasRankRaw jstar 0 := by
  have e : ∀ m, E jstar (m+1) = some ((base ++ [junkRow 3]) ++
      RawTransientClosure.copies 4 [junkRow 4] (2^(m+1))) := by
    intro m
    have h := E_suffix (U:=base ++ [junkRow 3]) (B:=[junkRow 4]) (h:=4) rfl (by decide)
      (by decide) (by decide) 5 (m+1)
    rw [layout_copies] at h
    exact h
  have r : ∀ m, HasRankRaw ((base ++ [junkRow 3]) ++
      RawTransientClosure.copies 4 [junkRow 4] (2^(m+1))) 0 := by
    intro m
    rw [List.append_assoc]
    refine junk_rank _ _ rfl ?_
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact ⟨3,List.mem_singleton.mp h⟩
    · exact junk_copies 4 4 (by decide) le_rfl _ r h
  have x := HasRankRaw.lim (fun _ => (0:O)) _ jstar_case e r
  simpa using x

/-- A valid limit tape of rank 0 below the height. -/
theorem jstar_target : Target jstar 0 := ⟨jstar_valid,jstar_rank,zero_lt_height⟩

theorem jstar_not_root : ¬ Root jstar := by
  intro h
  have st : rawStep jstar 0 = some (base ++ [junkRow 3,junkRow 4,junkRow 5]) := by decide
  exact h.free (Reaches.call ⟨0,st⟩) (by decide)

theorem jstar_add (U D : Pat) (vU : Valid U) (iso : Isolated D) (h : inflate U D = jstar) :
    U = jstar := by
  unfold inflate at h
  have pre : U <+: jstar := ⟨_,h⟩
  have two : 2 ≤ U.length := vU.starts.length_le
  have five : U.length ≤ 5 := pre.length_le
  have eU := List.prefix_iff_eq_take.mp pre
  have cs : U.length = 2 ∨ U.length = 3 ∨ U.length = 4 ∨ U.length = 5 := by omega
  rcases cs with k|k|k|k
  · exfalso
    rw [k] at eU h
    obtain rfl : U = base := eU
    have hl : Lift 0 D = [junkRow 3,junkRow 4,nodeRow 4 5] := List.append_cancel_left h
    cases D with
    | nil => cases hl
    | cons d0 D' => exact shell_no_junk (iso d0 (by simp)) (List.cons.inj hl).1
  · exfalso
    rw [k] at eU h
    obtain rfl : U = base ++ [junkRow 3] := eU
    have hl : Lift 1 D = [junkRow 4,nodeRow 4 5] :=
      List.append_cancel_left (h.trans (rfl : jstar = (base ++ [junkRow 3]) ++ _))
    cases D with
    | nil => cases hl
    | cons d0 D' => exact shell_no_junk (iso d0 (by simp)) (List.cons.inj hl).1
  · exfalso
    rw [k] at eU h
    obtain rfl : U = base ++ [junkRow 3,junkRow 4] := eU
    have hl : Lift 2 D = [nodeRow 4 5] :=
      List.append_cancel_left (h.trans (rfl : jstar = (base ++ [junkRow 3,junkRow 4]) ++ _))
    cases D with
    | nil => cases hl
    | cons d1 D' =>
      have e : mapRow (sh 3 2) d1 = nodeRow 4 5 := (List.cons.inj hl).1
      have m : 4 ∈ (mapRow (sh 3 2) d1).1 := by
        rw [e]
        decide
      obtain ⟨x,_,hx⟩ := List.mem_map.mp m
      unfold sh at hx
      split_ifs at hx <;> omega
  · rw [k] at eU
    exact eU

theorem jstar_times (D : Pat) (_ : Isolated D) : omegaPointer D ≠ jstar := by
  intro h
  have e := congrArg (fun P : Pat => P.getLast?.map fun r => r.1.getD 3 0) h
  simp only [omegaPointer,List.getLast?_concat,Option.map_some] at e
  have l : (jstar.getLast?.map fun r => r.1.getD 3 0) = some 4 := by decide
  rw [l] at e
  simp [nodeRow] at e

/-- **`jstar` is not a composite input.** A valid limit tape below the height that does not
start with the stem and has pointer 4, and is none of Codex's sums. -/
theorem jstar_outside : ¬ CompositeInput jstar :=
  not_composite_of jstar_case (by unfold RawNodeProjection.Pure; decide) (by decide)
    (by decide) jstar_not_root jstar_add jstar_times

/-! ## The tape `kstar`: an ω-pointer tape whose body is not isolated -/

/-- Four rows: `omegaPointer [(0,3,4)/1]`. -/
def kstar : Pat := omegaPointer [junkRow 3]

theorem kstar_case : Raw.case kstar = .limit := by decide

theorem kstar_valid : Valid kstar := LogicUnity.CrossRepo.RawBLPWellFormed.valid_iff_syntax.mpr (by decide)

theorem kstar_body : ¬ Isolated [junkRow 3] ∧ HasRankRaw (base ++ [junkRow 3]) 0 := by
  refine ⟨fun iso => ?_,junk_rank _ [junkRow 3] rfl fun r m => ⟨3,List.mem_singleton.mp m⟩⟩
  exact shell_no_junk (r:=junkRow 3) (d:=0) (j:=3) (iso (junkRow 3) (by simp)) (by decide)

theorem kstar_rank : HasRankRaw kstar 0 := by
  have e : ∀ m, E kstar (m+1) = some (base ++
      RawTransientClosure.copies 3 [junkRow 3] (2^(m+1))) := by
    intro m
    have h := E_suffix (U:=base) (B:=[junkRow 3]) (h:=3) rfl (by decide)
      (by decide) (by decide) 4 (m+1)
    rw [layout_copies] at h
    exact h
  have r : ∀ m, HasRankRaw (base ++ RawTransientClosure.copies 3 [junkRow 3] (2^(m+1))) 0 :=
    fun m => junk_rank _ _ rfl (junk_copies 3 3 (by decide) le_rfl _)
  have x := HasRankRaw.lim (fun _ => (0:O)) _ kstar_case e r
  simpa using x

/-- A valid limit tape of rank `0 = rank (base ++ D) · ω` below the height. -/
theorem kstar_target : Target kstar 0 := ⟨kstar_valid,kstar_rank,zero_lt_height⟩

theorem kstar_not_root : ¬ Root kstar := by
  intro h
  have st : rawStep kstar 0 = some (base ++ [junkRow 3,junkRow 4]) := by decide
  exact h.free (Reaches.call ⟨0,st⟩) (by decide)

theorem kstar_add (U D : Pat) (vU : Valid U) (iso : Isolated D) (h : inflate U D = kstar) :
    U = kstar := by
  unfold inflate at h
  have pre : U <+: kstar := ⟨_,h⟩
  have two : 2 ≤ U.length := vU.starts.length_le
  have four : U.length ≤ 4 := pre.length_le
  have eU := List.prefix_iff_eq_take.mp pre
  have cs : U.length = 2 ∨ U.length = 3 ∨ U.length = 4 := by omega
  rcases cs with k|k|k
  · exfalso
    rw [k] at eU h
    obtain rfl : U = base := eU
    have hl : Lift 0 D = [junkRow 3,nodeRow 3 4] := List.append_cancel_left h
    cases D with
    | nil => cases hl
    | cons d0 D' => exact shell_no_junk (iso d0 (by simp)) (List.cons.inj hl).1
  · exfalso
    rw [k] at eU h
    obtain rfl : U = base ++ [junkRow 3] := eU
    have hl : Lift 1 D = [nodeRow 3 4] :=
      List.append_cancel_left (h.trans (rfl : kstar = (base ++ [junkRow 3]) ++ _))
    cases D with
    | nil => cases hl
    | cons d1 D' =>
      have e : mapRow (sh 3 1) d1 = nodeRow 3 4 := (List.cons.inj hl).1
      have m : 3 ∈ (mapRow (sh 3 1) d1).1 := by
        rw [e]
        decide
      obtain ⟨x,_,hx⟩ := List.mem_map.mp m
      unfold sh at hx
      split_ifs at hx <;> omega
  · rw [k] at eU
    exact eU

theorem kstar_times (D : Pat) (iso : Isolated D) : omegaPointer D ≠ kstar := by
  intro h
  rw [omegaPointer,List.append_assoc] at h
  have h2 := List.append_cancel_left (h.trans (rfl : kstar = base ++ [junkRow 3,nodeRow 3 4]))
  cases D with
  | nil =>
    have := congrArg List.length h2
    simp at this
  | cons d0 D' =>
    have e0 : d0 = junkRow 3 := (List.cons.inj h2).1
    exact shell_no_junk (d:=0) (j:=3) (iso d0 (by simp)) (by rw [e0]; decide)

/-- **`kstar` is not a composite input.** An ω-pointer tape that fails the side condition
`Isolated` of Codex's `times` and is reached by no other clause. -/
theorem kstar_outside : ¬ CompositeInput kstar :=
  not_composite_of kstar_case (by unfold RawNodeProjection.Pure; decide) (by decide)
    (by decide) kstar_not_root kstar_add kstar_times

/-- The side condition `0 < D.length` of `times` cannot fail on a valid tape. -/
theorem omega_empty : ¬ Valid (omegaPointer []) := by
  intro v
  have x := LogicUnity.CrossRepo.RawBLPWellFormed.valid_iff_syntax.mp v
  revert x
  decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.junk_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.not_composite_of
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jstar_target
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jstar_shape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jstar_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.kstar_body
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.kstar_target
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.kstar_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_empty

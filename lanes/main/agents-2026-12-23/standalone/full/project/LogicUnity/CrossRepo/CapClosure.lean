-- Origin: logic-unity, module LogicUnity.CrossRepo.CapClosure; 154 of 171 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import LogicUnity.CrossRepo.CapCeiling
import Proofs.Dec8.IV6FiniteEpsilonMoves
import Proofs.Dec8.IV6LocalClosureObstruction

/-! # CapClosure

4 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`iv6_all_levels_eq_unbounded`.
-/

namespace LogicUnity.CrossRepo

open Ordinal OriginalProblems.Patterns Proofs.Dec8 Proofs.N61

open scoped Ordinal

theorem finite_epsilon_assignment_of_simultaneous_caps {R : Rows}
    (hR : presents (· ≤ 1) true R) {n : ℕ} {a d : Ord} {F : Finset Ord}
    (hF : ∀ x ∈ F, x < nextEpsLevel hR a n) (da : d < a)
    (de : (ω : Ord)^d = d)
    (old : ∀ i ∈ bandMoveSupport hR a n F, i.val < a → i.val < d) :
    ∃ move, FiniteEpsilonAssignment hR n a d F move := by
  classical
  let E := bandMoveSupport hR a n F
  let I := {i : EpsilonAtom // i ∈ E}
  let f : I → Ord := fun i => i.val.val
  let g : I → Ord := fun i => if f i = a then d else f i
  have fm : StrictMono f := fun _ _ h => h
  have fe (i : I) : (ω : Ord)^f i = f i := i.val.property
  have atAnchor (i : I) (ia : f i = a) : g i = d := if_pos ia
  have offAnchor (i : I) (ia : f i ≠ a) : g i = f i := if_neg ia
  have decreased (i : I) : g i ≤ f i := by
    by_cases ia : f i = a
    · rw [atAnchor i ia, ia]
      exact da.le
    · rw [offAnchor i ia]
  have gm : StrictMono g := by
    intro i j ij
    by_cases ja : f j = a
    · rw [atAnchor j ja]
      exact (decreased i).trans_lt (old i.val i.property ((fm ij).trans_eq ja))
    · rw [offAnchor j ja]
      exact (decreased i).trans_lt (fm ij)
  have ge (i : I) : (ω : Ord)^g i = g i := by
    by_cases ia : f i = a
    · rw [atAnchor i ia]
      exact de
    · rw [offAnchor i ia]
      exact fe i
  have capSupport (x : Ord) (xf : x ∈ F) :
      (EpsTerm.code (insideCap hR a n x)).support ⊆ E :=
    support_le_bandMoveSupport hR (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ xf)))
  let S : Finset I := Finset.univ.filter fun i => f i ∈ F ∧ a < f i
  have inS (i : I) (hi : i ∈ S) : f i ∈ F ∧ a < f i := (Finset.mem_filter.mp hi).2
  let t (i : I) : EpsTerm I :=
    if hf : f i ∈ F then
      (EpsTerm.code (insideCap hR a n (f i))).restrict E (capSupport (f i) hf)
    else .zero
  have tValue (i : I) (hf : f i ∈ F) (h : I → Ord) :
      (t i).val h = moveByEpsilon E h (insideCap hR a n (f i)) := by
    rw [moveByEpsilon_apply (capSupport (f i) hf)]
    exact congrArg (fun s : EpsTerm I => s.val h) (dif_pos hf)
  have tv (i : I) (hi : i ∈ S) : (t i).Valid f := by
    dsimp only [t]
    rw [dif_pos (inS i hi).1]
    exact (EpsTerm.valid_restrict Subtype.val _ E _).mpr (EpsTerm.code_valid _)
  have caps (i : I) (hi : i ∈ S) : RowOneExactCap R (f i) ((t i).val f) := by
    obtain ⟨hf, ha⟩ := inS i hi
    dsimp only [t]
    rw [dif_pos hf, EpsTerm.val_restrict Subtype.val _ E (capSupport (f i) hf),
      EpsTerm.val_code]
    exact (insideCap_spec hR a n ha (hF _ hf)).2
  have positive (i : I) (hi : i ∈ S) : R 1 (g i) ((t i).val g) := by
    have cap := caps i hi
    have valid := tv i hi
    have validMoved := EpsTerm.transfer_valid fm gm fe ge _ valid
    have lower : g i ≤ (t i).val g := le_of_not_gt
      ((EpsTerm.lt_transport fm gm fe ge valid
        (show (EpsTerm.eps i).Valid f from trivial) validMoved
        (show (EpsTerm.eps i).Valid g from trivial)).not.mp cap.1.not_gt)
    apply rowOne_between hR le_rfl lower ((t i).val_mono_atoms decreased)
    rw [offAnchor i (inS i hi).2.ne']
    exact (cap.2 _ cap.1).mpr le_rfl
  have sourceAbove (i : I) (hi : d < g i) : a < f i := by
    rcases lt_trichotomy (f i) a with ia | ia | ia
    · exact (hi.not_ge ((decreased i).trans (old i.val i.property ia).le)).elim
    · rw [atAnchor i ia] at hi
      exact (lt_irrefl d hi).elim
    · exact ia
  have belowSourceCeiling (i : I) : f i < nextEpsLevel hR a n := by
    obtain ⟨x, xG, hx⟩ := Finset.mem_biUnion.mp i.property
    have atom := EpsTerm.atom_le_val _ (EpsTerm.code_valid x) hx
    rw [EpsTerm.val_code] at atom
    apply atom.trans_lt
    rcases Finset.mem_insert.mp xG with xa | rest
    · rw [xa]
      exact (nextEpsLevel_isLeast hR a n).1.2
    rcases Finset.mem_union.mp rest with xf | cap
    · exact hF x xf
    obtain ⟨y, yf, rfl⟩ := Finset.mem_image.mp cap
    by_cases ay : a < y
    · exact (insideCap_spec hR a n ay (hF y yf)).1
    · simpa [insideCap, ay] using hF y yf
  let B := nextEpsLevel hR d n
  have dB : d < B := (nextEpsLevel_isLeast hR d n).1.2
  have levelB : B ∈ level R n := (nextEpsLevel_isLeast hR d n).1.1
  have low (i : I) (hi : d < g i) : f i ∉ level R n :=
    fun hn => (belowSourceCeiling i).not_ge
      ((nextEpsLevel_isLeast hR a n).2 ⟨hn, sourceAbove i hi⟩)
  obtain ⟨h, hm, he, fixed, high, below, exactCaps⟩ :=
    simultaneous_below hR S t fm fe tv caps gm ge positive n dB levelB low
  refine ⟨h, ⟨hm, he, ?_, fun i hi => old i.val i.property hi, ?_,
    fun i _ => below i, ?_⟩⟩
  · intro i ia
    have eq := offAnchor i ia.ne
    exact (fixed i (eq.trans_le (old i.val i.property ia).le)).trans eq
  · intro i ia
    have eq := atAnchor i ia
    exact (fixed i eq.le).trans eq
  · intro x xf ax xe
    let u : EpsilonAtom := ⟨x, xe⟩
    have xG : x ∈ bandMovePoints hR a n F :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ xf)
    have uE : u ∈ E := by
      apply support_le_bandMoveSupport hR xG
      rw [show x = u.val from rfl, EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    let i : I := ⟨u, uE⟩
    have iS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, xf, ax⟩
    have dg : d < g i := (da.trans ax).trans_eq (offAnchor i ax.ne').symm
    have dh : d < h i := high i dg
    have moved : moveByEpsilon E h x = h i := moveByEpsilon_atom i
    rw [moved, ← tValue i xf h]
    exact (exactCaps i iS dh).unique (insideCap_spec hR d n dh (below i)).2

/-- Each positive limit of level-`n+1` points belongs to level `n+1`
provided it belongs to level `n`. -/
theorem level_succ_closed_at_of_simultaneous_caps {R : Rows}
    (hR : presents (· ≤ 1) true R) (n : ℕ) {a : Ord}
    (pa : 0 < a) (ha : a ∈ level R n)
    (cof : ∀ p < a, ∃ d < a, p < d ∧ d ∈ level R (n + 1)) :
    a ∈ level R (n + 1) := by
  classical
  apply level_succ_closed_at_of_epsilon_assignments hR n pa ha cof
  intro F hF p hp
  let old := (bandMoveSupport hR a n F).filter (fun i => i.val < a)
  let z := old.sup Subtype.val
  have za : z < a := (Finset.sup_lt_iff pa).mpr
    (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨d, da, lower, hd⟩ := cof (max p z) (max_lt hp za)
  refine ⟨d, (le_max_left _ _).trans_lt lower, da, hd, ?_⟩
  apply finite_epsilon_assignment_of_simultaneous_caps hR hF da (level_epsilon _ hd)
  intro i hi ia
  exact (Finset.le_sup (f := Subtype.val) (Finset.mem_filter.mpr ⟨hi, ia⟩)).trans_lt
    ((le_max_right _ _).trans_lt lower)

/-- Every finite IV-6 level is closed at positive limits. -/
theorem iv6_level_limit_closed {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) : LimitClosedOrd (level R n) := by
  induction n with
  | zero => exact Proofs.Dec8.level_zero_limit_closed R
  | succ n ih =>
      intro a pa cof
      apply level_succ_closed_at_of_simultaneous_caps hR n pa _ cof
      apply ih a pa
      intro p hp
      obtain ⟨d, da, pd, hd⟩ := cof p hp
      exact ⟨d, da, pd, level_antitone R (Nat.le_succ n) hd⟩

theorem iv6_all_levels_eq_unbounded {R : Rows} (hR : presents (· ≤ 1) true R) :
    allEpsLevels R = unboundedRowOne R :=
  all_levels_eq_unbounded_of_closed hR (iv6_level_limit_closed hR)

end LogicUnity.CrossRepo

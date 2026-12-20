import LogicUnity.CrossRepo.ImageCoreCofinalLiftSignedSupport
import LogicUnity.CrossRepo.ImageCoreCofinalLiftPointerException

/-!
# Refined escape dichotomy, failed-pointer response floor, and triple-crest reach bounds

For the `I` side of Active #2 (`JOINTPINS + stage-1 INVARIANCE`, `S_I = C_I` / `D = C`),
this module refines `ImageCoreCofinalLiftPointerException`, `ImageCoreCofinalLiftSecondLimit`,
and `ImageCoreCofinalLiftSignedSupport`:

1. `SingleEscape.fact_response_floor` generalizes `SingleEscape.response_floor` from valid
   `Reply`s to arbitrary extended facts `Fact (extendPair xs l x y ++ [z]) (l + 1)`, placing
   the stopped predecessor `b` and failed-pointer successor `y` of `FirstEscape.succ` in
   `crest reg v ≤ b < y` (and `y < reachMax reg p` at `d = D`).
2. `FirstHighEscape` (minimizing `x` over `3 ≤ l`) is unconditionally a limit (`¬ a ⋖ x`)
   with full gap `crest reg a ≤ x` for all earlier legal requests `a < x`.
3. `FirstEscape.succ_dichotomy` and `first_escape_refined_cases` split the `l = 2` successor
   exception of `FirstEscape` sharply into:
   - a true roof-`d` stride-3 fact `Fact (extendPair xs 2 x y ++ [d]) 3` whose right-half
     pointer `Fact (xs.drop 2 ++ [y]) 1` fails at `b ⋖ y`, `¬Active b`, `Fact (xs.drop 2 ++ [b]) 1`; or
   - a `RecurringFailure d (extendPair xs 2 x y) 3` forcing a strictly higher limit
     `FirstHighEscape d p ys m w` (`x < w`) and a witness at `x' ≥ crest reg x`.
4. `SingleEscape.triple_crest_le`, `EscapeAt.triple_crest_le`, and `RecurringFailure.triple_crest_le`
   establish `(crest reg)^[3] u ≤ reachMax reg p` for every left-half entry `u` (in particular
   `(crest reg)^[3] p ≤ reachMax reg p`), with the corresponding refinement `Used.dichotomy`
   for `VaryingSupport D F`.
-/
namespace LogicUnity.CrossRepo.ImageCoreEscapeDichotomy

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreReachMaxAndMinimalScreen ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

/-! ## 1. Generalized response floor for extended facts -/

theorem fact_response_floor (s : SingleEscape d a xs l x)
    (reg : Reg Ω) (i : xs[l]? = some b) (h : Fact (extendPair xs l x y ++ [z]) (l + 1)) :
    crest reg b ≤ y := by
  by_contra! low
  obtain ⟨n, j⟩ := before_crest low
  have pos : 0 < l := by have := s.suitable.2; omega
  have len := extendPair_len (a := x) (b := y) s.len
  have lim : ∀ q ∈ extendPair xs l x y, q ≤ run reg b n := by
    have pw := (List.pairwise_append.mp (fact_shape h).1).1
    unfold extendPair expand at pw ⊢
    intro q k
    rcases List.mem_append.mp k with g | g
    · exact ((List.pairwise_append.mp pw).2.2 _ g y (by simp)).le.trans j
    exact (List.mem_singleton.mp g).le.trans j
  have hd : (extendPair xs l x y).head? = some a := expand_head pos s.head
  obtain ⟨i', t⟩ := List.getElem?_eq_some_iff.mp i
  have hv : (extendPair xs l x y)[l + 1]? = some b := (expand_first i').trans (congrArg some t)
  obtain ⟨k, q⟩ := List.getElem?_eq_some_iff.mp hv
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hd
  have bw := bounded_aligned (reg := reg) (n := n) h (c := z) List.getLast?_concat (by simp; omega)
  rw [List.getElem_append_left k, List.getElem_append_left (by omega), hd, q,
    List.dropLast_concat] at bw
  have al := bw lim
  unfold Aligned at al
  rw [List.dropLast_concat] at al
  have end_index := extendPair_last (a := x) (b := y) s.len
  rw [show l + 1 + l = l + (l + 1) by omega] at end_index
  obtain ⟨m, _, rfl, _⟩ := al l x y (extendPair_index s.len pos) end_index
  exact (run_lt_crest reg a m).not_ge
    (s.far reg pos (by rw [← List.head?_eq_getElem?]; exact s.head))

theorem crest_le_of_covBy_le (reg : Reg Ω) (g : b ⋖ y) (h : crest reg v ≤ y) :
    crest reg v ≤ b ∧ crest reg v < y := by
  have ne : crest reg v ≠ y := fun eq => crest_limit reg v b (eq ▸ g)
  have lt : crest reg v < y := lt_of_le_of_ne h ne
  exact ⟨le_of_not_gt fun hb => g.2 hb lt, lt⟩

theorem firstEscape_succ_floor (s : FirstEscape d p xs l x) (reg : Reg Ω)
    (e : a ⋖ x) (hv : xs[l]? = some v) (u : StableOne d xs l a b) :
    ∃ y, b ⋖ y ∧ ¬Active b ∧
      Fact (xs.drop l ++ [b]) 1 ∧ ¬Fact (xs.drop l ++ [y]) 1 ∧
      Recurs d (extendPair xs l x y) (l + 1) ∧
      crest reg v ≤ b ∧ crest reg v < y := by
  have hl := s.stride_two reg e
  obtain ⟨ptr, inact, y, gy, recy, nptr⟩ := s.failed_pointer reg e u
  obtain ⟨z, _, hz⟩ := recy.first
  have hy : crest reg v ≤ y := fact_response_floor s.toSingleEscape reg hv hz
  obtain ⟨hvb, hvy⟩ := crest_le_of_covBy_le reg gy hy
  exact ⟨y, gy, inact, ptr hl, fun h => nptr (fun _ => h), recy, hvb, hvy⟩

/-! ## 2. Unconditional limit property for high-stride escapes (`3 ≤ l`) -/

def HighStrideEscape (d p : Ω) : Prop :=
  ∃ xs l x, 3 ≤ l ∧ SingleEscape d p xs l x

structure FirstHighEscape (d p : Ω) (xs : List Ω) (l : ℕ) (x : Ω) : Prop extends
    SingleEscape d p xs l x where
  stride : 3 ≤ l
  prior : ∀ a, a < x → ∀ ys m, 3 ≤ m → ¬SingleEscape d p ys m a

theorem first_high_escape (h : HighStrideEscape d p) :
    ∃ xs l x, FirstHighEscape d p xs l x := by
  let T := {x | ∃ xs l, 3 ≤ l ∧ SingleEscape d p xs l x}
  obtain ⟨xs, l, x, hl, k⟩ := h
  have ne : T.Nonempty := ⟨x, xs, l, hl, k⟩
  obtain ⟨ys, n, hn, t⟩ :=
    (show ∃ ys n, 3 ≤ n ∧ SingleEscape d p ys n (wellFounded_lt.min T ne)
      from wellFounded_lt.min_mem T ne)
  exact ⟨ys, n, _, t, hn, fun y e _ _ hm v =>
    wellFounded_lt.not_lt_min T (show y ∈ T from ⟨_, _, hm, v⟩) e⟩

theorem FirstHighEscape.stable (s : FirstHighEscape d p xs l x)
    (k : ReqAt (xs ++ [d]) l [a]) (e : a < x) :
    ∃ b, StableOne d xs l a b := by
  by_contra! t
  exact s.prior _ e _ _ s.stride ⟨s.head, s.often, s.suitable, k, t⟩

theorem FirstHighEscape.advance (s : FirstHighEscape d p xs l x)
    (k : ReqAt (xs ++ [d]) l [a]) (e : a < x) (v : StableOne d xs l a b) :
    FirstHighEscape d p (extendPair xs l a b) (l + 1) x :=
  ⟨s.toSingleEscape.advance s.stride k e v, by have := s.stride; omega, s.prior⟩

theorem FirstHighEscape.full_gap (s : FirstHighEscape d p xs l x) (reg : Reg Ω)
    (k : ReqAt (xs ++ [d]) l [a]) (e : a < x) : crest reg a ≤ x := by
  obtain ⟨b, t⟩ := s.stable k e
  exact (s.advance k e t).toSingleEscape.far reg (Nat.lt_succ_self _)
    (extendPair_index s.toSingleEscape.len (by have := s.stride; omega))

theorem FirstHighEscape.limit (s : FirstHighEscape d p xs l x) (reg : Reg Ω)
    (a : Ω) : ¬ a ⋖ x := by
  intro e
  have v := s.full_gap reg (s.toSingleEscape.at_prev reg e) e.1
  exact e.2 (run_cov reg a 0).1 ((run_lt_crest reg a 1).trans_le v)

/-! ## 3. Exact dichotomy in the stride-2 successor exception -/

omit [WellFoundedLT Ω] in
private theorem stride_le_of_extendsPairs
    (ext : ExtendsPairs xs l ys m) (pw : xs.Pairwise (· < ·)) (len : l ≤ xs.length) :
    l ≤ m := by
  have nd : (xs.take l).Nodup := (pw.sublist (List.take_sublist l xs)).imp ne_of_lt
  have sub : ∀ z ∈ xs.take l, z ∈ ys.take m := ext.left
  have hcard : (xs.take l).length ≤ (ys.take m).length := by
    classical
    have hsub : (xs.take l).toFinset ⊆ (ys.take m).toFinset := by
      intro z hz
      exact List.mem_toFinset.mpr (sub z (List.mem_toFinset.mp hz))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup nd] at hc
    exact hc.trans (List.toFinset_card_le _)
  have h1 : (xs.take l).length = l := by simp [len]
  have h2 : (ys.take m).length ≤ m := List.length_take_le m ys
  omega

theorem FirstEscape.succ_dichotomy (s : FirstEscape d p xs l x) (reg : Reg Ω)
    (e : a ⋖ x) :
    l = 2 ∧ ∃ b y, b ⋖ y ∧ ¬Active b ∧ StableOne d xs l a b ∧
      Fact (xs.drop l ++ [b]) 1 ∧ ¬Fact (xs.drop l ++ [y]) 1 ∧
      Recurs d (extendPair xs l x y) (l + 1) ∧
      (∀ v, xs[l]? = some v → crest reg v ≤ b ∧ crest reg v < y) ∧
      (Fact (extendPair xs l x y ++ [d]) (l + 1) ∨
        (RecurringFailure d (extendPair xs l x y) (l + 1) ∧
          (∃ ys m x', 3 ≤ m ∧ ExtendsPairs (extendPair xs l x y) (l + 1) ys m ∧
            SingleEscape d p ys m x' ∧ crest reg x ≤ x') ∧
          ∃ zs k w, FirstHighEscape d p zs k w ∧ (∀ u, ¬u ⋖ w) ∧ x < w)) := by
  have hl := s.stride_two reg e
  obtain ⟨b, hb⟩ := s.stable (s.toSingleEscape.at_prev reg e) e.1
  obtain ⟨ptr, inact, y, gy, recy, nptr⟩ := s.failed_pointer reg e hb
  refine ⟨hl, b, y, gy, inact, hb, ptr hl, fun h => nptr (fun _ => h), recy, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, _, hz⟩ := recy.first
    exact crest_le_of_covBy_le reg gy (fact_response_floor s.toSingleEscape reg hv hz)
  · by_cases htop : Fact (extendPair xs l x y ++ [d]) (l + 1)
    · exact .inl htop
    · right
      have rf : RecurringFailure d (extendPair xs l x y) (l + 1) := ⟨recy, htop⟩
      have hd_ext : (extendPair xs l x y).head? = some p := expand_head (by omega) s.head
      obtain ⟨ys, m, x', ext, se⟩ := rf.extends hd_ext
      obtain ⟨z0, _, hz0⟩ := recy.first
      have pw_ext : (extendPair xs l x y).Pairwise (· < ·) :=
        (List.pairwise_append.mp (fact_shape hz0).1).1
      have len_ext : (extendPair xs l x y).length = 2 * (l + 1) := extendPair_len s.toSingleEscape.len
      have hm : 3 ≤ m := by
        have hle := stride_le_of_extendsPairs ext pw_ext (by omega)
        omega
      have hx_mem : x ∈ (extendPair xs l x y).take (l + 1) := by
        rw [(extendPair_split s.toSingleEscape.len).1]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hx_ys : x ∈ (ys ++ [d]).take m := by
        rw [List.take_append_of_le_length (by have := se.len; omega)]
        exact ext.left _ hx_mem
      have hcx : crest reg x ≤ x' := se.after_left reg _ hx_ys
      obtain ⟨zs, k, w, fh⟩ := first_high_escape ⟨ys, m, x', hm, se⟩
      have hw_lim : ∀ u, ¬u ⋖ w := fh.limit reg
      have hxw : x < w := by
        have hle : x ≤ w := le_of_not_gt fun hlt => s.prior w hlt zs k fh.toSingleEscape
        refine lt_of_le_of_ne hle ?_
        rintro rfl
        exact hw_lim a e
      exact ⟨rf, ⟨ys, m, x', hm, ext, se, hcx⟩, zs, k, w, fh, hw_lim, hxw⟩

theorem first_escape_refined_cases (v : EscapeAt d p) (reg : Reg Ω) :
    ∃ xs l x, FirstEscape d p xs l x ∧
      ((∀ a, ¬a ⋖ x) ∨
        (l = 2 ∧ ∃ a b y, a ⋖ x ∧ b ⋖ y ∧ ¬Active b ∧
          StableOne d xs l a b ∧ Fact (xs.drop l ++ [b]) 1 ∧ ¬Fact (xs.drop l ++ [y]) 1 ∧
          Recurs d (extendPair xs l x y) (l + 1) ∧
          (∀ q, xs[l]? = some q → crest reg q ≤ b ∧ crest reg q < y) ∧
          (Fact (extendPair xs l x y ++ [d]) (l + 1) ∨
            (RecurringFailure d (extendPair xs l x y) (l + 1) ∧
              ∃ zs k w, FirstHighEscape d p zs k w ∧ (∀ u, ¬u ⋖ w) ∧ x < w)))) := by
  obtain ⟨xs, l, x, s⟩ := first_escape v
  refine ⟨xs, l, x, s, ?_⟩
  by_cases h : ∃ a, a ⋖ x
  · obtain ⟨a, ea⟩ := h
    obtain ⟨hl, b, y, gy, inact, hb, hpb, hpy, recy, hfl, hdich⟩ :=
      FirstEscape.succ_dichotomy s reg ea
    refine .inr ⟨hl, a, b, y, ea, gy, inact, hb, hpb, hpy, recy, hfl, ?_⟩
    rcases hdich with htop | ⟨rf, _, zs, k, w, fh, hwlim, hxw⟩
    · exact .inl htop
    · exact .inr ⟨rf, zs, k, w, fh, hwlim, hxw⟩
  · exact .inl fun a ea => h ⟨a, ea⟩

/-! ## 4. Triple-crest reach lower bounds and `VaryingSupport` dichotomy at `D` -/

section AtCore
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

theorem firstEscape_succ_below_reachMax (s : FirstEscape D p xs l x)
    (e : a ⋖ x) (hv : xs[l]? = some v) (u : StableOne D xs l a b) :
    ∃ y, b ⋖ y ∧ ¬Active b ∧
      Fact (xs.drop l ++ [b]) 1 ∧ ¬Fact (xs.drop l ++ [y]) 1 ∧
      Recurs D (extendPair xs l x y) (l + 1) ∧
      Fact [p, v, D] 1 ∧
      crest reg v ≤ b ∧ b < y ∧ y < E p := by
  obtain ⟨y, gy, inact, hpb, hpy, recy, hvb, _⟩ := firstEscape_succ_floor s reg e hv u
  obtain ⟨z, _, hz⟩ := recy.first
  have pos : 0 < l := by have := s.suitable.2; omega
  have pd : p < D := s.often.below _ (List.mem_of_head? s.head)
  have hd_ext : (extendPair xs l x y).head? = some p := expand_head pos s.head
  have len_ext := extendPair_len (a := x) (b := y) s.toSingleEscape.len
  have hy_E : y < E p :=
    proper_strict hz (by omega) hd_ext pd y (List.mem_append_right _ (List.mem_singleton_self _))
  exact ⟨y, gy, inact, hpb, hpy, recy, recurring_pivot s.often s.head hv, hvb, gy.1, hy_E⟩

theorem singleEscape_left_triple_crest (s : SingleEscape D p xs l x)
    (hu : u ∈ xs.take l) :
    (crest reg)^[3] u ≤ E p := by
  have hl : l < xs.length := by have := s.len; have := s.suitable.2; omega
  set v := xs[l]'hl
  have hv : xs[l]? = some v := List.getElem?_eq_getElem hl
  have hu' : u ∈ (xs ++ [D]).take l := by
    rw [List.take_append_of_le_length (by omega)]
    exact hu
  have hcu : crest reg u < v := (s.after_left reg _ hu').trans_lt (s.before_pivot hv)
  have h2 : crest reg (crest reg v) ≤ E p := s.second_limit reg hv
  have h1 : crest reg (crest reg u) ≤ crest reg v := crest_mono reg hcu.le
  have h3 : crest reg (crest reg (crest reg u)) ≤ crest reg (crest reg v) := crest_mono reg h1
  simpa [Function.iterate_succ_apply'] using h3.trans h2

theorem singleEscape_triple_crest (s : SingleEscape D p xs l x) :
    (crest reg)^[3] p ≤ E p := by
  have pos : 0 < l := by have := s.suitable.2; omega
  have hlen : 0 < xs.length := by have := s.len; omega
  have hp : p ∈ xs.take l := by
    have hhd := s.head
    cases xs with
    | nil => simp at hhd
    | cons q qs =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst q
      cases l with
      | zero => omega
      | succ l' => simp
  exact singleEscape_left_triple_crest reg s hp

theorem escapeAt_triple_crest (v : EscapeAt D p) :
    (crest reg)^[3] p ≤ E p := by
  obtain ⟨_, _, _, s⟩ := escape_iff_single.mp v
  exact singleEscape_triple_crest reg s

theorem recurringFailure_left_triple_crest (s : RecurringFailure D xs l)
    (hd : xs.head? = some p) (hu : u ∈ xs.take l) :
    (crest reg)^[3] u ≤ E p := by
  obtain ⟨ys, m, x, ext, se⟩ := s.extends hd
  exact singleEscape_left_triple_crest reg se (ext.left _ hu)

theorem recurringFailure_triple_crest (s : RecurringFailure D xs l)
    (hd : xs.head? = some p) :
    (crest reg)^[3] p ≤ E p :=
  escapeAt_triple_crest reg (s.escapes reg hd)

theorem used_dichotomy (v : Used D F x) :
    ∃ a ∈ F, ∃ b ∈ F, Fact [a, b, D] 1 ∧ a ≤ x ∧ x < E a ∧
      (crest reg J < E a ∨
        (J ≤ E a ∧ crest reg a < b ∧ crest reg (crest reg b) ≤ E a ∧
          (crest reg)^[3] a ≤ E a)) := by
  obtain ⟨xs, l, all, h, ix⟩ := v
  have ne := List.ne_nil_of_mem ix
  have hd := List.head?_eq_some_head ne
  have hl := h.long reg
  have hb : xs[l]? = some (xs[l]'hl) := List.getElem?_eq_getElem hl
  obtain ⟨hax, hxE⟩ := h.interval reg hd ix
  refine ⟨_, all _ (List.head_mem ne), _, all _ (List.getElem_mem hl), ?_, hax, hxE, ?_⟩
  · rcases h with hh | rf
    · exact (hh.beyond reg hd).2.1
    · exact recurring_pivot rf.1 hd hb
  · rcases h with hh | rf
    · exact .inl (hh.strict reg hd)
    · right
      have ha_mem : xs.head ne ∈ xs.take l := by
        cases xs with
        | nil => exact (ne rfl).elim
        | cons q qs =>
          cases l with
          | zero => have := rf.suitable.2; omega
          | succ l' => simp
      exact ⟨(Varies.terminal reg (.inr rf) hd).1,
        rf.left_gap reg hb ha_mem,
        rf.second_limit reg hd hb,
        recurringFailure_triple_crest reg rf hd⟩

end AtCore

end LogicUnity.CrossRepo.ImageCoreEscapeDichotomy

#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.fact_response_floor
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.firstEscape_succ_floor
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.first_high_escape
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.FirstHighEscape.full_gap
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.FirstHighEscape.limit
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.FirstEscape.succ_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.first_escape_refined_cases
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.firstEscape_succ_below_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.singleEscape_left_triple_crest
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.escapeAt_triple_crest
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.recurringFailure_left_triple_crest
#print axioms LogicUnity.CrossRepo.ImageCoreEscapeDichotomy.used_dichotomy

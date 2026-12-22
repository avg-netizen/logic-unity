import LogicUnity.CrossRepo.RoadCrossRootIncStem
import LogicUnity.CrossRepo.RoadCrossRootIncJunk

/-!
# CROSS-ROOT: ω-pointer tapes, with and without deletions

* `omega_children`, `omega_sup`: the children of every valid ω-pointer tape are
  `base ++ copies 3 D (2^(m+1))`; its rank is the supremum of their ranks. No hypothesis on
  the body beyond validity.
* `omega_body`, `omega_junk`: the body of a valid ω-pointer tape is a valid nonempty tape;
  when it does not start with the leaf row, the ω-pointer tape reaches a deletion.
* `unaryRank`, `unary_sound`: a kernel evaluator for tapes whose cone is one chain of
  successor and transient calls; it returns the rank and certifies that the cone has no
  deletion.
* `mbody`, `mstar`: a root tape of rank `3` with a row outside `Shell`; the ω-pointer tape
  over it is valid, misses Codex's `times`, and its first child has rank `9`, not `3 · 2`.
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
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- **The children of an ω-pointer tape**, for every valid body. -/
theorem omega_children {D : Pat} (pos : 0 < D.length) (v : Valid (base ++ D)) (m : ℕ) :
    E (omegaPointer D) (m+1) = some (base ++ RawTransientClosure.copies 3 D (2^(m+1))) := by
  have bd : ∀ r ∈ D, ∀ x ∈ r.1, x ≤ 3 + D.length :=
    valid_suffix_bounds v rfl (show base.length+1 = 3 by decide)
  simpa only [omegaPointer,RawTransientClosure.layout_copies 3 D pos bd] using
    (E_suffix (U:=base) (B:=D) (h:=3) rfl le_rfl pos bd _ (m+1))

/-- **The rank of an ω-pointer tape is the supremum of the ranks of the doubled bodies.** -/
theorem omega_sup {D : Pat} (pos : 0 < D.length) (v : Valid (base ++ D)) (f : ℕ → O)
    (r : ∀ m, HasRankRaw (base ++ RawTransientClosure.copies 3 D (2^(m+1))) (f m)) :
    HasRankRaw (omegaPointer D) (⨆ m, f m) :=
  .lim f _ (case_node D 3 _) (omega_children pos v) r

/-- The body of a valid ω-pointer tape. -/
theorem omega_body {D : Pat} (v : Valid (omegaPointer D)) : Valid (base ++ D) ∧ 0 < D.length := by
  refine ⟨v.prefix (List.prefix_append _ _) (List.prefix_append _ _),?_⟩
  rcases D with _|⟨d,D⟩
  · exact absurd v omega_empty
  · simp

/-- **An ω-pointer tape whose body does not start with the leaf row reaches a deletion.** -/
theorem omega_junk {D : Pat} {x : O} (v : Valid (omegaPointer D))
    (r : HasRankRaw (omegaPointer D) x) (ns : ¬ stem <+: base ++ D) :
    ∃ Q, Reaches (omegaPointer D) Q ∧ Raw.case Q = .del := by
  have pos := (omega_body v).2
  have l2 : base.length = 2 := rfl
  have len : 3 ≤ (omegaPointer D).length := by
    simp only [omegaPointer,List.length_append,List.length_singleton]
    omega
  refine stem_or_del r v len fun s => ns ?_
  exact List.prefix_of_prefix_length_le s (List.prefix_append _ _) (by
    have : stem.length = 3 := rfl
    rw [List.length_append]
    omega)

/-! ## A kernel evaluator for one-chain tapes -/

/-- Follow successor and transient calls; fail at a limit or a deletion. -/
def unaryRank : ℕ → Pat → Option ℕ
  | 0, _ => none
  | n+1, P =>
    match Raw.case P with
    | .zero => some 0
    | .successor => (unaryRank n P.dropLast).map (· + 1)
    | .M => (M P).bind (unaryRank n)
    | _ => none

theorem reaches_head {P Q : Pat} (h : Reaches P Q) :
    Q = P ∨ ∃ i P', rawStep P i = some P' ∧ Reaches P' Q := by
  unfold Reaches at h
  rcases Relation.ReflTransGen.cases_tail h with e|⟨P',h',st⟩
  · exact .inl e.symm
  · obtain ⟨i,hi⟩ := st
    exact .inr ⟨i,P',hi,h'⟩

/-- **Soundness.** -/
theorem unary_sound : ∀ (n : ℕ) (P : Pat) (k : ℕ), unaryRank n P = some k →
    HasRankRaw P k ∧ ∀ Q, Reaches P Q → Raw.case Q ≠ .del
  | 0, _, _, h => by cases h
  | n+1, P, k, h => by
    rw [unaryRank] at h
    cases c : Raw.case P with
    | zero =>
      rw [c] at h
      obtain rfl := Option.some.inj h
      refine ⟨by simpa using HasRankRaw.zero c,fun Q rq => ?_⟩
      rcases reaches_head rq with rfl|⟨i,P',st,_⟩
      · rw [c]; decide
      · simp [rawStep,c] at st
    | successor =>
      rw [c] at h
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨r,nd⟩ := unary_sound n _ j hj
      refine ⟨by simpa using HasRankRaw.succ c r,fun Q rq => ?_⟩
      rcases reaches_head rq with rfl|⟨i,P',st,rq'⟩
      · rw [c]; decide
      · simp only [rawStep,c] at st
        split_ifs at st
        obtain rfl := Option.some.inj st
        exact nd Q rq'
    | M =>
      rw [c] at h
      obtain ⟨P1,m,hj⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r,nd⟩ := unary_sound n _ k hj
      refine ⟨HasRankRaw.trans c m r,fun Q rq => ?_⟩
      rcases reaches_head rq with rfl|⟨i,P',st,rq'⟩
      · rw [c]; decide
      · simp only [rawStep,c] at st
        split_ifs at st
        rw [m] at st
        obtain rfl := Option.some.inj st
        exact nd Q rq'
    | del => rw [c] at h; cases h
    | limit => rw [c] at h; cases h

/-! ## The witness -/

/-- A body with one row outside `Shell`. -/
def mrows : Pat := [nodeRow 0 3,([0,1,2,4,5],2),([0,1,2,3,4,5,6],3)]

def mbody : Pat := base ++ mrows

def mstar : Pat := omegaPointer mrows

theorem mbody_valid : Valid mbody := valid_iff_syntax.mpr (by decide)
theorem mstar_valid : Valid mstar := valid_iff_syntax.mpr (by decide)
theorem mstar_case : Raw.case mstar = .limit := by decide
theorem mbody_stem : stem <+: mbody := ⟨[([0,1,2,4,5],2),([0,1,2,3,4,5,6],3)],rfl⟩

theorem mrows_not_isolated : ¬ Isolated mrows := by
  intro h
  have x := isolatedOK_iff.mpr h
  revert x
  decide

theorem mbody_unary : unaryRank 8 mbody = some 3 := by decide

/-- The body has rank `3` and no deletion in its cone. -/
theorem mbody_rank : HasRankRaw mbody 3 ∧ ∀ Q, Reaches mbody Q → Raw.case Q ≠ .del := by
  simpa using unary_sound 8 mbody 3 mbody_unary

theorem mbody_stable : Stable mbody := (stableOK_iff mbody_valid).mp (by decide)

/-- **The body is a root tape with a row outside `Shell`.** -/
theorem mbody_root : Root mbody ∧ ¬ Isolated mrows :=
  ⟨⟨mbody_valid,mbody_stable,fun Q rq => mbody_rank.2 Q rq,⟨3,mbody_rank.1⟩⟩,mrows_not_isolated⟩

theorem omega_inj {D D' : Pat} (h : omegaPointer D = omegaPointer D') : D = D' := by
  unfold omegaPointer at h
  rw [List.append_assoc,List.append_assoc] at h
  have h2 := List.append_cancel_left h
  have len : D.length = D'.length := by
    have := congrArg List.length h2
    simpa using this
  exact (List.append_inj h2 len).1

/-- Codex's `times` does not produce `mstar`. -/
theorem mstar_times (D : Pat) (iso : Isolated D) : omegaPointer D ≠ mstar := fun h =>
  mrows_not_isolated (omega_inj h ▸ iso)

theorem mstar_child0 :
    unaryRank 24 (base ++ RawTransientClosure.copies 3 mrows 2) = some 9 := by decide

/-- **The sum law fails without `Isolated`, on tapes with no deletion.** The first child of
`mstar`, two copies of a body of rank `3`, has rank `9` and no deletion in its cone. -/
theorem mstar_first : E mstar 1 = some (base ++ RawTransientClosure.copies 3 mrows 2) ∧
    HasRankRaw (base ++ RawTransientClosure.copies 3 mrows 2) 9 ∧
    ∀ Q, Reaches (base ++ RawTransientClosure.copies 3 mrows 2) Q → Raw.case Q ≠ .del := by
  refine ⟨omega_children (by decide) mbody_valid 0,?_⟩
  simpa using unary_sound 24 _ 9 mstar_child0

theorem mstar_child1 :
    unaryRank 140 (base ++ RawTransientClosure.copies 3 mrows 4) = some 45 := by decide

/-- The second child: four copies, rank `45`, no deletion. -/
theorem mstar_second : E mstar 2 = some (base ++ RawTransientClosure.copies 3 mrows 4) ∧
    HasRankRaw (base ++ RawTransientClosure.copies 3 mrows 4) 45 ∧
    ∀ Q, Reaches (base ++ RawTransientClosure.copies 3 mrows 4) Q → Raw.case Q ≠ .del := by
  refine ⟨omega_children (by decide) mbody_valid 1,?_⟩
  simpa using unary_sound 140 _ 45 mstar_child1

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar_second
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_children
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_junk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.unary_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mbody_root
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar_times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar_first

import LogicUnity.CrossRepo.RoadCrossRootMainTrackTapes
import LogicUnity.CrossRepo.RealizeProductSeparation
import LogicUnity.CrossRepo.JointPinsWellorderPieceTest

/-!
# Track A: tests of the laws

Too strong? The laws refute, by known examples, five readings of "the same arrows, supports and repeated
witnesses" that one might want instead:

* `literal_fails`: equality of idempotents as ultrafilters, for any choice of the marks.
* `slots_fail`: over a normal measure, the positions of the iteration as supports, under any renumbering.
* `fresh_not_disjoint`: the product of two independent copies as a name on two disjoint supports, as a rule for all
  pairs; it is refuted by the pair P, P, and nothing is said about two different names.
* `whole_fails`: all points of a model as names, if some point lies below the first critical point.
* `fragment_not_closed`: one fixed fragment of the critical predilator as a family (for one exception and d below the first critical point).

`reused_not_fresh` separates one draw used twice from two independent draws. Whether the laws are too weak
is tested in the module `MainTrackStatement`.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison RealizeLaverLists
open JointPinsRoom.Full

universe u v w

variable (H : Leveled)

/-! ### Values at small marks -/

theorem index_ne {a b : Code} (k : ℕ) (p : residue k a = 2^k) (q : residue k b ≠ 2^k) :
    index H a ≠ index H b := by
  intro e
  exact q ((zero_iff H k b).mpr (e ▸ (zero_iff H k a).mp p))

theorem slot_index (i n : ℕ) : slot H i n = index H (.app (orbitWord i) (numeral n)) := by
  rw [slot_eq_point,point_eq]

private theorem entry {N a b v : ℕ} (ha : 0 < a) (haN : a ≤ N) (hb : 0 < b) (hbN : b ≤ N)
    (hr : Proofs.III25.readTable N (Proofs.III25.candidateRows N) a b = some v) :
    Proofs.III25.value N a b = v :=
  Option.some.inj ((Proofs.III25.candidateRows_lookup ha haN hb hbN).symm.trans hr)

theorem eight (k : ℕ) (h : 8 ≤ 2^k) : residue k (numeral 3) = 8 := by
  rw [numeral,residue_pure,dyadic_eval]
  exact Proofs.III25.positiveResidue_identity (by decide) h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
/-- The third critical point depends on the positions 0 and 1 (its images are 8, 6 and 5). -/
theorem third_support : slot H 0 3 ≠ slot H 1 3 ∧ slot H 1 3 ≠ slot H 2 3 := by
  have a : Proofs.III25.value 128 1 8 = 128 :=
    entry (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b : Proofs.III25.value 128 2 8 = 64 :=
    entry (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have c : Proofs.III25.value 64 2 8 = 64 :=
    entry (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have d : Proofs.III25.value 64 1 2 = 12 :=
    entry (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have e : Proofs.III25.value 64 12 8 = 32 :=
    entry (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have o (k : ℕ) (h : 1 < 2^k) : Proofs.III25.value (2^k) 1 1 = 2 :=
    (Proofs.III25.value_source _).first Nat.one_pos h
  simp only [slot_index]
  refine ⟨index_ne H 7 ?_ ?_,index_ne H 6 ?_ ?_⟩
  · change Proofs.III25.value (2^7) 1 (residue 7 (numeral 3)) = 2^7
    rw [eight 7 (by decide)]
    exact a
  · change Proofs.III25.value (2^7) (Proofs.III25.value (2^7) 1 1) (residue 7 (numeral 3)) ≠ 2^7
    rw [eight 7 (by decide),o 7 (by decide)]
    exact b ▸ (by decide)
  · change Proofs.III25.value (2^6) (Proofs.III25.value (2^6) 1 1) (residue 6 (numeral 3)) = 2^6
    rw [eight 6 (by decide),o 6 (by decide)]
    exact c
  · change Proofs.III25.value (2^6) (Proofs.III25.value (2^6) 1 (Proofs.III25.value (2^6) 1 1))
      (residue 6 (numeral 3)) ≠ 2^6
    rw [eight 6 (by decide),o 6 (by decide)]
    change Proofs.III25.value 64 (Proofs.III25.value 64 1 2) 8 ≠ 64
    rw [d,e]
    decide

/-! ### Idempotents: equality has to be read from the profiles -/

section
open RealizeObservers RealizeLaverLimit
attribute [local instance] Ultrafilter.semigroup

/-- The idempotents with equality of ultrafilters, and any choice of the marks. -/
noncomputable def literal (θ : ℕ → (idempotents H).Name) : Family.{0} :=
  { idempotents H with same := Eq, mark := θ }

theorem literal_fails (θ : ℕ → (idempotents H).Name) : ¬ Laws H (literal H θ) := by
  intro T
  have h := T.mark_act (numeral 1) 0
  have e : point H (numeral 1) 0 = 0 := (point_fixed _ _).mpr (by rw [index_numeral]; decide)
  rw [e] at h
  exact RealizeProducts.no_fixed _ _ (congrArg Subtype.val h)

/-- One draw used twice never gives the ultrafilter back, and an idempotent is exactly what two independent
draws give back. So the two operations differ on every free idempotent. -/
theorem reused_not_fresh {P : Ultrafilter Stack} (h : FreeIdem P) :
    P * P = P ∧ P.map (fun t => t * t) ≠ P * P := by
  refine ⟨h.2,fun e => ?_⟩
  rw [h.2] at e
  have k : P.map id = P.map (fun t => t * t) := by rw [e]; exact Ultrafilter.map_id P
  refine RealizeProducts.no_gap k (fun t => padicValNat 2 t.length) Nat.one_pos fun t => ?_
  have p : t.length ≠ 0 := Nat.succ_ne_zero _
  change _ = padicValNat 2 (t * t).length
  rw [FreeSemigroup.length_mul,← two_mul,padicValNat.mul (by decide) p,padicValNat.self (by decide),
    add_comm]
  rfl

/-- The profile does not see the difference. -/
theorem reused_same_profile (P : Ultrafilter Stack) :
    RealizeObservers.Same (P.map (fun t => t * t)) (P * P) := by
  rw [RealizeObservers.Same,RealizeLaverLimit.lim_mul _ profile_mul]
  apply RealizeLaverLimit.ext
  intro n
  rw [read_lim]
  change ∀ᶠ t in (P : Filter Stack), (profile (t * t)).val n = _
  filter_upwards [stable P n] with t l
  rw [profile_mul,comp_at,comp_at,l]

end

/-! ### Every critical name has a support, so a fresh copy cannot be a second disjoint support -/

variable {H}

theorem critical_support (x : Critical H) : (Limit.supp x).Nonempty := by
  obtain ⟨w,n,e⟩ := (critical_laws H).reached x
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have s : Limit.supp ((critical H).mark n) = ∅ := by
    rw [← show _ = _ from e,critical_skips,Limit.supp_natural,h,Finset.image_empty]
  have c (i : ℕ) : slot H i n = slot H (i+1) n := by
    by_contra d
    have m := (Limit.anchor_support (D := initial H) (root H) n i).mpr d
    rw [show Limit.supp (Limit.anchor (D := initial H) (root H) n) = ∅ from s] at m
    exact Finset.notMem_empty _ m
  have all (i : ℕ) : slot H 0 n = slot H i n := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih.trans (c i)
  have last : slot H (n+1) n = n := Limit.fixed (D := initial H) (root H) (Limit.enough (root H) n)
  have first := (all (n+1)).trans last
  rw [slot_eq_point,point_fixed] at first
  have z : index H (orbitWord 0) = 0 := index_numeral H 0
  omega

section
open RealizeObservers RealizeLaverLimit
attribute [local instance] Ultrafilter.semigroup

/-- No assignment of critical names to idempotents makes the product of two independent copies, for all pairs, a name whose
support is as large as both supports together. The proof uses a pair P, P; nothing is said about two different names. -/
theorem fresh_not_disjoint (f : (idempotents H).Name → Critical H) :
    ¬ ∀ P Q R : (idempotents H).Name, R.val = P.val * Q.val →
      (Limit.supp (f R)).card = (Limit.supp (f P)).card + (Limit.supp (f Q)).card := by
  intro h
  let P := (idempotents H).mark 0
  have k := h P P P P.property.1.2.symm
  have s := Finset.card_pos.mpr (critical_support (f P))
  omega

end

/-! ### All points of a model -/

section
variable {α : Type v} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{v,w} α} (C : ComposeLaws E)
  (j : E.A)

/-- All points as names, with the actual maps as arrows. -/
noncomputable def whole : Family.{v} where
  Name := α
  same := Eq
  below := (· < ·)
  act c := E.act (eval C j c)
  skip i := E.act (uWord E j i)
  mark := RealizeAbstractTables.gamma E j
  supp x := {i | E.act (uWord E j i) x ≠ E.act (uWord E j (i+1)) x}
  fresh x y z := z = min x y

theorem whole_fails {y : α} (h : y < E.crit j) : ¬ Laws H (whole C j) := by
  intro T
  obtain ⟨w,n,e⟩ := T.reached y
  have fix (w : List ℕ) : (whole C j).skips w y = y := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change E.act (uWord E j i) ((whole C j).skips w y) = y
      rw [ih]
      apply E.crit_fix
      rw [crit_uWord]
      exact h.trans_le ((kappa_strictMono E j).monotone (Nat.zero_le i))
  rw [fix] at e
  have g : RealizeAbstractTables.gamma E j 0 = E.crit j := rfl
  have m := (RealizeAbstractTables.strict E j).monotone (Nat.zero_le n)
  rw [g] at m
  exact (h.trans_le m).ne e

end

/-! ### One normal measure: the marks satisfy the laws, the positions of the iteration are not the supports -/

section
open RealizePair SubtleOmega TriplesMeasureSeeds
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω} {Y : Type v} [LinearOrder Y]
  [WellFoundedLT Y] (D : Representation U Y) {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A)

include D in
theorem model_laws (L : Laver E C) : Laver (D.onAlgebra E) (D.onComposition E C) :=
  ⟨L.assoc,L.left,L.right,L.braid⟩

variable (H)

/-- The marks of a represented model over one normal measure. -/
noncomputable def seeds (L : Laver E C) : Family.{v} :=
  ordinals H (E := D.onAlgebra E) j (model_laws D L)

theorem seeds_laws (L : Laver E C) : Laws H (seeds H D j L) := ordinals_laws H (model_laws D L)

theorem gamma_model (n : ℕ) : RealizeAbstractTables.gamma (D.onAlgebra E) j n =
    RealizeObservers.mark D j n := by
  have t (a : LTerm) : RealizeAbstractTables.term (D.onAlgebra E) j a = RealizeAbstractTables.term E j a := by
    induction a with
    | gen => rfl
    | dot a b p q =>
      change E.app (RealizeAbstractTables.term (D.onAlgebra E) j a) (RealizeAbstractTables.term (D.onAlgebra E) j b) = _
      rw [p,q]
      rfl
  change D.into (seed (M := U) (E.crit (RealizeAbstractTables.term (D.onAlgebra E) j _))) = _
  rw [t]
  rfl

/-- The positions of the iteration on which a point of the model depends: moving the iteration by the
omission of p and by the omission of p+1 gives different points. -/
def positions (y : Y) : Set ℕ :=
  {p | D.push (JointPinsRoom.skipAt p) (JointPinsRoom.skipAt_mono p) y ≠
    D.push (JointPinsRoom.skipAt (p+1)) (JointPinsRoom.skipAt_mono (p+1)) y}

/-- A mark depends on exactly one position of the iteration, the number of its critical point. -/
theorem positions_mark (n : ℕ) : positions D (RealizeObservers.mark D j n) =
    {RealizeAbstractTables.gamma E j n} := by
  ext p
  rw [positions,Set.mem_setOf_eq,RealizeObservers.mark,D.along,D.along,ne_eq,
    D.incl.mono.injective.eq_iff,(seed_strictMono U).injective.eq_iff,JointPinsRoom.skipAt_test,
    Set.mem_singleton_iff,not_not,eq_comm]

/-- The marks over a normal measure with the positions of the iteration as supports, renumbered by σ. -/
noncomputable def seedSlots (L : Laver E C) (σ : ℕ → ℕ) : Family.{v} :=
  { seeds H D j L with supp := fun y => σ '' positions D y.val }

theorem slots_fail (L : Laver E C) (σ : ℕ → ℕ) : ¬ Laws H (seedSlots H D j L σ) := by
  intro T
  have s := third_support H
  have m (i : ℕ) (h : slot H i 3 ≠ slot H (i+1) 3) :
      i ∈ (seedSlots H D j L σ).supp ((seedSlots H D j L σ).mark 3) := by
    refine (T.supp_iff _ _).mpr fun e => h ((T.mark_same _ _).mp ?_)
    exact T.equiv.trans (T.equiv.symm (T.mark_skip i 3)) (T.equiv.trans e (T.mark_skip (i+1) 3))
  have one : (seedSlots H D j L σ).supp ((seedSlots H D j L σ).mark 3) =
      {σ (RealizeAbstractTables.gamma E j 3)} := by
    change σ '' positions D (RealizeAbstractTables.gamma (D.onAlgebra E) j 3) = _
    rw [gamma_model,positions_mark,Set.image_singleton]
  have a := m 0 s.1
  have b := m 1 s.2
  rw [one,Set.mem_singleton_iff] at a b
  omega

end

/-! ### Fragments of the critical predilator -/

section
open JointPinsRoom.Full.Limit.Stages.Hierarchy
  JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces Order

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : (universeAlgebra ho).A)

/-- A name with one position in its support can be sent by an arrow to a name with more. -/
theorem support_grows : ∃ c, ∃ x : Critical H, (Limit.supp x).card ≤ 1 ∧
    1 < (Limit.supp ((critical H).act c x)).card := by
  have K := critical_laws H
  refine ⟨pure (shiftWord 6),(critical H).mark 0,?_,?_⟩
  · have b := (Limit.own (D := initial H) (root H)).base 0
    have e : kappa (initial H) (root H) 0 = 0 := by
      change (initial H).crit (build H .gen) = 0
      rw [crit_build]
      exact index_numeral H 0
    rw [e] at b
    change (Limit.supp (Limit.anchor (D := initial H) (root H) 0)).card ≤ 1
    exact (congrArg Finset.card b).le
  have e : (critical H).act (pure (shiftWord 6)) ((critical H).mark 0) = (critical H).mark 3 := by
    refine (K.mark_act _ _).trans (congrArg _ ?_)
    rw [point_eq]
    exact index_numeral H 3
  rw [e]
  have s := third_support H
  have m (i : ℕ) (h : slot H i 3 ≠ slot H (i+1) 3) :
      i ∈ Limit.supp (Limit.anchor (D := initial H) (root H) 3) :=
    (Limit.anchor_support (D := initial H) (root H) 3 i).mpr h
  exact Finset.one_lt_card.mpr ⟨0,m 0 s.1,1,m 1 s.2,by decide⟩

/-- Under I3 (`z` is a mover of a rank): the fragment that allows one weight above d, for d below the critical
point of z, is not closed under the arrows. -/
theorem fragment_not_closed (L : Leveled) {d : Set.Iio o} (h : d < kappa (universeAlgebra ho) z 0) :
    ∃ c, ∃ x : Part z L d 1 ℕ, ¬ (excess z L d ((critical L).act c x.val)).card ≤ 1 := by
  obtain ⟨c,x,p,q⟩ := support_grows (H := L)
  refine ⟨c,⟨x,by rw [low_excess z L h]; exact p⟩,?_⟩
  rw [low_excess z L h,not_le]
  exact q

/-- Under I3: with any number k of exceptions allowed, each critical name lies in all fragments from some
cap on. -/
theorem fragments_cover (L : Leveled) (x : Critical L) (k : ℕ) :
    ∃ m, ∀ n ≥ m, x ∈ Set.range (forget z L (kappa (universeAlgebra ho) z n) k ℕ) := all_names z L x k

end

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.literal_fails
#print axioms LogicUnity.CrossRepo.MainTrack.reused_not_fresh
#print axioms LogicUnity.CrossRepo.MainTrack.fresh_not_disjoint
#print axioms LogicUnity.CrossRepo.MainTrack.whole_fails
#print axioms LogicUnity.CrossRepo.MainTrack.seeds_laws
#print axioms LogicUnity.CrossRepo.MainTrack.slots_fail
#print axioms LogicUnity.CrossRepo.MainTrack.fragment_not_closed

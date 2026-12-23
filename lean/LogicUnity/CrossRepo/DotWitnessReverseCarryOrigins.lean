import LogicUnity.CrossRepo.DotWitnessReverseThinBarrier
import LogicUnity.CrossRepo.RealizeQiLeast

namespace LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppRibbonCopy RealizeQiSource RealizeLaverLists RealizeQiFactors
open AppFiniteCriticalAction
open RealizeQiUniversality RealizeQiComparison RealizeQiLeast RealizeAbstractTables
open RealizeTapeRecognition RealizeTapePointwise
open DotWitnessReverseThinBarrier

/-- The finite return bound also holds for every actual element of the
initial algebra, including compositions. Its finite observation is a pure
word, and all coordinates in the bound are below the chosen clip. -/
theorem actual_return_bound (H : Leveled) (w : (initial H).A)
    {b c : ℕ} (R : Returns b c) (C : (initial H).crit w < b) :
    2*b ≤ c + (initial H).act w b := by
  let E := initial H
  let N := E.act w b+1
  have L : b ≤ E.act w b := (E.act_strictMono w).le_apply
  have BN : b ≤ N := by change b ≤ E.act w b+1; omega
  obtain ⟨code,rfl⟩ := RealizeQiUniversality.generated H w
  have Lav : Laver (initial H) (ops H) := laver _
  obtain ⟨f,M⟩ := RealizeFiniteObservers.finite (ops H) (root H) Lav code N
  have crit := M.critical
  have act := M.image b BN
  simp only [initial_gamma] at crit act
  change min ((initial H).crit (build H code)) _ = _ at crit
  change min ((initial H).act (build H code) b) _ = _ at act
  have CN : (initial H).crit (build H code) ≤ N := C.le.trans BN
  have AN : (initial H).act (build H code) b < N := Nat.lt_succ_self _
  rw [min_eq_left CN] at crit
  rw [min_eq_left AN.le] at act
  have B := R.relative f (crit ▸ C) (act ▸ AN)
  simpa only [←act] using B

theorem materialize_triple (H : Leveled) {c a u : ℕ} (C : c < a) (A : a < u)
    (T : Triple c a u) :
    ∃ v : (initial H).A, (initial H).crit v = c ∧
      (initial H).act v c = a ∧ (initial H).act v a = u := by
  let E := initial H
  let N := u+1
  have UN : u < N := Nat.lt_succ_self _
  obtain ⟨f,fc,fa,fu⟩ := (triple_iff (C.trans (A.trans UN)) (A.trans UN) UN).mp T
  let v := term E (root H) f
  have M := RealizeFiniteObservers.atom E (root H) N f
  have cc := M.critical
  have aa := M.image c (C.trans (A.trans UN)).le
  have uu := M.image a (A.trans UN).le
  rw [fc] at cc
  rw [fa] at aa
  rw [fu] at uu
  simp only [E,initial_gamma] at cc aa uu
  have below {x t : ℕ} (U : t < N) (Q : min x N = t) : x = t :=
    (min_eq_iff.mp Q).elim (fun a => a.1) (fun a => (U.ne a.1.symm).elim)
  exact ⟨v,below (C.trans (A.trans UN)) cc,below (A.trans UN) aa,below UN uu⟩

/-- A short reply above a dyadic carry can only come from a word
that sends every available triple origin into the new owner band.
The conclusion constrains *all* origins, not a chosen construction. -/
theorem origin_must_land_in_band (H : Leveled) (w : (initial H).A)
    {n c a u : ℕ} (C : c < a) (A : a < u) (T : Triple c a u)
    (Owner : 2^n ≤ (initial H).act w a)
    (Short : (initial H).act w u < 2 * 2^n) :
    2^n ≤ (initial H).act w c ∧ (initial H).act w c < (initial H).act w a := by
  let E := initial H
  obtain ⟨v,Vc,Va,Vu⟩ := materialize_triple H C A T
  let h := E.app w v
  have Hc : E.crit h = E.act w c := by dsimp [h]; rw [E.crit_app,Vc]
  have Hu : E.act h (E.act w a) = E.act w u := by
    have Q := E.act_app w v a
    rwa [Vu] at Q
  refine ⟨?_,E.act_strictMono w C⟩
  by_contra! Bad
  have B := actual_return_bound H h (returns_pow n) (Hc.symm ▸ Bad)
  rw [Nat.zero_add] at B
  have O := (E.act_strictMono h).monotone Owner
  have K := B.trans (O.trans_eq Hu)
  exact Short.not_ge K

/-- In the first slot after the carry a short reply forces exactly
one lower origin for the source gap-pin/request pair. The origin
must hit the dyadic boundary itself. Existence of the origin is
unconditional on every admitted positive-position source pair. -/
theorem short_reply_forces_unique_origin (H : Leveled) (w : (initial H).A)
    {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {i j n : ℕ} (I : 0 < i) (IJ : i < j) (J : j < xs.length)
    (Owner : (initial H).act w (read xs i) = 2^n+1)
    (Short : (initial H).act w (read xs j) < 2*2^n) :
    (∃! c, c < read xs i ∧ Triple c (read xs i) (read xs j)) ∧
    ∀ c < read xs i, Triple c (read xs i) (read xs j) → (initial H).act w c = 2^n := by
  have A := read_lt X.sorted IJ J
  have O : 2^n ≤ (initial H).act w (read xs i) := Owner.symm ▸ Nat.le_succ _
  have same (c : ℕ) (C : c < read xs i) (T : Triple c (read xs i) (read xs j)) :
      (initial H).act w c = 2^n := by
    obtain ⟨L,R⟩ := origin_must_land_in_band H w C A T O Short
    rw [Owner] at R
    omega
  have S : i+1 ≤ j := Nat.succ_le_of_lt IJ
  obtain ⟨c,C,T⟩ := admitted_neighbors_linked X i I (S.trans_lt J)
  have L := read_lt X.sorted (Nat.lt_succ_self i) (S.trans_lt J)
  have U : read xs (i+1) ≤ read xs j := S.eq_or_lt.elim
    (fun e => by rw [e]) (fun d => (read_lt X.sorted d J).le)
  have Q := T.raise C L U
  exact ⟨⟨c,⟨C,Q⟩,fun d D => ((initial H).act_strictMono w).injective
    ((same d D.1 D.2).trans (same c C Q).symm)⟩,same⟩

#print axioms actual_return_bound
#print axioms materialize_triple
#print axioms origin_must_land_in_band
#print axioms short_reply_forces_unique_origin

end LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins

import LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel
import LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins

namespace LogicUnity.CrossRepo.DotWitnessReverseOneRoof

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppRibbonCopy AppFiniteCriticalAction AppFiniteSourceSupply
open RealizeQiSource RealizeLaverLists RealizeQiUniversality RealizeAbstractTables RealizeQiLeast
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RawBLPWellFormed
open RealizeQiCompletion (middle)
open BOPath.Above.Product (stem)
open DotWitnessReverseRoofDuel DotWitnessReverseMiddleDuel DotWitnessReverseCarryOrigins
open RoadWitnessRigid (middle_replies)

variable {H : Leveled}

theorem orbit_admits_face {p r u : ℕ} (U : Admitted middle (At u)) (O : Orbit r p) :
    Admitted middle (At p) := by
  let N := p+r+265
  have PN : p < N := by dsimp [N]; omega
  have RN : r < N := by dsimp [N]; omega
  have ORB : ∀ x ∈ [4,256,r,p], x < N := by intro x M; simp at M; rcases M with rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
  have OLD : ∀ x ∈ [0,1,4,256,p], x < N := by
    intro x M
    simp at M
    rcases M with rfl|rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
  obtain ⟨w,C,A⟩ := (witness_at ORB 1).mp O
  have a : actN N w 4 = 256 := A 0 (by change 0+1<4; decide)
  have b : actN N w 256 = r := A 1 (by change 1+1<4; decide)
  have c : actN N w r = p := A 2 (by change 2+1<4; decide)
  have RP : 256 < r := a.symm.trans_lt ((actN_strict_active (a := w) (by decide : 4 < 256)
    (a.symm ▸ (show 256 < N by dsimp [N]; omega))).trans_eq b)
  have PR : r < p := b.symm.trans_lt ((actN_strict_active (a := w) RP (b.symm ▸ RN)).trans_eq c)
  have PV : Valid stem := valid_iff_syntax.mpr (by decide)
  have PS : stem <+: middle := by decide
  have Pref : Admitted stem [0,1,2,4,256] := take_admitted U PV PS
  refine ⟨Middle.step.valid,rfl,by simp [At,roof,is]; omega,?_⟩
  intro row M
  have shape : middle = stem++[([0,1,3,4,5],2)] := rfl
  rw [shape,List.mem_append,List.mem_singleton] at M
  rcases M with M | rfl
  · have Eq : row.1.map (read (At p)) = row.1.map (read [0,1,2,4,256]) := by
      apply List.map_congr_left
      intro j J
      obtain ⟨i,I,rfl⟩ := List.mem_iff_getElem.mp M
      have h := (PV.rows i I).entry_le J
      change i < 3 at I
      have h : j ≤ 4 := by omega
      interval_cases j <;> rfl
    unfold test
    rw [Eq]
    exact Pref.rows row M
  · change (witness [0,1,4,256,p] 2).isSome = true
    obtain ⟨_,G₁,G₂,G₃,_⟩ := generator_small (show 9 ≤ N by dsimp [N]; omega)
    obtain ⟨f,F,_⟩ := (middle_replies (show 1 ≤ N by dsimp [N]; omega) G₁ G₂ G₃).mpr
      ⟨w,C.2,a,b,c⟩
    exact (witness_at OLD 2).mpr ⟨f,F⟩

theorem orbit_of_actual (H : Leveled) {r p : ℕ} (R : 256 < r) (P : r < p)
    (v : (initial H).A) (C : (initial H).crit v = 4)
    (A : (initial H).act v 4 = 256) (B : (initial H).act v 256 = r)
    (D : (initial H).act v r = p) : Orbit r p := by
  let N := p+1
  have PN : p < N := Nat.lt_succ_self _
  have bounds : ∀ i ∈ [4,256,r,p], i < N := by
    intro i I; simp at I; rcases I with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨code,rfl⟩ := RealizeQiUniversality.generated H v
  have Lav : Laver (initial H) (ops H) := laver _
  obtain ⟨w,M⟩ := RealizeFiniteObservers.finite (ops H) (root H) Lav code N
  have m0 := M.critical
  have m1 := M.image 4 (show 4≤N by omega)
  have m2 := M.image 256 (show 256≤N by omega)
  have m3 := M.image r (show r≤N by omega)
  simp only [initial_gamma] at m0 m1 m2 m3
  change min ((initial H).crit (build H code)) N = _ at m0
  change min ((initial H).act (build H code) 4) N = _ at m1
  change min ((initial H).act (build H code) 256) N = _ at m2
  change min ((initial H).act (build H code) r) N = _ at m3
  rw [C,min_eq_left (by omega)] at m0
  rw [A,min_eq_left (by omega)] at m1
  rw [B,min_eq_left (by omega)] at m2
  rw [D,min_eq_left PN.le] at m3
  refine (witness_at bounds 1).mpr ⟨w,⟨by simp,m0.symm⟩,?_⟩
  intro i I
  change i+1<4 at I
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact m1.symm
  · exact m2.symm
  · exact m3.symm

theorem any_triple_above_roof (H : Leveled) {r u : ℕ}
    (R : 256 < r) (A : Triple 4 256 r) : ∃ q, u ≤ q ∧ Orbit r q := by
  let E := initial H
  obtain ⟨v,C,F,G⟩ := materialize_triple H (by decide : 4 < 256) R A
  let p := E.act v r
  have P : r < p := G.symm.trans_lt (E.act_strictMono v R)
  rcases le_or_gt u p with L|L
  · exact ⟨p,L,orbit_of_actual H R P v C F G rfl⟩
  · obtain ⟨t,T,D⟩ := jump H L
    let h := term E (root H) t
    have Ch : E.crit h = p := T
    have D' : E.act h p = u := D
    have fix (i : ℕ) (I : i ≤ r) : E.act h i = i := E.crit_fix h i (Ch.symm ▸ I.trans_lt P)
    let z := E.app h v
    have Zc : E.crit z = 4 := by dsimp [z]; rw [E.crit_app,C,fix 4 (by omega)]
    have z1 := E.act_app h v 4
    have z2 := E.act_app h v 256
    have z3 := E.act_app h v r
    rw [F,fix 4 (by omega),fix 256 R.le] at z1
    rw [G,fix 256 R.le,fix r le_rfl] at z2
    rw [fix r le_rfl] at z3
    have z3' : E.act z r = u := z3.trans D'
    exact ⟨u,le_rfl,orbit_of_actual H R (P.trans L) z Zc z1 z2 z3'⟩

/-- One admitted roof plus one excluded triple endpoint suffices.
Neither globally least third nor globally least fourth must be
calculated. Every smaller roof can be transported to the tested one. -/
theorem one_roof_exclusion_fails (H : Leveled) {u r : ℕ}
    (U : Admitted middle (At u)) (R : 256 < r) (T : Triple 4 256 r)
    (NoneBelow : ∀ s ≤ r, ¬ Orbit s u) :
    ¬ Descends H middle 3 := by
  classical
  obtain ⟨q,Q,W⟩ := any_triple_above_roof H (u := u) R T
  have X := orbit_admits_face U W
  have F := (finite_test H X).mpr W
  let Existing : ∃ p, Admitted middle (At p) := ⟨u,U⟩
  let p := Nat.find Existing
  have Y : Admitted middle (At p) := Nat.find_spec Existing
  have Min : ∀ a, Admitted middle (At a) → p ≤ a := fun _ h => Nat.find_min' Existing h
  apply DotWitnessReverseLeast.failure_from_least_in_box Middle.step X Y
  · intro ys Z L
    obtain ⟨a,rfl⟩ := lock X ys Z L
    exact roof_compare is (Min a Z)
  · exact F
  · intro v V L
    have Len : v.length = 1 := V.len.trans Middle.one
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp Len
    have C : s ≤ r := (List.forall₂_iff_get.mp L).2 0 (by simp) (by simp)
    have Raised := terminal_raise_to Middle.step (by rfl : is.length = 3+2) Y V (Min u U)
    exact NoneBelow s C ((finite_test H Raised.1).mp Raised.2)

#print axioms orbit_admits_face
#print axioms any_triple_above_roof
#print axioms one_roof_exclusion_fails

end LogicUnity.CrossRepo.DotWitnessReverseOneRoof

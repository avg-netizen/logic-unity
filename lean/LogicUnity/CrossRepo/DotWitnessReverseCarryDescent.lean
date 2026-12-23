import LogicUnity.CrossRepo.DotWitnessReverseCarryHidden
import LogicUnity.CrossRepo.RealizeCompletionProjection

namespace LogicUnity.CrossRepo.DotWitnessReverseCarryDescent

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppRibbonCopy
open AppFiniteCriticalAction AppPartialCopy AppMixedSuffix
open RealizeQiSource RealizeLaverLists RealizeQiUniversality RealizeAbstractTables RealizeQiLeast
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion
open RawBLPWellFormed RawOrderedCopy RawStableCopy
open DotWitnessReverseCarryOrigins DotWitnessReverseCarryHidden

theorem triple_of_actual (H : Leveled) {c a u : ℕ}
    (C : c < a) (A : a < u) (v : (initial H).A)
    (Crit : (initial H).crit v = c)
    (One : (initial H).act v c = a) (Two : (initial H).act v a = u) :
    Triple c a u := by
  let N := u+1
  have U : u < N := Nat.lt_succ_self _
  obtain ⟨code,rfl⟩ := RealizeQiUniversality.generated H v
  have Lav : Laver (initial H) (ops H) := laver _
  obtain ⟨f,M⟩ := RealizeFiniteObservers.finite (ops H) (root H) Lav code N
  have q := M.critical
  have v := M.image c (C.trans (A.trans U)).le
  have w := M.image a (A.trans U).le
  simp only [initial_gamma] at q v w
  change min ((initial H).crit (build H code)) N = _ at q
  change min ((initial H).act (build H code) c) N = _ at v
  change min ((initial H).act (build H code) a) N = _ at w
  rw [Crit,min_eq_left (C.trans (A.trans U)).le] at q
  rw [One,min_eq_left (A.trans U).le] at v
  rw [Two,min_eq_left U.le] at w
  exact (triple_iff (C.trans (A.trans U)) (A.trans U) U).mpr ⟨f,q.symm,v.symm,w.symm⟩

/-- A reply below twice a dyadic boundary, at the first owner past
the boundary, cannot occur at a noninitial chart pair other than the
base pair at slots 1 and 2. For a wide predecessor pull back the word
through the row, then push its initial origin forward as a named
output. That name would hit the dyadic boundary at a noninitial slot. -/
theorem first_carry_descent (H : Leveled) {P : Pat} {xs : List ℕ} (X : Admitted P xs) :
    ∀ i, 0 < i → ∀ j, i < j → j < xs.length → ∀ (w : (initial H).A) (n : ℕ),
      (initial H).act w (read xs i) = 2^n+1 →
      (initial H).act w (read xs j) < 2*2^n →
      i = 1 ∧ (initial H).act w (read xs 0) = 2^n := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro I j IJ J w n Own Short
    let E := initial H
    let k := i-1
    have K : k < P.length := by have := X.length; dsimp [k]; omega
    have Ki : k+1 = i := by dsimp [k]; omega
    let r := P[k]'K
    have R : RowAt i r := Ki ▸ X.valid.rows k K
    obtain ⟨v,V⟩ := ((supported_iff H).mp X).2.2.2 r (List.getElem_mem K)
    have S : i+1 ≤ j := Nat.succ_le_of_lt IJ
    have Top : i+1 < xs.length := S.trans_lt J
    have Near : E.act w (read xs (i+1)) < 2*2^n :=
      ((E.act_strictMono w).monotone
        (S.eq_or_lt.elim
          (fun e => by rw [e])
          (fun e => (read_lt X.sorted e J).le))).trans_lt Short
    have Sz := R.nontrivial
    have Pos := R.step_pos
    have End : r.1.length-2 < r.1.length := by omega
    have Last : r.1.length-1 < r.1.length := by omega
    have EqO : r.1[r.1.length-2] = i := by
      have q := R.own
      unfold fromEnd at q
      rwa [List.getD_eq_getElem _ _ End] at q
    have EqN : r.1[r.1.length-1] = i+1 := by
      have q := R.next
      unfold fromEnd at q
      rwa [List.getD_eq_getElem _ _ Last] at q
    have Tab := List.pairwise_iff_getElem.mp R.increasing
    by_cases B : r.1.length = 3
    · have Step : r.2 = 1 := by rcases R.step with g|g|g <;> omega
      let c := r.1[0]'(by omega)
      have Ci : c < i := (Tab 0 (r.1.length-2) (by omega) End (by omega)).trans_eq EqO
      have LT := read_lt X.sorted Ci (IJ.trans J)
      have LU := read_lt X.sorted (Nat.lt_succ_self i) Top
      have VC : E.crit v = read xs c := by
        obtain ⟨_,q⟩ := V.1
        simpa only [List.getElem_map] using q
      have VA := row_image V 0 (by omega)
      have VU := row_image V 1 (by omega)
      have XA : r.1.getD (0+r.2) 0 = i := by
        rw [Step,Nat.zero_add,show 1 = r.1.length-2 by omega,List.getD_eq_getElem _ _ End,EqO]
      have XU : r.1.getD (1+r.2) 0 = i+1 := by
        rw [Step,show 1+1 = r.1.length-1 by omega,List.getD_eq_getElem _ _ Last,EqN]
      rw [XA,List.getD_eq_getElem _ _ (by omega)] at VA
      have Isrc : r.1.getD 1 0 = i := by
        calc
          _ = r.1.getD (r.1.length-2) 0 := congrArg (fun l => r.1.getD l 0) (by omega)
          _ = i := R.own
      rw [XU,Isrc] at VU
      have T := triple_of_actual H LT LU v VC VA VU
      have U : 2^n ≤ E.act w (read xs i) := Own.symm ▸ Nat.le_succ _
      obtain ⟨D,D'⟩ := origin_must_land_in_band H w LT LU T U Near
      rw [Own] at D'
      change 2^n ≤ E.act w (read xs c) at D
      change E.act w (read xs c) < 2^n+1 at D'
      have Ce : E.act w (read xs c) = 2^n := by omega
      have Cz : c = 0 := by
        by_contra E'
        exact Short.not_ge (named_dyadic_image_barrier H w X (Nat.pos_of_ne_zero E')
          (Ci.trans IJ) J Ce)
      have NextV := first_carry_origin_immediate H w LT LU T Own Near
      have Ii : i = 1 := by
        by_contra In
        have L' : 1 < i := by omega
        have P₁ := read_lt X.sorted (show 0 < 1 by decide) (L'.trans (IJ.trans J))
        have P₂ := read_lt X.sorted L' (IJ.trans J)
        rw [Cz] at NextV
        omega
      exact ⟨Ii,Cz ▸ Ce⟩
    · have Room : r.2+3 ≤ r.1.length := by rcases R.step with g|g|g <;> omega
      let a := r.1.length-r.2-2
      let e := r.1.length-r.2-1
      have AP : a < r.1.length := by dsimp [a]; omega
      have EP : e < r.1.length := by dsimp [e]; omega
      have Ax : 0 < a := by dsimp [a]; omega
      have AE : a < e := by dsimp [a,e]; omega
      let ca := r.1[a]
      let ce := r.1[e]
      have A0 : 0 < ca := (Nat.zero_le _).trans_lt (Tab 0 a (by omega) AP Ax)
      have AL : ca < ce := Tab a e AP EP AE
      have OE : e ≤ r.1.length-2 := by dsimp [e]; omega
      have Ce : ce ≤ i := OE.eq_or_lt.elim
        (fun q => by
          have eq : r.1[e] = r.1[r.1.length-2] := by congr 1
          exact (eq.trans EqO).le)
        (fun q => (Tab e (r.1.length-2) EP End q).le.trans_eq EqO)
      have CA : ca < i := AL.trans_le Ce
      have VA := row_image V a (by dsimp [a]; omega)
      have VE := row_image V e (by dsimp [e]; omega)
      have aa : a+r.2 = r.1.length-2 := by dsimp [a]; omega
      have ee : e+r.2 = r.1.length-1 := by dsimp [e]; omega
      rw [aa,List.getD_eq_getElem _ _ AP,List.getD_eq_getElem _ _ End,EqO] at VA
      rw [ee,List.getD_eq_getElem _ _ EP,List.getD_eq_getElem _ _ Last,EqN] at VE
      let q := (ops H).comp w v
      have Qa : E.act q (read xs ca) = 2^n+1 := by
        change E.act ((ops H).comp w v) (read xs ca) = _
        rw [(ops H).act_comp,VA,Own]
      have Qe : E.act q (read xs ce) < 2*2^n := by
        change E.act ((ops H).comp w v) (read xs ce) < _
        rw [(ops H).act_comp,VE]
        exact Near
      obtain ⟨Ca0,Q0⟩ := ih ca CA A0 ce AL (Ce.trans_lt (IJ.trans J)) q n Qa Qe
      let c := r.1[0]'(by omega)
      have C0 : c = 0 := by
        have t := Tab 0 a (by omega) AP Ax
        change c < ca at t
        omega
      have l : r.2 < r.1.length := by omega
      let p := r.1[r.2]
      have Ph : 0 < p := (Nat.zero_le _).trans_lt (Tab 0 r.2 (by omega) l Pos)
      have pO : p < i :=
        (Tab r.2 (r.1.length-2) l End (by omega)).trans_eq EqO
      have QV := row_image V 0 (by omega)
      rw [Nat.zero_add,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ l] at QV
      change E.act v (read xs c) = read xs p at QV
      rw [C0] at QV
      have Pb : E.act w (read xs p) = 2^n := by
        change E.act ((ops H).comp w v) (read xs 0) = 2^n at Q0
        rwa [(ops H).act_comp,QV] at Q0
      exact (Short.not_ge (named_dyadic_image_barrier H w X Ph (pO.trans IJ) J Pb)).elim

#print axioms triple_of_actual
#print axioms first_carry_descent

end LogicUnity.CrossRepo.DotWitnessReverseCarryDescent

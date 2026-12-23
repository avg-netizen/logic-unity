import LogicUnity.CrossRepo.DotWitnessReverseZeroCompression
import LogicUnity.CrossRepo.DotWitnessReversePinned

namespace LogicUnity.CrossRepo.DotWitnessReverseTerminalCompress

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppFiniteCriticalAction AppMovingObserver
open AppMixedSuffix AppPartialCopy ReflectionCompletion
open RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeQiUniversality RealizeQiLeast RealizeAbstractTables
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion RoadmapFront
open DotWitnessReverseZeroCompression
open DotWitnessReversePinned (map_le_on)
open RoadWitnessRigid (same_residue)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {H : Leveled} {P : Pat} {k : ℕ} {xs us : List ℕ}

/-- If a terminal row's live word has a sparse last zero, compress
the roof while keeping every earlier source coordinate and
weakly lowering every simultaneous reply. No width restriction. -/
theorem terminal_compress (s : Step P k) (X : Admitted P xs)
    (Terminal : k+1 = P.length) {p q d : ℕ} (Roof : read xs (k+2) = p)
    (Owner : read xs (k+1) < q) (Cut : q<p) (Room : 2*d<2^q)
    {w : LTerm} (Shape : evalL (p+1) w = 2^p-d)
    (W : RowActs (initial H) (term (initial H) (root H) w)
      ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2)
    (Replies : ((ask P k).map (read xs)).map ((initial H).act (term (initial H) (root H) w)) = us) :
    ∃ ys vs, Admitted P ys ∧ s.Feasible H ys vs ∧ ys ⊑ xs ∧ ys ≠ xs ∧ vs ⊑ us := by
  let E := initial H
  let r := P[k]'s.fit
  let old := term E (root H) w
  let new := term E (root H) (shoulder q d)
  let ys := xs.set (k+2) q
  change RowActs E old (r.1.map (read xs)) r.2 at W
  change ((ask P k).map (read xs)).map (E.act old)=us at Replies
  have F : s.Feasible H xs us := ⟨old,W,Replies⟩
  have R : RowAt (k+1) r := s.valid.rows k s.fit
  have Lx : xs.length = k+3 := by rw [X.length,←Terminal]
  have Ly : ys.length = xs.length := List.length_set
  have I : k+2 < xs.length := by omega
  have Prev (i : ℕ) (J : i ≤ k+1) : read ys i = read xs i := by
    rw [read_pos (J.trans_lt (by omega : k+1 < ys.length)),
      read_pos (J.trans_lt (by omega : k+1 < xs.length))]
    change (xs.set (k+2) q)[i]=xs[i]
    exact List.getElem_set_ne (show k+2 ≠ i by omega) (show i < (xs.set (k+2) q).length by change i<ys.length; omega)
  have Top : read ys (k+2) = q := by
    rw [read_pos (I.trans_eq Ly.symm)]
    change (xs.set (k+2) q)[k+2]=q
    exact List.getElem_set_self (I.trans_eq Ly.symm)
  have Sorted : ys.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j Ii Jj L
    rw [←read_pos Ii,←read_pos Jj,Prev i (by omega)]
    rcases show j ≤ k+1 ∨ j=k+2 by omega with B|rfl
    · rw [Prev j B]
      exact read_lt X.sorted L (Jj.trans_eq Ly)
    · rw [Top]
      have B : i≤k+1 := by omega
      exact (B.eq_or_lt.elim (fun eq => by rw [eq]) (fun lt => (read_lt X.sorted lt (by omega)).le)).trans_lt Owner
  have samePrefix (i : ℕ) (J : i≤k+1) : read xs i < q :=
    (J.eq_or_lt.elim (fun eq => by rw [eq]) (fun lt => (read_lt X.sorted lt (by omega)).le)).trans_lt Owner
  have dx : d < 2^p := (show d < 2^q by omega).trans_le
    (Nat.pow_le_pow_right (by decide) Cut.le)
  have A : evalL (p+1) w = evalL (p+1) (shoulder p d) := Shape.trans
    (numeral_at (Nat.sub_pos_of_lt dx) ((Nat.sub_le ..).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))).symm
  have acts i := (same_residue A).2 i
  have termAct (u : LTerm) (i : ℕ) : E.act (term E (root H) u) i = action H u i := by
    have Q : term E (root H) u = build H (RealizeQiComparison.pure u) :=
      (eval_pure (C := ops H) (root H) u).symm
    rw [Q,gen_term]
    rfl
  have Clip (u : LTerm) (i : ℕ) : actN (p+1) u i = min (p+1) (E.act (term E (root H) u) i) := by
    change sigN (p+1) (.dot u (dyadic i)) = _
    rw [sigN_agrees H,termAct]
    rfl
  obtain ⟨a,Ac,Ap,Tr⟩ := shoulder_terminal_transport H Room Cut
  have Wclip (i : ℕ) (B : i<q) (U : E.act old i≤p) :
      action H a (E.act new i) = E.act old i := by
    have Q := (acts i).trans (Tr i B)
    rw [Clip,min_eq_right (Nat.le_succ_of_le U)] at Q
    rw [←termAct (shoulder q d) i] at Q
    exact (min_eq_iff.mp Q.symm).elim (fun c => by omega) (fun c => c.1)
  have unchanged (i : ℕ) (B : i<q) (U : E.act old i<q) :
      E.act new i = E.act old i := by
    have fix := action_fix H a (Ac.symm ▸ U)
    exact (action_mono H a).injective ((Wclip i B (U.trans Cut).le).trans fix.symm)
  have mapRoof (i : ℕ) (B : i<q) (U : E.act old i=p) : E.act new i=q := by
    exact (action_mono H a).injective ((Wclip i B U.le).trans (U.trans Ap.symm))
  have lfit : r.2+2 ≤ r.1.length := R.step_fits
  have pos : 0<r.2 := R.step_pos
  have Last : r.1.length-1 < r.1.length := by have := R.nontrivial; omega
  have Lst : r.1[r.1.length-1] = k+2 := by
    have e := R.next
    unfold fromEnd at e
    rwa [List.getD_eq_getElem _ _ Last] at e
  have End : r.1.length-2 < r.1.length := by have := R.nontrivial; omega
  have EndEq : r.1[r.1.length-2] = k+1 := by
    have e := R.own
    unfold fromEnd at e
    rwa [List.getD_eq_getElem _ _ End] at e
  have tab := List.pairwise_iff_getElem.mp R.increasing
  have earlier (j : ℕ) (J : j < r.1.length-1) : r.1[j]'(J.trans Last) ≤ k+1 := by
    have e : j ≤ r.1.length-2 := by omega
    rcases e.eq_or_lt with E'|E'
    · have H' : (r.1[j]'(J.trans Last)) = r.1[r.1.length-2] := by congr 1
      exact (H'.trans EndEq).le
    · exact ((tab j _ (J.trans Last) End E').trans_eq EndEq).le
  have critBound : E.crit old < q := by
    have c := W.1
    obtain ⟨a,C⟩ := c
    rw [List.getElem_map] at C
    exact C.symm ▸ samePrefix _ (earlier 0 (by omega))
  have critImg : E.act old (E.crit old) < q := by
    have c := W.1
    obtain ⟨a,C⟩ := c
    rw [List.getElem_map] at C
    have D := row_image W 0 (by omega)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega),←C] at D
    exact D.symm ▸ samePrefix _ (earlier r.2 (by omega))
  have Crit : E.crit new = E.crit old := by
    by_contra C
    rcases lt_or_gt_of_ne C with L|L
    · have V := E.crit_lt new
      have Eq := unchanged (E.crit new) (L.trans critBound)
        (by rw [E.crit_fix _ _ L]; exact L.trans critBound)
      rw [Eq,E.crit_fix _ _ L] at V
      exact V.false
    · have V := E.crit_lt old
      have Eq := unchanged (E.crit old) critBound critImg
      rw [E.crit_fix _ _ L] at Eq
      exact (V.ne Eq).elim
  have NewW : RowActs E new (r.1.map (read ys)) r.2 := by
    refine ⟨⟨by simp; have := R.nontrivial; omega,?_⟩,?_⟩
    · rw [List.getElem_map,Prev _ (earlier 0 (by omega)),Crit]
      obtain ⟨_,C⟩ := W.1
      simpa only [List.getElem_map] using C
    · intro i B
      have B' : i+r.2 < r.1.length := by simpa using B
      have B₀ : i < r.1.length-1 := by omega
      rw [List.getElem_map,List.getElem_map,Prev _ (earlier i B₀)]
      have Act := W.2 i (by simpa using B')
      simp only [List.getElem_map] at Act
      have Small := samePrefix _ (earlier i B₀)
      rcases show i+r.2 < r.1.length-1 ∨ i+r.2 = r.1.length-1 by omega with B|B
      · rw [Prev _ (earlier _ B)]
        exact (unchanged _ Small (Act.symm ▸ samePrefix _ (earlier _ B))).trans Act
      · have G : r.1[i+r.2] = k+2 := by
          have h : r.1[i+r.2] = r.1[r.1.length-1] := by congr 1
          exact h.trans Lst
        rw [G,Top]
        exact mapRoof _ Small (Act.trans (G ▸ Roof))
  have Y : Admitted P ys := by
    refine (supported_iff H).mpr ⟨X.valid,Ly.trans X.length,Sorted,?_⟩
    intro row M
    obtain ⟨i,I,rfl⟩ := List.mem_iff_getElem.mp M
    rcases lt_or_eq_of_le (show i≤k by omega) with L|rfl
    · obtain ⟨v,V⟩ := ((supported_iff H).mp X).2.2.2 _ (List.getElem_mem I)
      have Eq : P[i].1.map (read ys) = P[i].1.map (read xs) := by
        apply List.map_congr_left
        intro a Ha
        exact Prev a (((X.valid.rows i I).entry_le Ha).trans (by omega))
      exact ⟨v,Eq.symm ▸ V⟩
    · exact ⟨new,NewW⟩
  let vs := ((ask P k).map (read ys)).map (E.act new)
  have VF : s.Feasible H ys vs := ⟨new,NewW,rfl⟩
  have D := (pointwise_iff Ly).mpr fun i Ii => by
    rcases show i≤k+1 ∨ i=k+2 by omega with J|rfl
    · rw [Prev i J]
    · rw [Top,Roof]; exact Cut.le
  have Ne : ys ≠ xs := fun E => Cut.ne (Top.symm.trans ((congrArg (fun v => read v (k+2)) E).trans Roof))
  refine ⟨ys,vs,Y,VF,D,Ne,?_⟩
  unfold vs
  rw [←Replies,List.map_map,List.map_map]
  apply map_le_on
  intro i J
  have Below : i≤k+1 := by
    have T₁ := (s.gap.2 i J).2
    have T₂ := (gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    omega
  have T := List.mem_map_of_mem (f:=read xs) J
  have M : E.act old (read xs i) ∈ us := Replies ▸ List.mem_map_of_mem T
  have U := (in_gap.mp ((s.interval X F).subset M)).2
  rw [Roof] at U
  rw [Function.comp_apply,Function.comp_apply,Prev i Below,←Wclip _ (samePrefix i Below) U.le]
  exact (action_mono H a).le_apply

#print axioms terminal_compress

end LogicUnity.CrossRepo.DotWitnessReverseTerminalCompress

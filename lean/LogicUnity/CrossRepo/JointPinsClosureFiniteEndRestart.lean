import LogicUnity.CrossRepo.JointPinsClosureFiniteEndFixed

/-!
# Restarting through a finite last descent

The restart threshold is the successor of the last descending
input. The ambient bound may be shortened to leave out descents
above the maximum.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {s' v : Ω}

theorem FiniteEndBand.restricted (D : FiniteEndBand hreg q d a p c t δ b r)
    (w : c ⋖ s') (g : c < v) (k : v ≤ δ) (R : ∀ h < v, h ≤ s' ∨ c < t)
    (N : ∀ z h, c < z → z ≤ t → h < v → ¬Motion (o) h d z) :
    RestartRegion a r c v := by
  classical
  have B := D.band
  have U := D.stuck
  have h := D.below
  have ac := (D.layer_top hreg).le.trans_lt h
  have proper (n) (x y : ℕ → Ω) (e : E n x y) (l : y n < v)
      (i) (j : i < n) (t : a ≤ x i) (s : x i ≤ c) : y i ≤ c := by
    by_contra! q'
    have v' := l.trans_le k
    have z := B.first.lt.le.trans t
    have u := U.base.proper _ _ _ e v' _ j (U.limit.1.le.trans z) (s.trans B.high)
    have G := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower z (s.trans B.high))
    have K := (G.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right
      (fun m => N _ _ q' u l m.2)
    exact q'.not_ge (D.proper hreg e v' j t s K)
  have fixed (n) (x y : ℕ → Ω) (e : E n x y) (l : y n < v) (s : r < y n)
      (i) (j : i < n) (t' : a ≤ x i) (u : y i ≤ c) : FixThrough d n x y := by
    rcases le_or_gt (y n) s' with z|z
    · exact D.near_fixed hreg w e s (l.trans_le k) z j t' u
    exact D.far_fixed hreg w ((R _ l).resolve_left z.not_ge) e z (l.trans_le k) j t' u
  obtain ⟨A,J⟩ := U.base.out
  let Z := insert d (insert q A)
  have H := D.layer_top hreg
  refine ⟨ac,H.le,h,H.level,?_,g,B.top,proper,?_,Z,?_,?_⟩
  · intro n x y e u l i j t' s
    have y' := proper _ _ _ e l _ j t'.le (s.trans h.le)
    exact (D.touch hreg e (l.trans_le k) (u.trans_le (e.shape.le _ le_rfl))
      j (D.first.1.trans t').le s y').1
  · intro n x y e l i j b b' s
    exact D.fixed hreg w e s (l.trans_le k) (R _ l) j b b'
  · intro z m
    have b := U.limit.1.trans B.first.lt
    simp only [Z,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [B.first.lt.le,b.le,(J.1 _ m).trans b.le]
  intro n x y e l z z' s
  have d' := B.first.lt.trans z
  have Y := h.trans s
  have V := l.trans_le k
  rcases lt_or_ge t (y n) with t'|t'
  · obtain ⟨n',f,T⟩ := J.2 _ _ _ e V (U.limit.1.trans d') (z'.trans B.high) t'
    have g' := U.limit.1.trans B.first.lt
    refine ⟨n',fun _ j => (f _ j).trans g',?_⟩
    intro F u f Z' m H _ _ j
    have Q := Z' (by simp [Z] : q ∈ Z)
    exact T _ _ _ (fun _ z => Z' (by simp [Z,z])) m
      ⟨H.mono,fun _ p h => H.fix _ p (h.trans g'),H.bound,H.keep⟩ Q (H.fix _ Q g') j
  have pos : 0 < n := by
    by_contra! j
    obtain rfl := Nat.eq_zero_of_le_zero j
    have T : Reach (x 0) (y 0) :=
      e.congr (by intro i k; interval_cases i; rfl) (by intro i k; interval_cases i; rfl)
    exact s.not_ge (B.level.blocks (T.param d') z')
  have lo (i) (j : i < n) : y i < d := by
    by_contra! d'
    have c' := (e.shape.right _ _ j le_rfl).le.trans t'
    have X := U.limit.floor e V j d' c'
    have u := (e.shape.left _ _ j le_rfl).le.trans z'
    have W : y i ≤ c := by
      rcases lt_or_ge (y i) a with e'|e'
      · exact (e'.trans ac).le
      rcases lt_or_ge (x i) a with e'|e'
      · have L := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
          ((U.limit.reach hreg U.lt.le).2.lower X (u.trans B.high))
        by_contra! G
        have K := (L.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right
          (fun m => N _ _ G c' l m.2)
        exact G.not_ge ((B.first.hold hreg e (ac.trans s).le V j X e' K).1.ge.trans
          (e'.trans ac).le)
      exact proper _ _ _ e l _ j e' u
    have T : FixThrough d n x y := by
      rcases le_or_gt (x i) r with x'|x'
      · exact (D.touch hreg e V Y j X x' W).2
      exact fixed _ _ _ e l Y _ j ((D.layer_top hreg).le.trans_lt x').le W
    exact s.not_ge (B.level.blocks (T.age e (B.first.lt.trans z)) z')
  refine ⟨pos,fun _ j => (lo _ j).trans B.first.lt,?_⟩
  intro F u f Z' m H _ _ j
  have D := Z' (Finset.mem_insert_self _ _)
  have fd := H.fix _ D B.first.lt
  have W := H.keep _ _ _ e m
  have T : Reach (f d) (f (y n)) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (d'.le.trans (z'.trans s.le)) t')
    (fun _ _ => ⟨D,(m _ le_rfl).2⟩)
  rw [fd] at T
  have y' := fd.ge.trans_lt (H.mono _ D _ (m _ le_rfl).1 d')
  have G (i) (k : i < n) : (f ∘ y) i < d :=
    (H.fix _ (m _ k.le).2 ((lo _ k).trans B.first.lt)).trans_lt (lo _ k)
  have I := shorten_terminal W pos T y'.le G d'.le j le_rfl
  refine E.congr I ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp
  · simp [j.ne,H.fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt ((lo _ j).trans B.first.lt))]
  · simp
  simp [j.ne,H.fix _ (m _ j.le).2 ((lo _ j).trans B.first.lt)]

theorem FiniteEndBand.local_restart (D : FiniteEndBand hreg q d a p c t δ b r)
    (w : c ⋖ s') (j : s' ⋖ v) : RestartRegion a r c v := by
  have k := D.stuck.room D.band.high w
  exact D.restricted hreg w (w.lt.trans j.lt) (le_of_not_gt (j.2 k))
    (fun _ l => Or.inl (j.le_of_lt l)) (fun _ _ z _ h M =>
      (j.le_of_lt h).not_gt ((le_of_not_gt (w.2 z)).trans_lt M.hi))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.restricted
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.local_restart

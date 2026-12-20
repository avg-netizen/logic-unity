import LogicUnity.CrossRepo.JointPinsClosureRelativeResponse

/-!
# Restarting beyond the last descent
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

variable {z' r' w' : Ω}

variable {s' v : Ω}

theorem PreparedEnd.far_fixed (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (h : c < t) (e : E n x y) (k : s' < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y := by
  classical
  have B := D.band
  have U := D.stuck
  intro F low
  let G := insert d (insert c (insert s' F))
  have D0 : d ∈ G := by simp [G]
  have H : c ∈ G := by simp [G]
  have R : s' ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have w' := D.motion.1.trans ((D.up hreg).trans (D.below hreg))
  obtain ⟨f,T,Q,fc,fd⟩ := D.response hreg e (w.lt.trans k) v j g l G (by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [w'.trans (w.lt.trans k),w.lt.trans k,k,low _ m])
  rcases fd with fd|fd
  · have V := Q.restrict Z
    refine ⟨f,⟨V.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),V.bound,V.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd,V.fix _ i s]
  have M : Reach (f d) (f s') := T.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (w'.trans w.lt).le
      (le_of_not_gt (w.2 h))) (fun _ _ => ⟨D0,R⟩)
  have f' := ((T.mono _ D0 _ H w').trans_eq fc).le
  have X := (D.le hreg).trans fd.le
  exact ((fc.ge.trans_lt (T.mono _ H _ R w.lt)).not_ge (B.top.2
    (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 X f') M))).elim

theorem ControlledEnd.far_fixed (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (h : c < t) (e : E n x y) (k : s' < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y :=
  (D.prepare hreg).far_fixed hreg w h e k v j g l

theorem RelativeEnd.far_fixed (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (h : c < t) (e : E n x y) (k : s' < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y :=
  (D.control hreg).far_fixed hreg w h e k v j g l

theorem PreparedEnd.near_fixed (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ) (u : y n ≤ s')
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y := by
  classical
  have B := D.band
  have U := D.stuck
  rcases lt_or_ge r (x i) with m'|m'
  swap
  · exact (D.touch hreg e v k j (D.first.1.le.trans g) m' l).2
  intro F low
  obtain ⟨W,L',J'⟩ := D.guard
  let G := insert d (insert b (insert r (insert (y i) (W ∪ F))))
  have D0 : d ∈ G := by simp [G]
  have B0 : b ∈ G := by simp [G]
  have P : r ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have V : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m
    exacts [D.motion.1.trans ((D.up hreg).trans k),(D.up hreg).trans k,k,
      e.shape.right _ _ j le_rfl,(L' _ m).trans_lt k,low _ m]
  have L := B.first.lt.le.trans (g.trans (e.shape.le _ j.le))
  have M := D.mark hreg e k v j L l
  obtain ⟨f,T,Q,fd⟩ := U.local_respond e v j L (l.trans B.high) M G V
  rcases fd.eq_or_lt with fd|fd
  · have R := Q.restrict Z
    refine ⟨f,⟨R.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),R.bound,R.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd.symm,R.fix _ i s]
  have R : Reach (f d) (f (y i)) := T.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower L (l.trans B.high)) (fun _ _ => ⟨D0,Y⟩)
  rw [T.pin _ j.le Y] at R
  have W (z) (m : z ∈ G) : f z ≤ c :=
    w.le_of_lt (((Q.bound _ m).trans_le (e.shape.le _ le_rfl)).trans_le u)
  have h := le_of_not_gt fun h =>
    (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ fd h (R.lower h.le g)
  have X := (J' _ (fun _ m => by simp [G,m]) _ _ Q (.inr (W _ B0))).2 h ⟨_,m',R⟩
  have J := (D.restore hreg Q D0 P X.le
    (fun _ m => w.le_of_lt ((V _ m).trans_le u)) W).restrict Z
  refine ⟨_,⟨J.mono,?_,?_,J.bound,J.keep⟩,fun _ _ u => if_pos
    (u.trans (D.motion.1.trans (D.up hreg)).le)⟩
  · intro z i u'
    by_cases h : z ≤ r
    · exact if_pos h
    exact (show restoreThrough r f z = f z from if_neg h).trans (T.fix _ (Z i) u')
  intro u' i m
  by_cases b : y u' ≤ r
  · rw [show restoreThrough r f (y u') = y u' from if_pos b]
    rcases lt_or_ge (y u') d with u''|u''
    · exact (Q.fix _ (Z m) u'').symm.trans (T.pin _ i (Z m))
    have j' := i.lt_of_ne fun s => k.not_ge (s ▸ b)
    have f' := U.limit.floor e v j' u'' (b.trans ((D.below hreg).le.trans B.high))
    exact (D.touch hreg e v k j' f' ((e.shape.le _ i).trans b) (b.trans (D.below hreg).le)).1.symm
  exact (show restoreThrough r f (y u') = f (y u') from if_neg b).trans (T.pin _ i (Z m))


theorem ControlledEnd.near_fixed (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ) (u : y n ≤ s')
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y :=
  (D.prepare hreg).near_fixed hreg w e k v u j g l

theorem RelativeEnd.near_fixed (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ) (u : y n ≤ s')
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y :=
  (D.control hreg).near_fixed hreg w e k v u j g l

theorem PreparedEnd.fixed (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ)
    (h : y n ≤ s' ∨ c < t) (j : i < n) (g : a ≤ y i) (l : y i ≤ c) :
    FixThrough a n x y := by
  have X := D.floor hreg e k v j g l
  refine D.promote hreg e v k j X l ?_
  rcases le_or_gt (y n) s' with z|z
  · exact D.near_fixed hreg w e k v z j X l
  exact D.far_fixed hreg w (h.resolve_left z.not_ge) e z v j X l

theorem ControlledEnd.fixed (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ)
    (h : y n ≤ s' ∨ c < t) (j : i < n) (g : a ≤ y i) (l : y i ≤ c) :
    FixThrough a n x y :=
  (D.prepare hreg).fixed hreg w e k v h j g l

theorem RelativeEnd.fixed (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ)
    (h : y n ≤ s' ∨ c < t) (j : i < n) (g : a ≤ y i) (l : y i ≤ c) :
    FixThrough a n x y :=
  (D.control hreg).fixed hreg w e k v h j g l

theorem PreparedEnd.restricted (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (g : c < v) (k : v ≤ δ) (R : ∀ h < v, h ≤ s' ∨ c < t)
    (N : ∀ z h, c < z → z ≤ t → h < v → ¬Motion (o) h d z) :
    RestartRegion a r c v := by
  classical
  have B := D.band
  have U := D.stuck
  have h := (D.below hreg)
  have ac := (D.le hreg).trans_lt h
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
  refine ⟨ac,D.le hreg,h,D.level,?_,g,B.top,proper,?_,Z,?_,?_⟩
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
      exact fixed _ _ _ e l Y _ j ((D.le hreg).trans_lt x').le W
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

theorem ControlledEnd.restricted (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (g : c < v) (k : v ≤ δ) (R : ∀ h < v, h ≤ s' ∨ c < t)
    (N : ∀ z h, c < z → z ≤ t → h < v → ¬Motion (o) h d z) :
    RestartRegion a r c v :=
  (D.prepare hreg).restricted hreg w g k R N

theorem RelativeEnd.restricted (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (g : c < v) (k : v ≤ δ) (R : ∀ h < v, h ≤ s' ∨ c < t)
    (N : ∀ z h, c < z → z ≤ t → h < v → ¬Motion (o) h d z) :
    RestartRegion a r c v :=
  (D.control hreg).restricted hreg w g k R N

theorem PreparedEnd.local_restart (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (j : s' ⋖ v) : RestartRegion a r c v := by
  have k := D.stuck.room D.band.high w
  exact D.restricted hreg w (w.lt.trans j.lt) (le_of_not_gt (j.2 k))
    (fun _ l => Or.inl (j.le_of_lt l)) (fun _ _ z _ h M =>
      (j.le_of_lt h).not_gt ((le_of_not_gt (w.2 z)).trans_lt M.hi))

theorem ControlledEnd.local_restart (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (j : s' ⋖ v) : RestartRegion a r c v :=
  (D.prepare hreg).local_restart hreg w j

theorem RelativeEnd.local_restart (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (j : s' ⋖ v) : RestartRegion a r c v :=
  (D.control hreg).local_restart hreg w j

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.restricted
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.restricted
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.local_restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.local_restart

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.far_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.near_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.restricted
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.local_restart

import LogicUnity.CrossRepo.JointPinsClosureTestedCopy

/-!
# Preservation for the tested restart

The lower tests bound both endpoints of the interval.
A terminal crossing above the start cannot contain a
proper input in common reach, since that would force
the image of the whole tested cut into a lower output.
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


variable {i : ℕ} {A F : Finset Ω} {f : Ω → Ω}

theorem TestedCap.prepare (L : TestedCap hreg q d b t)
    (e : E n x y) (k : y n < S) (s : b < y n) (j : i < n)
    (g : d ≤ y i) (u : y i ≤ t)
    (M : d ∈ F) (B : b ∈ F) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ TestedCopy d b t (x n) F f := by
  classical
  obtain ⟨A,AL,T⟩ := L.mark hreg e s j g u
  obtain ⟨A',AL',T'⟩ := L.mark_at hreg e s j g u L.low.le le_rfl
  have s := e.shape.right _ _ j le_rfl
  let C' := insert q (F.filter (· < d))
  have m : C'.Nonempty := Finset.insert_nonempty _ _
  have hA : C'.max' m < d := (Finset.mem_insert.mp (C'.max'_mem m)).elim
    (fun r => r.trans_lt L.limit.1) (fun r => (Finset.mem_filter.mp r).2)
  obtain ⟨r,h,l,_,G⟩ := L.limit.2 _ hA
  let W := insert (y i) (F ∪ (A ∪ A'))
  have Y : y i ∈ W := Finset.mem_insert_self _ _
  have K : F ⊆ W := fun _ z => by simp [W,z]
  obtain ⟨f,H,V⟩ := G.fixed _ _ _ e k _ j (l.le.trans g) u W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|m|m|m
    exacts [s,low _ m,AL _ m,AL' _ m])
  have X : PosCopy (x n) (x 0) W f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have D := X.restrict K
  have fd := T _ _ H (fun _ z => by simp [W,z])
  have fy := H.pin _ j.le Y
  have fixes (z) (m' : z ∈ F) (j : z < d) : f z = z :=
    V _ (K m') ((C'.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m',j⟩))).trans h.le)
  have N : PosCopy (x n) d F f := ⟨D.mono,fixes,D.bound,D.keep⟩
  have fb := T' _ _ H (fun _ z => by simp [W,z])
  have c : f d ≤ f (y i) := g.eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun h => (H.mono _ (K M) _ Y h).le)
  have Z := L.top hreg
  have X' : Reach d (f d) := Reach.lower Z.1 fd
    (c.trans (fy.le.trans ((e.shape.le _ j.le).trans u)))
  have W' : Reach (f d) (f b) := H.keep _ _ _
    (Reach.lower Z.1 L.low.le L.high.le) (fun _ _ => ⟨K M,K B⟩)
  exact ⟨f,⟨D.mono,D.fix,fun _ s z => H.pin _ s (K z),D.bound,D.keep⟩,N,M,B,fd,fb,
    Z.2 (JointPinsCoreHardWalls.reach_trans X' W')⟩

theorem TestedCap.low_inputs (L : TestedCap hreg q d b t) (e : E n x y)
    (h : x n ≤ b) (k : b < y n) (u : y n ≤ t) :
    ∀ i < n, y i < d :=
  fun _ m => lt_of_not_ge fun l => h.not_gt (L.floor hreg e k m l
    ((e.shape.right _ _ m le_rfl).le.trans u))

theorem TestedCap.inner (L : TestedCap hreg q d b t)
    (e : E n x y) (m : On F n x y) (K : TestedCopy d b t a F f)
    (r : d ≤ x n) (h : x n ≤ b) (k : b < y n) (u : y n ≤ t) :
    At n x y (x n) (f (y n)) := by
  have D := L.low.le
  have fd : f d ≤ f b := (K.copy.mono _ K.root _ K.high L.low).le
  have R : Reach (f d) (f (y n)) :=
    K.copy.keep _ _ _ (Reach.lower (L.top hreg).1 (D.trans k.le) u)
      (fun _ _ => ⟨K.root,(m _ le_rfl).2⟩)
  have T := JointPinsCoreHardWalls.reach_trans
    (Reach.lower (L.top hreg).1 K.floor (fd.trans K.ceiling)) R
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · have U : Reach (x 0) (y 0) :=
      e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
    have z := r.eq_or_lt.resolve_right fun l => k.not_ge ((L.level hreg).blocks (U.param l) h)
    refine E.congr T ?_ ?_ <;> intro i j <;> interval_cases i <;> simp [z]
  have Y := L.low_inputs hreg e h k u
  have W := K.copy.keep _ _ _ e m
  have v : d ≤ f (x n) := by
    rcases r.eq_or_lt with z|z
    exacts [K.floor.trans_eq (congrArg f z),K.floor.trans (K.copy.mono _ K.root _ (m _ le_rfl).1 z).le]
  have w (i) (j : i < n) : (f ∘ y) i < d :=
    (K.copy.fix _ (m _ j.le).2 (Y _ j)).trans_lt (Y _ j)
  have B := (h.trans K.raised).trans (K.copy.mono _ K.high _ (m _ le_rfl).2 k).le
  have Z := shorten_terminal W pos T v w r B le_rfl
  refine E.congr Z ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp
  · simp [j.ne,K.copy.fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (Y _ j))]
  · simp
  simp [j.ne,K.copy.fix _ (m _ j.le).2 (Y _ j)]

theorem TestedCap.keep (L : TestedCap hreg q d b t) (J : Exterior q t S A)
    (s : A ⊆ F) (Q : q ∈ F) (K : TestedCopy d b t a F f) (I : ThroughCut d b t a)
    (e : E n x y) (v : y n < S) (m : On F n x y) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have W := K.copy.keep _ _ _ e m
  have D := L.low.le
  rcases le_or_gt (y n) b with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ b := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough b f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough b f _ = _ from if_pos (Y _ j)).symm)
  rcases lt_or_ge b (x n) with k|k
  · refine K.above I e m k ?_
    intro i j u
    rcases u with ⟨g,h⟩|⟨g,h⟩
    · exact L.hold hreg e v l j (le_of_not_gt fun r => g (K.copy.fix _ (m _ j.le).1 r)) h
    exact L.hold hreg e v l j (L.pass hreg e j
      (le_of_not_gt fun r => g (K.copy.fix _ (m _ j.le).2 r)) (h.trans L.high.le))
      ((e.shape.le _ j.le).trans h)
  rcases le_or_gt d (x n) with r|r
  · have U : At n x y (x n) (f (y n)) ∧ ∀ i < n, y i < d := by
      rcases le_or_gt (y n) t with g|g
      · exact ⟨L.inner hreg e m K r k l g,L.low_inputs hreg e k l g⟩
      obtain ⟨_,Y,B⟩ := J.2 _ _ _ e v (L.limit.1.trans_le r)
        (k.trans L.high.le) g
      have H : PosCopy a q F f :=
        ⟨K.copy.mono,fun _ z h => K.copy.fix _ z (h.trans L.limit.1),K.copy.bound,K.copy.keep⟩
      have u := (k.trans K.raised).trans (K.copy.mono _ K.high _ (m _ le_rfl).2 l).le
      exact ⟨B _ _ _ s m H Q (K.copy.fix _ Q L.limit.1) u,fun _ j => (Y _ j).trans L.limit.1⟩
    obtain ⟨N,Y⟩ := U
    refine E.congr N ?_ ?_ <;> intro i u <;> rcases u.eq_or_lt with rfl|u
    · simp [restoreThrough,k]
    · simp [restoreThrough,u.ne,(e.shape.le _ u.le).trans ((Y _ u).le.trans D)]
    · simp [restoreThrough,l.not_ge]
    simp [restoreThrough,u.ne,(Y _ u).le.trans D]
  have X (i) (u : i ≤ n) : x i < d := by
    rcases u.eq_or_lt with rfl|u
    exacts [r,(e.shape.left _ _ u le_rfl).trans r]
  refine W.congr ?_ ?_
  · intro i u
    exact (K.copy.fix _ (m _ u).1 (X _ u)).trans
      (show restoreThrough b f (x i) = x i from if_pos ((X _ u).le.trans D)).symm
  intro i u
  by_cases w : y i ≤ b
  · have j' := u.lt_of_ne fun h => l.not_ge (h ▸ w)
    have z : y i < d := lt_of_not_ge fun h =>
      (X _ u).not_ge (L.pass hreg e j' h (w.trans L.high.le))
    exact (K.copy.fix _ (m _ u).2 z).trans (show restoreThrough b f (y i) = y i from if_pos w).symm
  exact (show restoreThrough b f (y i) = f (y i) from if_neg w).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedCap.keep



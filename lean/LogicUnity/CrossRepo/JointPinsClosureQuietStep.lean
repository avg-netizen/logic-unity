import LogicUnity.CrossRepo.JointPinsClosureQuietGuard

/-!
# Restoring the quiet limit itself

After restoring the strict prefix in a finite test, only a
proper fixed occurrence of the limit needs a new response.
A terminal pair follows from the initial reach, which survives
composition of the two positive copies.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

def Ready (q t : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ i < n, q < y i → y i ≤ t → ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ f q = q

theorem Ready.lower (A : Ready q t n x y) (e : E n x y)
    (j : i < n) (v : q < y i) (b : y i ≤ t) (h : x i = y i)
    (k : ∀ s < i, y s < q) :
    E n (Function.update x i q) (Function.update y i q) := by
  have l := v.le.trans_eq h.symm
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left l
    (fun _ s => (e.shape.le _ (s.le.trans j.le)).trans_lt (k _ s)),
    update_inc e.shape.right v.le k,?_⟩,?_⟩
  · intro u m
    by_cases z : u = i
    · simp [z]
    rw [Function.update_of_ne z,Function.update_of_ne z]
    exact e.shape.le _ m
  intro F low
  rw [Function.update_of_ne j.ne'] at low
  obtain ⟨f,H,Z⟩ := A _ j v b F low
  refine ⟨f,H.mono,?_,?_,?_,H.keep⟩
  · intro z m u
    by_cases r : 0 = i
    · subst i
      rw [Function.update_self] at u
      exact H.fix _ m (u.trans_le l)
    rw [Function.update_of_ne r] at u
    exact H.fix _ m u
  · intro u m d
    by_cases r : u = i
    · subst u; simpa using Z
    rw [Function.update_of_ne r] at d ⊢
    rw [Function.update_of_ne r]
    exact H.pin _ m d
  rw [Function.update_of_ne j.ne']
  exact H.bound

theorem fixed_terminal (e : E n x y) (X : x n = q)
    (V : ∀ i < n, x i = y i) (R : Reach q b) : At n x y q b := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl|l
  · exact R.congr (by intro i j; interval_cases i; simp) (by intro i j; interval_cases i; simp)
  have k : x (n-1) < q := (e.shape.left _ _ (by omega) le_rfl).trans_eq X
  have P : Prefix n x (x (n-1)) := by
    refine ⟨fun _ _ j s => e.shape.left _ _ j s.le,?_⟩
    intro i j
    rcases (show i ≤ n - 1 by omega).eq_or_lt with rfl|h
    · exact le_rfl
    exact (e.shape.left _ _ h (by omega)).le
  have D : Age (x (n-1)) q b := R.param k
  have Z := D.fixed l P
  refine E.congr Z (fun _ _ => rfl) ?_
  intro i j
  rcases j.eq_or_lt with rfl|h
  · simp
  simp [h.ne,V _ h]

theorem StartReach.keep_limit (T : StartReach (o) q p t)
    (Q : Quiet q c) (e : E n x y) (u : y n < c) (m : On F n x y)
    (G : PosCopy a q F f) (z : q ∈ F) (v : q ≤ f q) (g : f q ≤ t)
    (D : Ready q t n (f ∘ x) (f ∘ y)) :
    E n (Function.update f q q ∘ x) (Function.update f q q ∘ y) := by
  classical
  have W := G.keep _ _ _ e m
  rcases v.eq_or_lt with h|h
  · have U : Function.update f q q = f := by
      convert Function.update_eq_self q f using 1
      exact congrArg (Function.update f q) h
    rwa [U]
  by_cases L : ∃ i < n, y i = q
  · obtain ⟨i,j,r⟩ := L
    have X := (T.q_iff hreg e j).mpr r
    have P := D.lower W j (by simpa [r] using h) (by simpa [r] using g)
      (by simp [r,X]) (by
        intro s k
        have l := (e.shape.right _ _ k j.le).trans_eq r
        exact (G.fix _ (m _ (k.le.trans j.le)).2 l).trans_lt l)
    exact P.congr (fun _ k => update_at_unique e.shape.left j.le X k)
      (fun _ k => update_at_unique e.shape.right j.le r k)
  have Y (i) (j : i < n) : y i ≠ q := fun e => L ⟨i,j,e⟩
  have X (i) (j : i < n) : x i ≠ q := fun e' => Y i j ((T.q_iff hreg e j).mp e')
  have fix (r) (j : r ∈ F) (k : r ≤ q) : Function.update f q q r = r := by
    rcases k.eq_or_lt with rfl|l
    · simp
    rw [Function.update_of_ne l.ne]; exact G.fix _ j l
  by_cases b : y n = q
  · have U (i) (j : i ≤ n) : y i ≤ q := by
      rcases j.eq_or_lt with rfl|l
      exacts [b.le,(e.shape.right _ _ l le_rfl).le.trans b.le]
    exact e.congr (fun _ j => (fix _ (m _ j).1 ((e.shape.le _ j).trans (U _ j))).symm)
      (fun _ j => (fix _ (m _ j).2 (U _ j)).symm)
  by_cases B : x n = q
  · have b' := B.ge.trans (e.shape.le _ le_rfl)
    have k : y n ≤ t := le_of_not_gt fun v =>
      (B.le.trans (T.next.le.trans T.end_le)).not_gt (Level.above T.lvl e le_rfl v)
    have V : Reach (f q) (f (y n)) := G.keep _ _ _ (T.high.lower b' k)
      (fun _ _ => ⟨z,(m _ le_rfl).2⟩)
    have K (i) (j : i < n) := (e.shape.left _ _ j le_rfl).trans_eq B
    have Eq (i) (j : i < n) := Q _ _ _ e b' u _ j (K _ j)
    have P := fixed_terminal e B Eq (E.comp (T.high.lower v g) V)
    refine E.congr P ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp [B]
    · rw [Function.update_of_ne j.ne]
      exact (fix _ (m _ j.le).1 (K _ j).le).symm
    · simp [b]
    rw [Function.update_of_ne j.ne]
    exact (fix _ (m _ j.le).2 ((Eq _ j).ge.trans (K _ j).le)).symm
  refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [B]
  · simp [X _ j]
  · simp [b]
  simp [Y _ j]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.keep_limit

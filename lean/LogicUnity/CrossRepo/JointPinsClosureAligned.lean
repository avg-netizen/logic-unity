import LogicUnity.CrossRepo.JointPinsClosureQuietCut

/-!
# Responses fixing the full segment through a proper pin

A row with a proper coordinate in the indicated interval can be
tested while fixing every element of the initial segment. From this,
the successor is rigid as a proper coordinate on both sides.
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


variable {r : Ω} {i : ℕ}

def Aligned (a t c : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    ∀ i < n, a < y i → y i ≤ t → ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z ≤ a → f z = z

theorem Aligned.ready (A : Aligned a t c) (e : E n x y) (b : y n < c) :
    Ready a t n x y := by
  classical
  intro i j h v F low
  obtain ⟨f,H,g⟩ := A _ _ _ e b i j h v (insert a F) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [h.trans (e.shape.right _ _ j le_rfl),low _ m])
  have u := Finset.subset_insert a F
  have G : PosCopy (x n) (x 0) (insert a F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have W := G.restrict u
  exact ⟨f,⟨W.mono,W.fix,fun _ k d => H.pin _ k (u d),W.bound,W.keep⟩,
    g _ (Finset.mem_insert_self _ _) le_rfl⟩

theorem Aligned.rigid (A : Aligned a t c) (L : Level t) (w : a ⋖ r) (h : r ≤ t)
    (e : E n x y) (b : y n < c) (j : i < n) :
    x i = r ↔ y i = r := by
  classical
  have d := e.shape.right _ _ j le_rfl
  have atR (u : a < y i) (v : y i ≤ t) (m : r ≤ y i) :
      ∃ f : Ω → Ω, f a = a ∧ f (y i) = x i ∧ a < f r ∧ (r < y i → f r < x i) := by
    let F := ({a,r,y i} : Finset Ω)
    have iA : a ∈ F := by simp [F]
    have iR : r ∈ F := by simp [F]
    have iY : y i ∈ F := by simp [F]
    obtain ⟨f,H,K⟩ := A _ _ _ e b i j u v F (by
      intro z g
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at g
      rcases g with rfl|rfl|g
      exacts [u.trans d,m.trans_lt d,g.trans_lt d])
    have k := K _ iA le_rfl
    have m := H.pin i j.le iY
    exact ⟨f,k,m,k.ge.trans_lt (H.mono _ iA _ iR w.lt),
      fun g => (H.mono _ iR _ iY g).trans_eq m⟩
  constructor
  · intro X
    rcases (X.ge.trans (e.shape.le _ j.le)).eq_or_lt with d|d
    · exact d.symm
    have v : y i ≤ t :=
      le_of_not_gt fun z => (X.le.trans h).not_gt (Level.above L e j.le z)
    obtain ⟨_,_,_,g,k⟩ := atR (w.lt.trans d) v d.le
    exact (w.2 g ((k d).trans_eq X)).elim
  intro Y
  obtain ⟨f,_,M,g,_⟩ := atR (w.lt.trans_eq Y.symm) (Y.le.trans h) Y.ge
  rw [Y] at M
  exact le_antisymm ((e.shape.le _ j.le).trans_eq Y) (le_of_not_gt (w.2 (g.trans_eq M)))

theorem StartReach.aligned (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q c) (nz : o < q) : Aligned q t c := by
  classical
  intro n x y e b i j u v F low
  let A := insert q F
  have z : q ∈ A := Finset.mem_insert_self _ _
  have d : F ⊆ A := Finset.subset_insert _ _
  have g := u.trans (e.shape.right _ _ j le_rfl)
  have l : ∀ r ∈ A, r < y n := by
    intro r m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [g,low _ m]
  obtain ⟨f,H,k⟩ := T.ready hreg L Q nz e b i j u v A l
  have G : PosCopy (x n) (x 0) A f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have K := quiet_copy hreg L Q nz G (fun _ m => (l _ m).trans b)
    (k.ge.trans (H.bound _ z).le) ((e.shape.le _ le_rfl).trans b.le) (by
      intro r m h
      rcases h.eq_or_lt with rfl|h
      · exact k.ge
      exact k.ge.trans (H.mono _ z _ m h).le)
  have W := K.restrict d
  refine ⟨_,⟨W.mono,?_,?_,W.bound,W.keep⟩,?_⟩
  · intro r m h
    by_cases a : r < q
    · exact if_pos a
    exact (show resetAt q f r = f r from if_neg a).trans (H.fix _ (d m) h)
  · intro s h m
    by_cases a : y s < q
    · have s' : s < n := h.lt_of_ne fun e =>
        (lt_irrefl q) (g.trans ((congrArg y e.symm).trans_lt a))
      exact (show resetAt q f (y s) = y s from if_pos a).trans
        (Q _ _ _ e g.le b _ s' ((e.shape.le _ h).trans_lt a)).symm
    exact (show resetAt q f (y s) = f (y s) from if_neg a).trans (H.pin _ h (d m))
  intro r m h
  rcases h.eq_or_lt with eq|h
  · subst r
    exact (show resetAt q f q = f q from if_neg (lt_irrefl _)).trans k
  exact if_pos h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Aligned.rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.aligned

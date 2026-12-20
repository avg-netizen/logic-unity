import LogicUnity.CrossRepo.JointPinsClosureRestartRegion

/-!
# Restoration above a bounded set of exceptional roofs

Only rows ending above the restored parameter need a fixing
response. Below that parameter the restoration is the identity.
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


variable {F : Finset Ω} {f : Ω → Ω} {r u : Ω} {i : ℕ}

theorem RestartRegion.map_reach (T : RestartRegion q r t c) (H : PosCopy a b F f)
    (Q : q ∈ F) (fq : f q = q) (m : d ∈ F) (j : q ≤ d) (u : d ≤ t) :
    Reach q (f d) := by
  have R : Reach (f q) (f d) :=
    H.keep _ _ _ (Reach.lower T.top.1 j u) (fun _ _ => ⟨Q,m⟩)
  rwa [fq] at R

theorem RestartRegion.cross (T : RestartRegion q r t c) {A : Finset Ω} (J : Exterior q t c A) (K : PrefixLevel q a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (g : q < x n) (l : x n ≤ a)
    (u : a < y n) (s : r ≤ a) : Outside q A n x y := by
  classical
  rcases lt_or_ge t (y n) with z|z
  · exact J.2 _ _ _ e b g (l.trans v) z
  have pos : 0 < n := by
    by_contra! j
    obtain rfl := Nat.eq_zero_of_le_zero j
    have R : Reach (x 0) (y 0) :=
      e.congr (by intro i k; interval_cases i; rfl) (by intro i k; interval_cases i; rfl)
    exact u.not_ge (K.blocks (R.param g) l)
  have h (i) (j : i < n) : y i < q := by
    by_contra! k
    have A := T.fixed _ _ _ e b i j k ((e.shape.right _ _ j le_rfl).le.trans z) (s.trans_lt u)
    exact u.not_ge (K.blocks (A.age e g) l)
  refine ⟨pos,h,?_⟩
  intro F v f _ M H Q fq bound
  have W := H.keep _ _ _ e M
  have R := T.map_reach H Q fq (M _ le_rfl).2 ((g.le.trans l).trans u.le) z
  have Y := fq.ge.trans_lt (H.mono _ Q _ (M _ le_rfl).1 g)
  have Z (i) (j : i < n) : (f ∘ y) i < q :=
    (H.fix _ (M _ j.le).2 (h _ j)).trans_lt (h _ j)
  have D := shorten_terminal W pos R Y.le Z g.le bound le_rfl
  refine E.congr D ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp
  · simp [j.ne,H.fix _ (M _ j.le).1 ((e.shape.le _ j.le).trans_lt (h _ j))]
  · simp
  simp [j.ne,H.fix _ (M _ j.le).2 (h _ j)]

theorem FixThrough.proper_age (A : FixThrough q n x y)
    (e : E n x y) (j : i < n)
    (g : q < x i) : Age q (x i) (y i) := by
  classical
  have h := e.shape.le _ j.le
  have k := g.trans_le h
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j l w
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact g
  · intro i j l w
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact k
  · intro i j
    interval_cases i
    exacts [le_rfl,h]
  intro F low
  have w := e.shape.right _ _ j le_rfl
  obtain ⟨f,H,V⟩ := A (insert (y i) F) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [w,(show _ < y i from low _ m).trans w])
  have M : PosCopy (x n) (x 0) (insert (y i) F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have z := Finset.subset_insert (y i) F
  have R := M.restrict z
  refine ⟨f,R.mono,fun _ m l => V _ (z m) (show _ < q from l).le,?_,?_,R.keep⟩
  · intro s m d
    interval_cases s
    exacts [V _ (z d) le_rfl,(lt_irrefl (y i) (low _ d)).elim]
  intro u m
  exact (H.mono _ (z m) _ (Finset.mem_insert_self _ _) (low _ m)).trans_eq
    (H.pin _ j.le (Finset.mem_insert_self _ _))

theorem RestartRegion.pin (T : RestartRegion q r t c) (K : PrefixLevel q a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (j : i < n)
    (g : q < x i) (l : x i ≤ a) (s : r < y n) : y i ≤ a := by
  have h := T.proper _ _ _ e b _ j g.le (l.trans v)
  have A := T.fixed _ _ _ e b i j (g.le.trans (e.shape.le _ j.le)) h s
  exact K.blocks (A.proper_age e j g) l

theorem RestartRegion.keep (T : RestartRegion q r t c) {A : Finset Ω} (E' : Exterior q t c A) (S' : A ⊆ F)
    (K : PrefixLevel q a) (s : r ≤ a) (g : q < a) (v : a ≤ t) (D : FixedBetween q a c)
    (e : E n x y) (b : y n < c) (m : On F n x y)
    (H : PosCopy u q F f) (Q : q ∈ F) (P : a ∈ F)
    (fq : f q = q) (fa : a ≤ f a) (J : AlignAbove q a t u) :
    E n (restoreThrough a f ∘ x) (restoreThrough a f ∘ y) := by
  classical
  have W := H.keep _ _ _ e m
  have R (z) (i : z ∈ F) (l : q < z) (j : z ≤ a) : q < f z ∧ f z ≤ t :=
    ⟨fq.ge.trans_lt (H.mono _ Q _ i l),T.top.2 (T.map_reach H Q fq i l.le (j.trans v))⟩
  have M := restore_order H.mono P fa
  have Z (z) (j : z ∈ F) (s : z ≤ q) : f z = z := by
    rcases s.eq_or_lt with h|h
    exacts [h.symm ▸ fq,H.fix _ j h]
  rcases le_or_gt (y n) a with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ a := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough a f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough a f _ = _ from if_pos (Y _ j)).symm)
  rcases lt_or_ge a (x n) with k|k
  · refine restore_above J e m W (H.bound _ (m _ le_rfl).2) k
      (fa.trans_lt (H.mono _ P _ (m _ le_rfl).1 k)) M Z R ?_
    intro i j u
    apply D _ _ _ e k b _ j
    · exact u.elim And.left (fun r => T.over e b j r.1 (r.2.trans v) (s.trans_lt l))
    exact u.elim And.right (fun r => (e.shape.le _ j.le).trans r.2)
  rcases lt_or_ge q (x n) with j|j
  · obtain ⟨_,Y,B⟩ := T.cross E' K v e b j k l s
    have N := B _ _ _ S' m H Q fq ((k.trans fa).trans (H.mono _ P _ (m _ le_rfl).2 l).le)
    refine E.congr N ?_ ?_ <;> intro i u <;> rcases u.eq_or_lt with rfl|u
    · simp [restoreThrough,k]
    · simp [restoreThrough,u.ne,(e.shape.le _ u.le).trans ((Y _ u).le.trans g.le)]
    · simp [restoreThrough,l.not_ge]
    simp [restoreThrough,u.ne,(Y _ u).le.trans g.le]
  have X (i) (u : i ≤ n) : x i ≤ q := by
    rcases u.eq_or_lt with rfl|u
    exacts [j,(e.shape.left _ _ u le_rfl).le.trans j]
  refine W.congr ?_ ?_
  · intro i u
    exact (Z _ (m _ u).1 (X _ u)).trans
      (show restoreThrough a f (x i) = x i from if_pos ((X _ u).trans g.le)).symm
  intro i u
  by_cases w : y i ≤ a
  · have j' := u.lt_of_ne fun h => l.not_ge (h ▸ w)
    have r : y i ≤ q := le_of_not_gt fun h => (X _ u).not_gt (T.over e b j' h (w.trans v) (s.trans_lt l))
    exact (Z _ (m _ u).2 r).trans (show restoreThrough a f (y i) = y i from if_pos w).symm
  exact (show restoreThrough a f (y i) = f (y i) from if_neg w).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartRegion.keep

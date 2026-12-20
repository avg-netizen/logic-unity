import LogicUnity.CrossRepo.JointPinsClosureReflectBound

/-!
# Downward substitutions at a quiet roof

If every nontrivial row with both endpoints at the roof has
all proper inputs below the base, any sufficiently late point
can replace that roof on a finite support. This preserves
descent at a cofinal limit without a reach from each approximant.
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


def FlatRoof (a b : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → x n = b → y n = b →
    ∀ i < n, a ≤ y i → ∀ j ≤ n, x j = y j

theorem LiftableRoof.flat (D : LiftableRoof a b) : FlatRoof a b :=
  fun _ _ _ e _ y => D.proper _ _ _ e y

theorem RegionLimit.flat (L : RegionLimit q d t δ) (h : b ≤ t) (v : t < δ)
    (Q : QuietRoof q b) : FlatRoof d b := by
  intro n x y e X Y i j g s k
  have z := Y.trans_lt (h.trans_lt v)
  have K (s) (m : s < n) := ((e.shape.right _ _ m le_rfl).trans_eq Y).le.trans h
  rcases k.eq_or_lt with rfl|k
  · exact X.trans Y.symm
  rcases lt_or_ge (y s) d with a|a
  · have s' : s < i := by
      by_contra! u
      rcases u.eq_or_lt with rfl|u
      exacts [a.not_ge g,a.not_ge (g.trans (e.shape.right _ _ u k.le).le)]
    exact L.prior e z j g (K _ j) s' a
  exact Q _ _ _ e Y _ k (L.1.le.trans (L.floor e z k a (K _ k)))

theorem FlatRoof.down (D : FlatRoof a b) (R : Reach a b)
    (L : ∀ z ∈ F, z ≤ b) (K : ∀ z ∈ F, z < b → z < r)
    (g : a ≤ r) (l : r < b) :
    PosCopy b a F (Function.update id b r) := by
  classical
  let f := Function.update id b r
  have Z : f b = r := Function.update_self ..
  have J (z) (m : z < b) : f z = z := Function.update_of_ne m.ne _ _
  have O : OrderOn F f := by
    intro z m w h v
    have u := v.trans_le (L _ h)
    refine (J _ u).trans_lt ?_
    rcases (L _ h).eq_or_lt with rfl|t
    exacts [(K _ m u).trans_eq Z.symm,v.trans_eq (J _ t).symm]
  refine ⟨O,fun _ _ v => J _ (v.trans (g.trans_lt l)),?_,?_⟩
  · intro z m
    rcases (L _ m).eq_or_lt with rfl|v
    exacts [Z.trans_lt l,(J _ v).trans_lt v]
  intro n x y e M
  have Y := L _ (M _ le_rfl).2
  have B (s) (m : s < n) := (e.shape.right _ _ m le_rfl).trans_le Y
  have X (s) (m : s < n) := J _ ((e.shape.le _ m.le).trans_lt (B _ m))
  have V (s) (m : s < n) := J _ (B _ m)
  rcases Y.eq_or_lt with Y|Y
  case inr =>
    refine e.congr ?_ ?_ <;> intro s m <;> rcases m.eq_or_lt with rfl|m
    exacts [(J _ ((e.shape.le _ le_rfl).trans_lt Y)).symm,(X _ m).symm,
      (J _ Y).symm,(V _ m).symm]
  have A := (congrArg f Y).trans Z
  have T : At n x y (f (x n)) r := by
    rcases ((e.shape.le _ le_rfl).trans_eq Y).eq_or_lt with h|h
    case inr =>
      rw [J _ h]
      exact e.weaken le_rfl (K _ (M _ le_rfl).1 h).le (l.le.trans_eq Y.symm)
        (fun s j => K _ (M _ j.le).2 (B _ j)) (.inr rfl)
    rw [h,Z]
    by_cases N : ∃ i < n, x i < y i
    · obtain ⟨i,j,m⟩ := N
      have low (s) (u : s < n) : y s < a :=
        lt_of_not_ge fun v => m.ne (D _ _ _ e h Y s u v _ j.le)
      exact shorten_terminal e (Nat.zero_lt_of_lt j) (Y.symm ▸ R)
        ((g.trans l.le).trans_eq h.symm) low g le_rfl (l.le.trans_eq Y.symm)
    have C' := image_shape e.shape O M
    have equality (s) (k : s ≤ n) : x s = y s :=
      k.eq_or_lt.elim (fun H => H ▸ h.trans Y.symm)
        (fun H => (e.shape.le _ H.le).eq_or_lt.resolve_right (fun v => N ⟨_,H,v⟩))
    refine (E.refl C'.left).congr ?_ ?_ <;> intro s k <;> rcases k.eq_or_lt with rfl|k
    exacts [((congrArg f h).trans Z).trans (by simp),
      (X _ k).trans (by simp [k.ne]),
      ((congrArg f h).trans Z).trans (by simp),
      ((X _ k).trans (equality _ k.le)).trans (by simp [k.ne])]
  refine E.congr T ?_ ?_ <;> intro s j <;> rcases j.eq_or_lt with rfl|j
  exacts [Function.update_self ..,(Function.update_of_ne j.ne _ _).trans (X _ j).symm,
    (Function.update_self ..).trans A.symm,(Function.update_of_ne j.ne _ _).trans (V _ j).symm]

theorem FlatRoof.motion (D : FlatRoof a b) (R : Reach a b) (g : o < d)
    (h : d ≤ a) (l : a < b)
    (L : ∀ z < b, ∃ r, z < r ∧ r < b ∧ AnyMotion (o) d r) : AnyMotion (o) d b := by
  classical
  by_contra N
  obtain ⟨F,H,T⟩ := nonmoving_test hreg g (h.trans_lt l) N
  let A := insert a (F.filter (· < b))
  have m := Finset.insert_nonempty a (F.filter (· < b))
  have w : A.max' m < b := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun z => z.trans_lt l) (fun s => (Finset.mem_filter.mp s).2)
  obtain ⟨r,j,k,V⟩ := L _ w
  have p := A.le_max' _ (Finset.mem_insert_self _ _)
  have U := D.down R H (fun z s v => (A.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨s,v⟩))).trans_lt j)
    (p.trans j.le) k
  have X := T _ (Finset.Subset.refl _) _ _ _ U
    (Function.update_of_ne ((g.trans_le h).trans l).ne _ _)
  rw [Function.update_self] at X
  exact X V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FlatRoof.motion

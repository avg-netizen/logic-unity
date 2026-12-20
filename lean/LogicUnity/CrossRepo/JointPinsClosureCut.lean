import LogicUnity.CrossRepo.JointPinsClosureMark

/-!
# Replacing a prefix at an arbitrary limit of least tops

If every mixed row below a bound fixes its low pairs, all high
suffixes can be given any low anchor. The response copies a special
anchor together with the finite test. Induction is on the original
test rows ending below the current roof. The new high values may
all land below the cut.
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


theorem enough_levels (G : LimitOfTops a) : NoCross a := by
  intro n x y e i j h
  obtain ⟨z,w,l,b,d,g⟩ := G _ h
  exact (le_of_not_gt fun k => b.not_gt (Level.above l e j k)).trans_lt (d.trans g)

include hreg in
theorem cofinal_levels (D : NoCross a) (l : ∀ z < a, ∃ w < a, z < w) :
    LimitOfTops a := by
  intro z h
  obtain ⟨v,u,d⟩ := l _ h
  have o' := (botElem_le hreg z).trans_lt d
  by_contra! c
  have g : Age (o) v a := (age_iff hreg o' u.le).mpr (by
    intro t L b
    by_contra! k
    obtain ⟨w,f,m⟩ := l t k
    exact (c t w L (d.le.trans b) m).not_gt f)
  exact (lt_irrefl a) (D _ _ _ g 1 le_rfl u)

theorem quiet_anchor (L : LimitOfTops a) (Q : Quiet a c)
    (e : E n x y) (v : y n ≤ c) : Anchor a n x y := by
  classical
  suffices main : ∀ b, ∀ n (x y : ℕ → Ω), E n x y → y n = b → b ≤ c →
      Anchor a n x y from main _ n _ _ e rfl v
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro n x y e eq v s sn hi _fixed w ws
    subst b
    refine unfold_E.mpr ⟨anchor_shape e.shape sn hi ws,?_⟩
    intro F low
    have eqn : s+(n-s) = n := by omega
    simp only [cons,eqn] at low
    let T := insert w (F.filter (· < a))
    have J : T.Nonempty := Finset.insert_nonempty _ _
    have t : T.max' J < a := (Finset.mem_insert.mp (T.max'_mem J)).elim
      (fun g => g.trans_lt ws) (fun i => (Finset.mem_filter.mp i).2)
    obtain ⟨u,z,H,j,k,d⟩ := L _ t
    have K (r) (i : r ∈ F) (h : r < a) : r ≤ u :=
      (T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,h⟩))).trans j
    have xmax : a ≤ x n := by
      rcases sn.eq_or_lt with rfl|g
      · exact hi
      exact hi.trans (e.shape.left _ _ g le_rfl).le
    have ymax := xmax.trans (e.shape.le _ le_rfl)
    obtain ⟨A,m,b,eA⟩ := Level.test H (z:=x 0) (x n)
    let B := insert z (F ∪ A)
    have p : F ⊆ B := fun r h => by simp [B,h]
    have q : A ⊆ B := fun r h => by simp [B,h]
    have Z : z ∈ B := Finset.mem_insert_self _ _
    obtain ⟨f,G⟩ := e.respond B (by
      intro r h
      simp only [B,Finset.mem_insert,Finset.mem_union] at h
      rcases h with rfl|h|h
      exacts [d.trans_le ymax,low _ h,((b _ h).trans_lt (k.trans d)).trans_le ymax])
    have V : PosCopy (x n) (x 0) B f := ⟨G.mono,G.fix,G.bound,G.keep⟩
    have lb := (eA B q f V).trans_lt (G.mono _ (q m) _ Z k)
    have high (r) (h : r ∈ F) (g : a ≤ r) := G.mono _ Z _ (p h) (d.trans_le g)
    have P := V.restrict p
    refine ⟨resetAt a f,reset_order P.mono K
      (fun _ j h => lb.trans (high _ j h)),?_,?_,?_,?_⟩
    · intro r _ h
      exact if_pos (lt_trans h ws)
    · rintro (_|i) j m
      · exact if_pos ws
      have u : s+i ≤ n := by omega
      have h : a ≤ x (s+i) := by
        rcases Nat.eq_zero_or_pos i with rfl|r'
        · exact hi
        exact hi.trans (e.shape.left s (s+i) (by omega) u).le
      exact (if_neg ((h.trans (e.shape.le _ u)).not_gt)).trans (G.pin _ u (p m))
    · intro r m
      simp only [cons,eqn]
      rcases lt_or_ge r a with h|h
      · exact (show resetAt a f r = r from if_pos h).trans_lt (h.trans_le xmax)
      exact (show resetAt a f r = f r from if_neg h.not_gt).trans_lt (P.bound _ m)
    intro m X Y R mem
    rcases lt_or_ge (Y m) a with h|h
    · exact all_low R h _
    have g := low _ (mem m le_rfl).2
    have fixed := Q _ _ _ R h (g.trans_le v)
    have X' : a ≤ X m := le_of_not_gt fun b => h.not_gt (enough_levels L _ _ _ R _ le_rfl b)
    refine keep_with_anchor R mem P.mono X' fixed (P.keep _ _ _ R mem) (f z)
      (fun _ m h => (K _ m h).trans_lt lb) (fun _ m h => (high _ m h).le) ?_
    intro i _ im eq large
    have A' := ih _ g m _ _ R rfl (g.le.trans v) i im (large _ le_rfl im) eq z d
    have W := G.keep _ _ _ A' (by
      rintro (_|j) b
      · exact ⟨Z,Z⟩
      have r := mem (i+j) (by omega)
      exact ⟨p r.1,p r.2⟩)
    refine W.congr ?_ ?_ <;> rintro (_|j) _ <;> rfl

theorem age_when_quiet (L : LimitOfTops a) (Q : Quiet a c) (H : Age d a b)
    (u : b ≤ c) (g : p < a) : Age p a b := by
  have t := quiet_anchor L Q H u 1 le_rfl le_rfl (by intro i r; interval_cases i; rfl) p g
  refine t.congr ?_ ?_ <;> intro i j <;> interval_cases i <;> rfl

theorem reach_when_quiet (L : LimitOfTops a) (Q : Quiet a c) (H : Age (o) a b)
    (u : b ≤ c) : Reach a b :=
  reach_of_ages hreg H.lo H.le fun _ g => age_when_quiet L Q H u g

theorem rigid_age (L : LimitOfTops a) (D : Rigid (o) a) (H : Age (o) a b) :
    Reach a b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    refine reach_when_quiet hreg L ?_ H le_rfl
    intro n x y e h g i j r
    have Z : Age (o) a (y n) := (age_iff hreg H.lo h).mpr
      (fun _ l u => g.le.trans (H.blocks l u))
    exact at_reached hreg D (ih _ g Z) e j (enough_levels L _ _ _ e _ j.le r)

theorem rigid_age_iff (L : LimitOfTops a) (D : Rigid (o) a) (h : o < a) :
    Reach a b ↔ Age (o) a b :=
  ⟨fun r => r.param h,rigid_age hreg L D⟩

theorem quiet_at_failure (gap : S < C) (L : LimitOfTops a)
    (h : leastFailParam hreg gap < a) :
    ∃ b p q, a ≤ b ∧ b < C ∧ p < q ∧ q < a ∧ Motion (o) b p q := by
  by_contra! g
  have Q : Quiet a C := by
    intro n x y e j k i m v
    refine (e.shape.le _ m.le).eq_or_lt.resolve_right ?_
    intro d
    exact g _ _ _ j k d (enough_levels L _ _ _ e _ m.le v)
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) m (e.shape.right _ _ m le_rfl) d)
  have v := le_stageOne_of_limitOfTops hreg L
  have z := quiet_anchor L Q (stageOne_E1_coreLimit_bot hreg)
    le_rfl 1 le_rfl v (by intro i j; interval_cases i; rfl) _ h
  exact leastFailParam_not_E1 hreg gap
    (z.congr (fun i j => by interval_cases i <;> rfl)
      (fun i j => by interval_cases i <;> rfl))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_anchor

#print axioms LogicUnity.CrossRepo.JointPinsClosure.rigid_age_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_at_failure

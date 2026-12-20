import LogicUnity.CrossRepo.JointPinsClosureSplitRestore

/-!
# Cuts certified by responses instead of separate lower tests

The restoration argument only needs the endpoint test and
fixed responses on marked rows. Such a cut always has another
one above it within two successor steps.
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



variable {i : ℕ} {r : Ω}

structure ProperCut (z d b t c : Ω) : Prop where
  low : d < b
  high : b ≤ t
  level : PrefixLevel d b
  still : ¬AnyMotion z d b
  hold : ∀ n (x y : ℕ → Ω), E n x y → b < y n → y n < c →
    ∀ i < n, d ≤ x i → x i ≤ b → Marked (Response n x y E E) (y n) d d →
      x i = y i ∧ FixThrough d n x y

variable {δ : Ω}

include hreg in
theorem TowerBoundary.fix_mark (U : TowerBoundary q d t δ)
    (e : E n x y) (v : y n < δ)
    (j : i < n) (g : d ≤ x i) (h : x i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (clear : ∀ z, d < z → z < x i → ¬Reach z (x i)) :
    FixThrough d n x y := by
  classical
  intro F low
  have b := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) h
  have R := (U.limit.reach hreg U.lt.le).2.lower (g.trans (e.shape.le _ j.le)) b
  obtain ⟨A,L,N⟩ := M
  let V := insert q (F.filter (· < d))
  have m : V.Nonempty := Finset.insert_nonempty _ _
  have l : V.max' m < d := (Finset.mem_insert.mp (V.max'_mem m)).elim
    (fun e => e.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r,w,z,_,T⟩ := U.limit.2 _ l
  let G := insert d (insert (y i) (F ∪ A))
  have D : d ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have u := e.shape.right _ _ j le_rfl
  obtain ⟨f,H,I⟩ := T.fixed _ _ _ e v _ j (z.le.trans (g.trans (e.shape.le _ j.le))) b G (by
    intro x s
    simp only [G,Finset.mem_insert,Finset.mem_union] at s
    rcases s with rfl|rfl|s|s
    exacts [(g.trans (e.shape.le _ j.le)).trans_lt u,u,low _ s,L _ s])
  have H' : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fd := N _ _ H (fun _ j => by simp [G,j])
  have X := H.pin _ j.le Y
  have W : Reach (f d) (f (y i)) := H.keep _ _ _ R (fun _ _ => ⟨D,Y⟩)
  rw [X] at W
  have s : f d = d := by
    rcases (g.trans (e.shape.le _ j.le)).eq_or_lt with t|t
    · exact ((congrArg f t).trans X).trans (le_antisymm
        ((e.shape.le _ j.le).trans_eq t.symm) g)
    exact (fd.eq_or_lt.resolve_right fun p =>
      clear _ p ((H.mono _ D _ Y t).trans_eq X) W).symm
  have Q := H'.restrict Z
  refine ⟨f,⟨Q.mono,Q.fix,fun _ m h => H.pin _ m (Z h),Q.bound,Q.keep⟩,?_⟩
  intro v i a
  rcases a.eq_or_lt with rfl|a
  · exact s
  exact I _ (Z i) ((V.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,a⟩))).trans w.le)

theorem ProperCut.strict (B : ProperCut (o) d b t δ) (U : RestartObstruction q d t δ) :
    b < t := by
  have D := U.moving
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n,x,y,e,l,v,i,j,g,z,k⟩ := D
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have m := (e.shape.le _ j.le).lt_of_ne k
  obtain ⟨s,_⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower g.le z)
  have w := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s
    (l.trans_le (e.shape.le _ le_rfl))
  exact (lt_of_not_ge fun r => k (B.hold _ _ _ e (B.high.trans_lt
    (l.trans_le (e.shape.le _ le_rfl))) v _ j g.le r w).1).trans (m.trans s)

theorem ProperCut.extend (B : ProperCut (o) d b t δ) (U : TowerBoundary q d t δ)
    (h : b < r) (k : r ≤ t) (N : ¬AnyMotion (o) d r)
    (L : ∀ z, b ≤ z → z ≤ r → PrefixLevel d z) :
    ProperCut (o) d r t δ := by
  refine ⟨B.low.trans h,k,L _ h.le le_rfl,N,?_⟩
  intro n x y e p v i j g z M
  rcases le_or_gt (x i) b with l|l
  · exact B.hold _ _ _ e (h.trans p) v _ j g l M
  have T := U.fix_mark hreg e v j g (z.trans k) M (by
    intro a d' a' R
    have W := L _ (le_max_left b a) (max_le h.le (a'.le.trans z))
    exact (max_lt l a').not_ge (W.blocks (R.param d') (le_max_right _ _)))
  have A := T.proper_age e j (B.low.trans l)
  exact ⟨le_antisymm (e.shape.le _ j.le) ((L _ l.le z).blocks A le_rfl),T⟩

theorem ProperCut.next (B : ProperCut (o) d b t δ) (U : RestartObstruction q d t δ) :
    ∃ r, b < r ∧ ProperCut (o) d r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  have h := le_of_not_gt (w.2 (B.strict hreg U))
  have L := B.level.next w
  have Z (z) (l : b ≤ z) (k : z ≤ p) : PrefixLevel d z := by
    rcases l.eq_or_lt with rfl|l
    exacts [B.level,le_antisymm k (le_of_not_gt (w.2 l)) ▸ L]
  by_cases M : AnyMotion (o) d p
  · obtain ⟨a,V⟩ := M
    obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder p
    have p' : p < t := by
      have D := U.moving
      unfold FixedBetween at D
      push Not at D
      obtain ⟨n,x,y,e,l,v,i,j,g,z,k⟩ := D
      have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
      have m := (e.shape.le _ j.le).lt_of_ne k
      obtain ⟨s',_⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
      have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
        ((U.limit.reach hreg U.lt.le).2.lower g.le z)
      have f := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s'
        (l.trans_le (e.shape.le _ le_rfl))
      exact (le_of_not_gt (w.2 (lt_of_not_ge fun r => k (B.hold _ _ _ e (B.high.trans_lt
        (l.trans_le (e.shape.le _ le_rfl))) v _ j g.le r f).1))).trans_lt (m.trans s')
    have r' := le_of_not_gt (s.2 p')
    have N : ¬AnyMotion (o) d r := by
      rintro ⟨a,H⟩
      exact V.1.ne (U.quiet_at hreg H r' _ _ _ (V.trim s).2 rfl 1
        (by decide) U.limit.1.le)
    refine ⟨_,w.lt.trans s.lt,B.extend hreg U.toTowerBoundary
      (w.lt.trans s.lt) r' N ?_⟩
    intro z l k
    rcases k.eq_or_lt with rfl|k
    exacts [L.next s,Z _ l (s.le_of_lt k)]
  exact ⟨_,w.lt,B.extend hreg U.toTowerBoundary w.lt h M Z⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperCut.next

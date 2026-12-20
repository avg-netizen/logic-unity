import LogicUnity.CrossRepo.JointPinsClosureCutCompress

/-!
# First missing lower bound with the whole common endpoint available

In contrast with a test restricted to its own roof, these
tests may use any coordinate up to the common endpoint.
The obstruction still forces a first failure, at a limit.
Every compression there can simultaneously preserve the
common endpoint and the entire open lower interval.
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

structure Missing (d a t : Ω) : Prop where
  lt : d < a
  bound : a < t
  fail : ¬RaisedTest d a t
  prior : ∀ z, d ≤ z → z < a → RaisedTest d z t

theorem RaisedTest.step (A : RaisedTest d a t) (w : a ⋖ b) (h : b ≤ t) :
    RaisedTest d b t := by
  classical
  obtain ⟨B,k,M⟩ := A
  refine ⟨insert a (insert b B),?_,?_⟩
  · intro x m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [w.le.trans h,h,k _ m]
  intro F Z u v f H D
  have z := M F (fun _ m => Z (by simp [m])) _ _ _ H D
  exact le_of_not_gt (w.2 (z.trans_lt (H.mono _ (Z (by simp)) _ (Z (by simp)) w.lt)))

theorem Missing.limit (A : Missing d a t) (h : r < a) :
    ∃ z, r < z ∧ z < a := by
  rcases lt_or_ge r d with l|l
  · exact ⟨d,l,A.lt⟩
  exact Classical.byContradiction fun N => A.fail
    ((A.prior _ l h).step ⟨h,fun _ u v => N ⟨_,u,v⟩⟩ A.bound.le)

theorem RestartObstruction.untested (U : RestartObstruction q d t S)
    (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    ¬RaisedTest d (x i) t := by
  obtain ⟨s,_⟩ := U.minimal.lower hreg U.base e h v j (U.limit.1.trans g) l u
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower g.le (l.le.trans u))
  have w := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s
    (h.trans_le (e.shape.le _ le_rfl))
  rintro ⟨B,m,K⟩
  obtain ⟨A,k,J⟩ := w
  refine l.ne (marked_finite e ?_ j.le (FiniteLayer.base _))
  refine ⟨A ∪ B,fun _ t => (Finset.mem_union.mp t).elim (k _)
    (fun p => (m _ p).trans_lt (h.trans_le (e.shape.le _ le_rfl))),?_⟩
  intro F f H Z
  exact K _ (fun _ m => Z (Finset.mem_union_right _ m)) _ (x 0) _
    ⟨H.mono,H.fix,H.bound,H.keep⟩ (J _ _ H (fun _ m => Z (Finset.mem_union_left _ m)))

theorem RestartObstruction.missing (U : RestartObstruction q d t S) : ∃ a, Missing d a t := by
  have D := U.moving
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n,x,y,e,h,v,i,j,g,z,k⟩ := D
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have l := (e.shape.le _ j.le).lt_of_ne k
  have f := U.untested hreg e h v j g l u
  obtain ⟨a,⟨b,N⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | d < z ∧ ¬RaisedTest d z t} ⟨_,g,f⟩
  refine ⟨a,b,(le_of_not_gt (K _ ⟨g,f⟩)).trans_lt (l.trans_le u),N,?_⟩
  intro r g k
  rcases g.eq_or_lt with rfl|g
  · exact (RaisedTest.self _).raise U.lt.le
  exact Classical.byContradiction fun m => K _ ⟨g,m⟩ k

theorem Missing.boundary (A : Missing d a t) (L : CutEnd d b t) : b ≤ a :=
  le_of_not_gt fun l => A.fail ((L.test A.lt.le l).raise L.bound.le)

theorem Missing.compress (A : Missing d a t) (U : RestartObstruction q d t S)
    (k : r < a) (F : Finset Ω) (low : ∀ z ∈ F, z ≤ t) :
    ∃ f, PosCopy S d F f ∧ d ≤ f d ∧ r < f a ∧ f a < a ∧
      f t = t ∧ Reach (f d) t := by
  classical
  have b' := max_lt A.lt k
  obtain ⟨b,g,l⟩ := A.limit b'
  have db := (le_max_left _ _).trans_lt g
  have rb := (le_max_right _ _).trans_lt g
  obtain ⟨B,m,K⟩ := A.prior _ db.le l
  obtain ⟨W,h,J⟩ := U.test hreg
  have N := A.fail
  unfold RaisedTest at N
  push Not at N
  let G := insert d (insert b (insert a (insert t (B ∪ (W ∪ F)))))
  have D : d ∈ G := by simp [G]
  have H : b ∈ G := by simp [G]
  have Y : a ∈ G := by simp [G]
  have P : t ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have M : ∀ z ∈ G, z ≤ t := by
    intro z j
    simp only [G,Finset.mem_insert,Finset.mem_union] at j
    rcases j with rfl|rfl|rfl|rfl|j|j|j
    exacts [U.lt.le,(l.trans A.bound).le,A.bound.le,le_rfl,m _ j,h _ j,low _ j]
  obtain ⟨G',I,u,v,f,T,y,x⟩ := N G M
  have f' := T.restrict I
  have fB := K G (fun _ h => by simp [G,h]) _ _ _ f' y
  have fA := rb.trans (fB.trans_lt (f'.mono _ H _ Y l))
  have dv := (f'.mono _ D _ Y A.lt).trans (x.trans A.bound)
  have R := (U.limit.reach hreg U.lt.le).2
  have Q : Reach (f d) (f t) := f'.keep _ _ _ R (fun _ _ => ⟨D,P⟩)
  have t' := le_antisymm (U.base.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower U.base.top.1 (U.limit.1.le.trans y) dv.le) Q))
    (J G (fun _ m => by simp [G,m]) _ _ _ f' y)
  rw [t'] at Q
  have z (s) (j : s ∈ G) : f s ≤ t := (M _ j).eq_or_lt.elim
    (fun k => ((congrArg f k).trans t').le) (fun k => ((f'.mono _ j _ P k).trans_eq t').le)
  have L : PosCopy S v G f :=
    ⟨f'.mono,f'.fix,fun _ j => (z _ j).trans_lt U.base.bound,f'.keep⟩
  have E (s) (j : s ∈ G) (u : d ≤ s) : d ≤ f s :=
    u.eq_or_lt.elim (fun t => y.trans_eq (congrArg f t))
      (fun t => y.trans (L.mono _ D _ j t).le)
  have V := U.limit.clip hreg U.lt.le U.base.bound L M z E (U.lt.trans U.base.bound).le
  refine ⟨resetAt d f,V.restrict Z,?_⟩
  simpa only [resetAt,if_neg (lt_irrefl d),if_neg A.lt.not_gt,if_neg U.lt.not_gt] using
    And.intro y ⟨fA,x,t',Q⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.missing
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Missing.compress

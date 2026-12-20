import LogicUnity.CrossRepo.JointPinsClosureEdgeCover

/-!
# A first failed interior test has a forced chain of four successors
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


variable {u w v : Ω} {P : Ω → Ω → Prop}

variable {i' j k l : Ω}

theorem ProperBand.edge_below (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d u) (h : u ≤ c)
    (V : AnyMotion (o) d r) (m : r < u)
    (D : Motion a l i' j) (g : l < k) (z : k ≤ r) (A : Age a l k) : False := by
  classical
  have y := D.1.trans (D.hi.trans (g.trans_le z))
  let F : Finset Ω := {a,l,k,r}
  obtain ⟨R,f,T,_,D',_,H,_,_,Q,_,_⟩ := B.reflect_action hreg U K M N h V m
    (D.lo.trans y) D (.inl y.le) ((g.trans_le z).le.trans m.le) F (by
      intro t i
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with rfl|rfl|rfl|rfl
      exacts [(D.lo.trans (y.trans m)).le,(g.trans_le z).le.trans m.le,z.trans m.le,m.le])
  have X : l ∈ F := by simp [F]
  have Y : k ∈ F := by simp [F]
  have W := z.eq_or_lt.elim (fun e => (congrArg f e).trans_lt H)
    (fun e => (Q.mono _ Y _ (by simp [F]) e).trans H)
  exact T _ _ _ _ D' (Q.mono _ X _ Y g) W (A.map Q (by simp [F]) X Y)

theorem ProperBand.edge_exception (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (v : u ≤ c) (e : u ⋖ w)
    (D : Motion a l i' j) (g : l < k) (z : k < w) (A : Age a l k) :
    j ⋖ l ∧ l ⋖ k ∧ k ⋖ u ∧ PrefixLevel a k ∧
      ∃ s, b ≤ s ∧ s < l ∧ AnyMotion (o) d s ∧ Age a s k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have T := B.edge_before_mover hreg U K M L N R v e
  have h := (e.le_of_lt z).lt_of_ne (fun e' =>
    B.edge_no_age hreg U K M L N R v (g.trans_eq e') (e' ▸ A))
  have k' := h.le.trans v
  have J : ¬AnyMotion (o) d k :=
    fun W => B.edge_no_age hreg U K M L N W k' g A
  have F : PrefixLevel a k := by
    obtain ⟨k',p'⟩ := exists_covBy_of_noMaxOrder k
    apply (prefix_level_iff (A.lo.trans g) p').mpr
    exact fun V => T _ _ _ _ _ D g p'.lt ((le_of_not_gt (p'.2 h)).trans_lt e.lt) (E.comp A V)
  have lt := g.trans h
  obtain ⟨s,W,G⟩ := (B.edge_cover hreg U K M L N R v A.lo.le lt).resolve_left
    (fun P => g.not_ge (P.blocks A le_rfl))
  have E : Age a s k := E.comp G A
  have s' := G.le.lt_of_ne (by
    rintro rfl
    obtain ⟨_,W⟩ := W
    exact D.1.ne (U.quiet_at hreg W (g.le.trans (k'.trans B.high))
      _ _ _ D.2 rfl 1 (by decide) (U.limit.1.trans (M.1.trans D.lo)).le))
  have t' := le_of_not_gt fun q =>
    (s'.trans g).not_ge (((L.all _ q).resolve_left G.lo.not_gt).level.blocks E le_rfl)
  obtain ⟨s',y,H,X,Y,V⟩ := B.edge_following hreg U K M L N R v W t' E F h
  have C' := H.resolve_right fun P => J P.2
  subst s'
  have Z := Y.eq_or_lt.resolve_right fun r' =>
    B.edge_below hreg U K M R v V r' D g X.le A
  exact ⟨T.immediate hreg D (D.hi.trans (g.trans z)),
    ⟨g,fun _ a b => T _ _ _ _ _ D a b z A⟩,Z ▸ X,F,s,t',‹s < l›,W,E⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_exception

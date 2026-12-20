import LogicUnity.CrossRepo.JointPinsClosureTowerBoundary

/-!
# Nested motion with a variable upper bound

A failure of the fixing condition already supplies a point strictly
between the maximum and the bound. This is enough to perform the
level argument and to move at the maximum itself.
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


variable {r δ : Ω} {i : ℕ}

theorem room_of_move (D : ¬FixedBetween q t δ) (l : a ≤ t) (w : a ⋖ b) :
    b < δ := by
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n,x,y,e,k,h,_⟩ := D
  exact (le_of_not_gt (w.2 (l.trans_lt k))).trans_lt
    ((e.shape.le _ le_rfl).trans_lt h)

include hreg in
theorem RestartRegion.local_level (T : RestartRegion q r t δ)
    (D : ¬FixedBetween q t δ) : PrefixLevel q t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder t
  obtain ⟨_,_,J⟩ := T.out
  exact (prefix_level_iff T.lt w).mpr fun e =>
    (lt_irrefl q) ((J _ _ _ e (room_of_move D le_rfl w)
      T.lt le_rfl w.lt).2.1 0 (by decide))

include hreg in
theorem RestartRegion.local_child (T : RestartRegion q r t δ) (D : ¬FixedBetween q t δ) : ∃ d a, RestartChild q r d a t δ ∧ Mixed d a δ := by
  classical
  let W := {z | r < z ∧ PrefixLevel q z ∧ ¬FixedBetween q z δ}
  have top : t ∈ W := ⟨T.upper,T.local_level hreg D,D⟩
  obtain ⟨a,⟨s,L,B⟩,J⟩ := (@wellFounded_lt Ω _ _).has_min W ⟨_,top⟩
  have k := le_of_not_gt (J _ top)
  obtain ⟨d,N,K⟩ := T.at_level hreg s L k B (by
    intro r g l v
    exact Classical.byContradiction fun h => J _ ⟨g,v,h⟩ l)
  exact ⟨d,a,N,N.child hreg,K⟩

include hreg in
theorem MinimalMixed.local_restart (K : MinimalMixed t δ)
    (T : RestartRegion q r t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, RestartChild q r d t t δ ∧ Region d t δ ∧ d < x i := by
  have M : ¬FixedBetween q t δ := fun D =>
    l.ne (D _ _ _ e h v _ j g (l.le.trans u))
  obtain ⟨d,a,N,Y⟩ := T.local_child hreg M
  have eq := N.sub.eq_or_lt.resolve_right fun s => K _ s d Y
  subst a
  refine ⟨d,N,Y.1,?_⟩
  rcases lt_trichotomy (x i) d with z|z|z
  · obtain ⟨a,k,_,m,_,D⟩ := N.net _ z
    exact (l.ne (D _ _ _ e ((m.trans N.high).trans h) v _ j g k)).elim
  · exact (l.ne (z.trans ((N.fixed_iff hreg e v j).mp z).symm)).elim
  exact z

include hreg in
theorem MinimalMixed.local_copy (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t)
    (F : Finset Ω) (low : ∀ z ∈ F, z ≤ t) :
    ∃ f, PosCopy (x n) q F f ∧ f q = q ∧ f (y i) = x i ∧ f t = t ∧
      ∀ z ∈ F, z < t → f z < t := by
  classical
  obtain ⟨d,N,J,b⟩ := K.local_restart hreg T.restart e h v j g l u
  have A : Age q (y i) t := JointPinsLaneThresholds.E1_of_reach N.low (b.trans l).le u J.top.1
  have U := T.restart.local_level hreg (fun R => l.ne (R _ _ _ e h v i j g (l.le.trans u)))
  obtain ⟨W,m,D⟩ := T.restart.local_level hreg (fun R => l.ne (R _ _ _ e h v i j g (l.le.trans u)))
  let B := insert q (insert (y i) (insert t (W ∪ F)))
  have Q : q ∈ B := by simp [B]
  have Y : y i ∈ B := by simp [B]
  have Z : t ∈ B := by simp [B]
  have I : F ⊆ B := fun _ j => by simp [B,j]
  have L := h.trans_le (e.shape.le _ le_rfl)
  obtain ⟨f,H,V⟩ := T.fixed _ _ _ e v i j (g.trans l).le u B (by
    intro z m'
    simp only [B,Finset.mem_insert,Finset.mem_union] at m'
    rcases m' with rfl|rfl|rfl|m'|m'
    exacts [T.lt.trans L,u.trans_lt L,L,(m _ m').trans_lt L,(low _ m').trans_lt L])
  have P : PosCopy (x n) q B f := ⟨H.mono,fun _ m j => V _ m j.le,H.bound,H.keep⟩
  have R := A.map P Q Y Z
  have fq := V _ Q le_rfl
  have fy := H.pin _ j.le Y
  rw [fq,fy] at R
  have ft := le_antisymm (U.blocks R (l.le.trans u))
    (D _ (fun _ h => by simp [B,h]) _ _ _ P V)
  exact ⟨f,P.restrict I,fq,fy,ft,fun _ m h => (P.mono _ (I m) _ Z h).trans_eq ft⟩

include hreg in
theorem MinimalMixed.local_lower (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    y i < t ∧ Motion q t (x i) (y i) := by
  classical
  let F := ({q,x i,y i,t} : Finset Ω)
  have Q : q ∈ F := by simp [F]
  have X : x i ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  have Z : t ∈ F := by simp [F]
  obtain ⟨f,G,fq,fy,ft,_⟩ := K.local_copy hreg T e h v j g l u F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|m
    exacts [T.lt.le,l.le.trans u,u,m.le])
  have L := u.lt_of_ne fun d => l.ne (fy.symm.trans ((congrArg f d).trans (ft.trans d.symm)))
  have R : Motion q t (x i) (y i) := by
    refine ⟨l,unfold_E.mpr ⟨trip_shape g l.le L,?_⟩⟩
    intro A b
    obtain ⟨k,H,xq,xy,_,D⟩ := K.local_copy hreg T e h v j g l u A
      (fun _ m => (show _ < t from b _ m).le)
    refine ⟨k,H.mono,H.fix,?_,fun _ m => D _ m (b _ m),H.keep⟩
    intro i j m
    interval_cases i
    exacts [xq,xy,(lt_irrefl t (b _ m)).elim]
  exact ⟨L,R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.local_restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.local_lower

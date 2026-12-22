import LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalImageMotion

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalPairTransport
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitRowsOnlyInteriorTop
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a β b c d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- A cofinal family of genuine pairs, with reach on both
sides, yields the literal pair at the two limits. The
right limit is only the maximum of its test, so transport
there is a real equivalence on every supported row. -/
theorem cofinal_pinned_pairs_supply_limit_pair
    (Nz : o < a) (AB : a < β) (K : β ⋖ c)
    (Pairs : ∀ v < a, ∀ z < β, ∃ u w k, v < u ∧ u < a ∧ z < w ∧ w < β ∧
      DirectPin u w k ∧ Reach u a ∧ Reach w β) :
    DirectPin a β c := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j I J
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact AB.trans K.lt
  · intro i j I J
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact K.lt
  · intro i I
    interval_cases i
    exacts [AB.le,le_rfl]
  intro F FL
  let A := insert (o) (F.filter (· < a))
  let B := insert a (F.filter (· < β))
  have AN := Finset.insert_nonempty (o) (F.filter (· < a))
  have BN := Finset.insert_nonempty a (F.filter (· < β))
  have A' : A.max' AN < a := (Finset.mem_insert.mp (A.max'_mem AN)).elim
    (fun E => E.trans_lt Nz) (fun m => (Finset.mem_filter.mp m).2)
  have B' : B.max' BN < β := (Finset.mem_insert.mp (B.max'_mem BN)).elim
    (fun E => E.trans_lt AB) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨u,w,k,AU,UA,BW,WB,Pin,Ru,Rw⟩ := Pairs _ A' _ B'
  have SL (z) (m : z ∈ F) := K.le_of_lt (FL _ m)
  have Small (z) (m : z ∈ F) (Z : z < β) : z < w :=
    (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,Z⟩))).trans_lt BW
  let g := Function.update id β w
  have GW : g β = w := Function.update_self ..
  have Gfix (z) (Z : z < β) : g z = z := Function.update_of_ne Z.ne _ _
  have Ord : OrderOn F g := by
    intro z m s h L
    have Z := L.trans_le (SL _ h)
    rcases (SL _ h).eq_or_lt with rfl|S
    · exact (Gfix _ Z).trans_lt ((Small _ m Z).trans_eq GW.symm)
    exact (Gfix _ Z).trans_lt (L.trans_eq (Gfix _ S).symm)
  let G := insert w (F.image g)
  have IG (z) (m : z ∈ F) : g z ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)
  have Wk := (Pin.shape.right 0 1 (by decide) (by decide))
  obtain ⟨f,R⟩ := E.respond Pin G (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Wk
    obtain ⟨s,mem,rfl⟩ := Finset.mem_image.mp m
    rcases (SL _ mem).eq_or_lt with rfl|L
    · exact GW.trans_lt Wk
    exact (Gfix _ L).trans_lt ((Small _ mem L).trans Wk))
  let m := f ∘ g
  have MW : m β = u := (congrArg f GW).trans (R.pin 0 (by decide) (Finset.mem_insert_self _ _))
  have Ord' : OrderOn F m := fun _ Z _ W H =>
    R.mono _ (IG _ Z) _ (IG _ W) (Ord _ Z _ W H)
  let h := Function.update m β a
  refine ⟨h,Ord'.top SL (MW.le.trans UA.le),?_,?_,?_,?_⟩
  · intro z mem Z
    have ZU := (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem,Z⟩))).trans_lt AU
    have T := Gfix _ (Z.trans AB)
    exact (Function.update_of_ne (Z.trans AB).ne _ _).trans
      ((congrArg f T).trans (R.fix _ (T ▸ IG _ mem) ZU))
  · intro z J mem
    interval_cases z
    · exact Function.update_self ..
    · exact (lt_irrefl _ (FL _ mem)).elim
  · intro z mem
    rcases (SL _ mem).eq_or_lt with rfl|Z
    · exact (show h z = a from Function.update_self ..).trans_lt (AB.trans K.lt)
    have L := (R.mono _ (IG _ mem) _ (Finset.mem_insert_self _ _)
      ((Gfix _ Z).trans_lt (Small _ mem Z))).trans_eq (R.pin 0 (by decide) (Finset.mem_insert_self _ _))
    exact (show h z = m z from Function.update_of_ne Z.ne _ _).trans_lt (L.trans (UA.trans (AB.trans K.lt)))
  intro n x y e On
  have E₀ : E n (g ∘ x) (g ∘ y) := by
    apply (top_iff Ord SL On (GW.symm ▸ Rw)).mp
    have Id : Function.update g β β = id := by
      rw [show g = Function.update id β w from rfl,Function.update_idem]
      exact Function.update_eq_self ..
    rw [Id]
    exact e
  have E₁ : E n (m ∘ x) (m ∘ y) :=
    R.keep _ _ _ E₀ (fun _ m => ⟨IG _ (On _ m).1,IG _ (On _ m).2⟩)
  exact (top_iff Ord' SL On (MW.symm ▸ Ru)).mpr E₁

include hreg in
/-- The genuinely cofinal terminal-image branch carries the
actual outgoing pin to its image limit, not just a collection
of shorter positive copies. -/
theorem cofinal_terminal_images_supply_literal_pair
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a < w) (WL : w ≤ l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Origins : ∀ z < a, ∃ u, z < u ∧ PinnedFrom d u a)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (AB : a < β) (BL : β ≤ l) (K : β ⋖ c) (KL : k ≤ l)
    (P : DirectPin a w k) (Rw : Reach w l)
    (Images : ∀ z < β, UniformImage a w n x y (fun u => z < u ∧ u < β)) :
    DirectPin a β c := by
  classical
  have da := M.choose_spec.1
  obtain ⟨T,TL,TT⟩ := lowering_cofinal_root_fixes_horizon_from_rows hreg U M Q Top Lt Rows e V s R Yt
    L AW.le WL Md Wm Marks
  apply cofinal_pinned_pairs_supply_limit_pair hreg ((botElem_le hreg _).trans_lt da) AB K
  intro v V z Z
  obtain ⟨u,VU,Pin⟩ := Origins _ V
  obtain ⟨G,GL',GT⟩ := Marks _ Pin
  let F := {u,a,w,k,l} ∪ (G ∪ T)
  have FL (v) (m : v ∈ F) : v < y n := by
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [Pin.lt.trans (AW.trans (WL.trans_lt L)),AW.trans (WL.trans_lt L),WL.trans_lt L,
      KL.trans_lt L,L,GL' _ m,TL _ m]
  obtain ⟨F',f,Resp,I,FA,⟨ZB,BB⟩,Small⟩ := Images _ Z F FL
  have Pos : PosCopy (x n) (x 0) F' f := ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩
  have Fa := Small a (by simp [F]) AW
  have Ll := TT _ _ Resp (fun _ m => I (by simp [F,m])) Fa
  have Fu := GT _ _ Resp (fun _ m => I (by simp [F,m]))
  have VF := (VU.trans_le Fu).trans (Pos.mono _ (I (by simp [F])) _ (I (by simp [F])) Pin.lt)
  have Mapped := P.map Pos (I (by simp [F])) (I (by simp [F])) (I (by simp [F]))
  have Rimg : Reach (f w) (f l) := Pos.keep _ _ _ Rw
    (fun _ _ => ⟨I (by simp [F]),I (by simp [F])⟩)
  have RB : Reach (f w) l := Ll ▸ Rimg
  exact ⟨f a,f w,f k,VF,Fa,ZB,BB,Mapped,Mapped.reach.lower Fa.le FA,RB.lower BB.le BL⟩

#print axioms cofinal_pinned_pairs_supply_limit_pair
#print axioms cofinal_terminal_images_supply_literal_pair
end LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalPairTransport

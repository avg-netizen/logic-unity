import LogicUnity.CrossRepo.JointPinsClosureClearSupply
import LogicUnity.CrossRepo.JointPinsClosureSourceAnchor

/-!
# ClearLimits-free origin rigidity, rising-origin stamps, and window marker/anchor reductions

Advances Controls 2 & 3 (`SourceMarkers` and `StrongAnchors`) of the E stage-gap
window controls without assuming `ClearLimits` or `PinInitial`, building solely on
existing `CrossRepo/JointPinsClosure*` modules:

1. **Direct pin composition & bounded origins:** `direct_pin_trans`, `pinned_trans`,
   `OriginSet`, `BoundedOrigins`, `FiniteOrigins`, and `finiteOrigins_of_bounded`.
2. **Pigeonhole origin rigidity (replacing `TwinGuard.fixed_bottom` without
   `ClearLimits` or `GuardTail.no_cross`):** `fixed_origins_of_fixed_target` and
   `fixed_bottom_and_origins_of_finite` prove that at any point `b` with finitely many
   proper origins, a finite test ensures `f b = b ∧ d ≤ f d` forces `f d = d` and
   `f x = x` for every proper origin `x` of `b`.
3. **`ClearLimits`-free rising-origin stamps and marker lifting (replacing
   `RelativeStamp.rise` and `RelativeStamp.mark`):** `RelativeStamp.rise_of_bounded_origins`,
   `RelativeStamp.mark_of_bounded_origins`, and `PinStamp.rise_of_bounded_origins`
   eliminate the rising-origin (`b < f b`) barrier under `BoundedOrigins d v` alone.
4. **`ClearLimits`-free `SourceMarkers` and `StrongAnchors` reductions:**
   `source_markers_of_relative_stamps`, `spine_pinned_of_pin_stamp`,
   `plain_cofinal_anchor`, and `strong_anchors_of_pin_stamps` discharge all plain
   cofinal limits, all non-cofinal plain children, and the rising-origin step at every
   pinned point without `ClearLimits`.
-/

namespace LogicUnity.CrossRepo.JointPinsOriginRigidity

open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d j k l p q r t u v w δ : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}

/-! ## Part 1: Direct pin composition, origin sets, and local bounded origins -/

/-- Composition of direct pins using arbitrary finite positive responses. -/
theorem direct_pin_trans (A : DirectPin a b u) (B : DirectPin b v k) (K : v ⋖ k)
    (aB : a < b) (bV : b < v) : DirectPin a v k := by
  classical
  have bU := A.shape.right 0 1 (by decide) le_rfl
  have av := aB.trans bV
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact av.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [av.le, le_rfl]
  intro F LF
  let G := insert v F
  have FG : F ⊆ G := Finset.subset_insert _ _
  have VG : v ∈ G := Finset.mem_insert_self _ _
  have GK (z) (m : z ∈ G) : z < k :=
    (Finset.mem_insert.mp m).elim (fun e => e.trans_lt K.lt) (LF _)
  obtain ⟨f, P⟩ := B.respond G GK
  have fv : f v = b := P.pin 0 (by decide) VG
  have GB (z) (m : z ∈ G) : f z ≤ b := (K.le_of_lt (GK _ m)).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans_eq fv) (fun e => (P.mono _ m _ VG e).le.trans_eq fv)
  let I := G.image f
  have I0 (z) (m : z ∈ G) : f z ∈ I := Finset.mem_image_of_mem _ m
  obtain ⟨g, Q⟩ := A.respond I (fun z m => by
    obtain ⟨x, h, rfl⟩ := Finset.mem_image.mp m
    exact (GB _ h).trans_lt bU)
  have bi : b ∈ I := fv ▸ I0 _ VG
  have gb : g b = a := Q.pin 0 (by decide) bi
  refine ⟨g ∘ f, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ m _ n h => Q.mono _ (I0 _ (FG m)) _ (I0 _ (FG n)) (P.mono _ (FG m) _ (FG n) h)
  · intro z m L
    have X := P.fix _ (FG m) (L.trans aB)
    exact (congrArg g X).trans (Q.fix _ (X ▸ I0 _ (FG m)) L)
  · intro i r m
    interval_cases i
    · exact (congrArg g fv).trans gb
    exact (lt_irrefl k (LF _ m)).elim
  · intro z m
    have B' := (GB _ (FG m)).eq_or_lt.elim
      (fun e => (congrArg g e).le.trans_eq gb)
      (fun e => (Q.mono _ (I0 _ (FG m)) _ bi e).le.trans_eq gb)
    exact B'.trans_lt (av.trans K.lt)
  intro n x y e m
  exact Q.keep _ _ _ (P.keep _ _ _ e (fun _ i => ⟨FG (m _ i).1, FG (m _ i).2⟩))
    (fun _ i => ⟨I0 _ (FG (m _ i).1), I0 _ (FG (m _ i).2)⟩)

include hreg in
theorem pinned_trans (A : PinnedFrom d a b) (B : PinnedFrom d b v) :
    PinnedFrom d a v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder v
  have D := B.pin.choose_spec.pull (reach_refl _) B.lt K
  exact ⟨A.low, A.lt.trans B.lt, _, direct_pin_trans A.pin.choose_spec D K A.lt B.lt⟩

/-- A finite set of proper pin origins of `v` above `d`. -/
def OriginSet (d v : Ω) (S : Finset Ω) : Prop :=
  ∀ x ∈ S, PinnedFrom d x v

/-- Uniform local bound on the number of simultaneous proper origins below `l`. -/
def BoundedOrigins (d l : Ω) : Prop :=
  ∃ n : ℕ, ∀ w ≤ l, ∀ S : Finset Ω, OriginSet d w S → S.card < n

/-- Exact finite set of all proper origins of `v` above `d`. -/
def FiniteOrigins (d v : Ω) : Prop :=
  ∃ S : Finset Ω, ∀ x, PinnedFrom d x v ↔ x ∈ S

theorem BoundedOrigins.lower (H : BoundedOrigins d l) (L : u ≤ l) : BoundedOrigins d u := by
  obtain ⟨n, hn⟩ := H
  exact ⟨n, fun w hw S hS => hn w (hw.trans L) S hS⟩

theorem finiteOrigins_of_bounded (H : BoundedOrigins d l) (W : v ≤ l) : FiniteOrigins d v := by
  classical
  obtain ⟨n, hn⟩ := H
  have hfin : {x : Ω | PinnedFrom d x v}.Finite := by
    by_contra hinf
    obtain ⟨S, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have hO : OriginSet d v S := fun x hx => hsub hx
    exact (lt_irrefl n) (hcard ▸ hn v W S hO)
  exact ⟨hfin.toFinset, fun x => hfin.mem_toFinset.symm⟩

/-! ## Part 2: Pigeonhole origin rigidity without `ClearLimits` or `GuardTail` -/

/-- Any strictly monotone self-map on a finite linear order is the identity. -/
theorem strictMono_finset_self_eq (S : Finset Ω) (O : OrderOn S f)
    (H : ∀ x ∈ S, f x ∈ S) : ∀ x ∈ S, f x = x := by
  classical
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact ((O a ha b hb h).ne hab).elim
    · rfl
    · exact ((O b hb a ha h).ne hab.symm).elim
  have hsub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact H x hx
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have heq : S.image f = S := Finset.eq_of_subset_of_card_le hsub hcard.ge
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    have hx' : x ∈ S.image f := heq.symm ▸ hx
    obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hx'
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · exact (hlt.ne ((ih y hlt hy).symm.trans hfy)).elim
    · exact hfy
    · have hfx : f x < x := (O x hx y hy hgt).trans_eq hfy
      have hffx : f (f x) = f x := ih (f x) hfx (H x hx)
      exact ((O (f x) (H x hx) x hx hfx).ne hffx).elim

/-- **Pigeonhole origin rigidity (general):** at any `v ≥ d` with finitely many proper origins
and `v ⋖ k`, a single finite support ensures that any positive copy fixing `v` with `d ≤ f d`
fixes every proper origin of `v` (no `ClearLimits` or `GuardTail` required). -/
theorem fixed_origins_of_fixed_target (Fin : FiniteOrigins d v) (dv : d ≤ v) (K : v ⋖ k) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧
      ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f → d ≤ f d → f v = v →
        ∀ x, PinnedFrom d x v → f x = x := by
  classical
  obtain ⟨S, hS⟩ := Fin
  let A := {d, v, k} ∪ S
  refine ⟨A, ?_, ?_⟩
  · intro z hz
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz
    exacts [dv.trans K.le, K.le, le_rfl, ((hS z).mpr hz).lt.le.trans K.le]
  intro F s a f I P hd hv
  have dF : d ∈ F := I (by simp [A])
  have vF : v ∈ F := I (by simp [A])
  have kF : k ∈ F := I (by simp [A])
  have Ssub : S ⊆ F := fun z hz => I (Finset.mem_union_right _ hz)
  have himg : ∀ x ∈ S, f x ∈ S := by
    intro x hx
    have Px : PinnedFrom d x v := (hS x).mpr hx
    have xF : x ∈ F := Ssub hx
    have Dx : DirectPin x v k := Px.pin.choose_spec.pull (reach_refl _) Px.lt K
    have Dfx : DirectPin (f x) v (f k) := hv ▸ Dx.map P xF vF kF
    have hfx_lt : f x < v := hv ▸ P.mono x xF v vF Px.lt
    have hdfx : d < f x := hd.trans_lt (P.mono d dF x xF Px.low)
    exact (hS (f x)).mp ⟨hdfx, hfx_lt, _, Dfx⟩
  have hfix := strictMono_finset_self_eq S
    (fun x hx y hy hlt => P.mono x (Ssub hx) y (Ssub hy) hlt) himg
  intro x hx
  exact hfix x ((hS x).mp hx)

include hreg in
/-- **Pigeonhole bottom-and-origins rigidity (replacing `TwinGuard.fixed_bottom` without
`ClearLimits` or `GuardTail.no_cross`):** at any active point `b` with finitely many proper
origins and `b ⋖ k ≤ t`, a single finite support ensures that any positive copy fixing `b`
with `d ≤ f d` forces both `f d = d` and `f x = x` for every proper origin `x` of `b`. -/
theorem fixed_bottom_and_origins_of_finite (U : QuietObstruction q d t δ)
    (Fin : FiniteOrigins d b) (M : AnyMotion (o) d b) (K : b ⋖ k) (B : k ≤ t) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧
      ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f → d ≤ f d → f b = b →
        f d = d ∧ ∀ x, PinnedFrom d x b → f x = x := by
  classical
  obtain ⟨S, hS⟩ := Fin
  have db : d < b := M.choose_spec.1
  let A := {d, b, k} ∪ S
  refine ⟨A, ?_, ?_⟩
  · intro z hz
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz
    exacts [db.le.trans K.le, K.le, le_rfl, ((hS z).mpr hz).lt.le.trans K.le]
  intro F s a f I P hd hb
  have dF : d ∈ F := I (by simp [A])
  have bF : b ∈ F := I (by simp [A])
  have kF : k ∈ F := I (by simp [A])
  have Ssub : S ⊆ F := fun z hz => I (Finset.mem_union_right _ hz)
  have himg : ∀ x ∈ S, f x ∈ S := by
    intro x hx
    have Px : PinnedFrom d x b := (hS x).mpr hx
    have xF : x ∈ F := Ssub hx
    have Dx : DirectPin x b k := Px.pin.choose_spec.pull (reach_refl _) Px.lt K
    have Dfx : DirectPin (f x) b (f k) := hb ▸ Dx.map P xF bF kF
    have hfx_lt : f x < b := hb ▸ P.mono x xF b bF Px.lt
    have hdfx : d < f x := hd.trans_lt (P.mono d dF x xF Px.low)
    exact (hS (f x)).mp ⟨hdfx, hfx_lt, _, Dfx⟩
  have hfd : f d = d := by
    rcases hd.eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have Md : DirectPin d b k := QuietObstruction.direct hreg U (M.choose_spec.trim K) B
      have Dfd : DirectPin (f d) b (f k) := hb ▸ Md.map P dF bF kF
      have hfd_lt : f d < b := hb ▸ P.mono d dF b bF db
      have hfdS : f d ∈ S := (hS (f d)).mp ⟨h, hfd_lt, _, Dfd⟩
      have hdNotS : d ∉ S := fun hdS => (lt_irrefl d) ((hS d).mpr hdS).low
      let S' := insert d S
      have S'sub : S' ⊆ F := Finset.insert_subset_iff.mpr ⟨dF, Ssub⟩
      have hinj : Set.InjOn f S' := by
        intro x hx y hy hxy
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact ((P.mono x (S'sub hx) y (S'sub hy) hlt).ne hxy).elim
        · rfl
        · exact ((P.mono y (S'sub hy) x (S'sub hx) hgt).ne hxy.symm).elim
      have himg' : S'.image f ⊆ S := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hfdS
        · exact himg x hxS
      have hcard : S.card + 1 ≤ S.card := by
        calc
          S.card + 1 = S'.card := (Finset.card_insert_of_notMem hdNotS).symm
          _ = (S'.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ S.card := Finset.card_le_card himg'
      omega
  have hfix := strictMono_finset_self_eq S
    (fun x hx y hy hlt => P.mono x (Ssub hx) y (Ssub hy) hlt) himg
  exact ⟨hfd, fun x hx => hfix x ((hS x).mp hx)⟩

/-! ## Part 3: `ClearLimits`-free rising-origin stamps and marker lifting -/

include hreg in
/-- **Rising-origin stamp without `ClearLimits`:** replaces `JointPinsClosureClearMark.RelativeStamp.rise`
using only `BoundedOrigins d v`. If a rising copy (`b < f b`) could compress `v` below itself while
still reaching `v`, iterating the failed finite test builds arbitrarily large simultaneous origin
sets below `v`, contradicting `BoundedOrigins d v`. -/
theorem RelativeStamp.rise_of_bounded_origins (Z : RelativeStamp b p v l) (L' : k ≤ l)
    (P : PinnedFrom d b v) (K : v ⋖ k) (BO : BoundedOrigins d v) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧ ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f →
      b ≤ f b → p ≤ f p → ∀ w, Reach (f b) w → v ≤ w → v ≤ f v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra Fail
  obtain ⟨A₀, AL, AT⟩ := Z
  have hchain : ∀ m : ℕ, ∃ w ≤ v, ∃ S : Finset Ω,
      b ∈ S ∧ S.card = m + 1 ∧ ∀ x ∈ S, b ≤ x ∧ PinnedFrom d x w := by
    intro m
    induction m with
    | zero =>
      refine ⟨v, le_rfl, {b}, Finset.mem_singleton_self b, Finset.card_singleton b, ?_⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨le_rfl, P⟩
    | succ m ih =>
      obtain ⟨w, hwv, S, hbS, hcard, hS⟩ := ih
      obtain ⟨kw, Kkw, hkw_le⟩ : ∃ kw, w ⋖ kw ∧ kw ≤ l := by
        rcases hwv.eq_or_lt with rfl | hlt
        · exact ⟨k, K, L'⟩
        · obtain ⟨kw, Kkw⟩ := exists_covBy_of_noMaxOrder w
          exact ⟨kw, Kkw, (le_of_not_gt (Kkw.2 hlt)).trans (K.le.trans L')⟩
      let G := ({b, v, k, w, kw} ∪ S) ∪ A₀
      have hGL : ∀ z ∈ G, z ≤ l := by
        intro z hz
        simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ((rfl | rfl | rfl | rfl | rfl) | hzS) | hzA
        exacts [P.lt.le.trans (K.le.trans L'), K.le.trans L', L',
          hwv.trans (K.le.trans L'), hkw_le,
          (hS z hzS).2.lt.le.trans (hwv.trans (K.le.trans L')), AL z hzA]
      have hnot : ¬ ∀ ⦃F s a f⦄, G ⊆ F → PosCopy s a F f →
          b ≤ f b → p ≤ f p → ∀ u, Reach (f b) u → v ≤ u → v ≤ f v :=
        fun H => Fail ⟨G, hGL, H⟩
      push Not at hnot
      obtain ⟨F, s, a, f, IG, P', hfb, hfp, u, hRu, hvu, hfv⟩ := hnot
      have bF : b ∈ F := IG (by simp [G])
      have vF : v ∈ F := IG (by simp [G])
      have wF : w ∈ F := IG (by simp [G])
      have kwF : kw ∈ F := IG (by simp [G])
      have Ssub : S ⊆ F := fun z hz => IG (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
      have hbf_lt : b < f b := hfb.lt_of_ne fun heq =>
        hfv.not_ge (AT (Finset.subset_union_right.trans IG) P' heq.symm hfp)
      have hfw_lt : f w < v := hwv.eq_or_lt.elim
        (fun e => (congrArg f e).trans_lt hfv)
        (fun h => (P'.mono w wF v vF h).trans hfv)
      have himg_pin : ∀ x ∈ S, b < f x ∧ PinnedFrom d (f x) (f w) := by
        intro x hx
        have xF : x ∈ F := Ssub hx
        obtain ⟨hbx, hPx⟩ := hS x hx
        have hbfx : b < f x := hbx.eq_or_lt.elim
          (fun e => e ▸ hbf_lt)
          (fun h => hbf_lt.trans (P'.mono b bF x xF h))
        have Dx : DirectPin x w kw := hPx.pin.choose_spec.pull (reach_refl _) hPx.lt Kkw
        have Dfx : DirectPin (f x) (f w) (f kw) := Dx.map P' xF wF kwF
        exact ⟨hbfx, P.low.trans hbfx, P'.mono x xF w wF hPx.lt, _, Dfx⟩
      have hbfb : PinnedFrom d b (f b) := by
        have hfb_lt_v : f b < v := (himg_pin b hbS).2.lt.trans hfw_lt
        exact P.trim hreg hbf_lt (hRu.lower hfb_lt_v.le hvu)
      have hbw' : PinnedFrom d b (f w) := pinned_trans hreg hbfb (himg_pin b hbS).2
      let S' := insert b (S.image f)
      have hbNotImg : b ∉ S.image f := by
        intro hm
        obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hm
        exact (himg_pin x hx).1.ne' hfx
      have hinj : Set.InjOn f S := by
        intro x hx y hy hxy
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact ((P'.mono x (Ssub hx) y (Ssub hy) hlt).ne hxy).elim
        · rfl
        · exact ((P'.mono y (Ssub hy) x (Ssub hx) hgt).ne hxy.symm).elim
      have hcard' : S'.card = m + 1 + 1 := by
        rw [Finset.card_insert_of_notMem hbNotImg, Finset.card_image_of_injOn hinj, hcard]
      refine ⟨f w, hfw_lt.le, S', Finset.mem_insert_self _ _, hcard', ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyImg
      · exact ⟨le_rfl, hbw'⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyImg
        exact ⟨(himg_pin x hx).1.le, (himg_pin x hx).2⟩
  obtain ⟨N, hN⟩ := BO
  obtain ⟨w, hwv, S, _, hcard, hS⟩ := hchain N
  have hlt := hN w hwv S (fun x hx => (hS x hx).2)
  omega

include hreg in
/-- **Marker lifting without `ClearLimits`:** drop-in replacement for
`JointPinsClosureClearMark.RelativeStamp.mark` under `BoundedOrigins d v`. -/
theorem RelativeStamp.mark_of_bounded_origins (Z' : RelativeStamp b p v l) (L' : k ≤ l)
    (P : PinnedFrom d b v) (K : v ⋖ k) (BO : BoundedOrigins d v)
    (e : E n x y) (s : i < n) (g : v ≤ x i) (R : Reach b (y i)) (W : l < y n)
    (O : Marked (Response n x y E E) (y n) p p)
    (L : Marked (Response n x y E E) (y n) b b) :
    Marked (Response n x y E E) (y n) v v := by
  classical
  obtain ⟨A, H, T⟩ := RelativeStamp.rise_of_bounded_origins hreg Z' L' P K BO
  obtain ⟨D, Q, Y⟩ := L
  obtain ⟨C₀, C₁, C₂⟩ := O
  let F' := {b, y i} ∪ (A ∪ (D ∪ C₀))
  refine ⟨F', ?_, ?_⟩
  · intro a m
    simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl) | m | m | m
    exacts [P.lt.trans (K.lt.trans (L'.trans_lt W)), e.shape.right _ _ s le_rfl,
      (H _ m).trans_lt W, Q _ m, C₁ _ m]
  intro F f V I
  have Z : PosCopy (x n) (x 0) F f := ⟨V.mono, V.fix, V.bound, V.keep⟩
  have J : y i ∈ F := I (by simp [F'])
  have U : Reach (f b) (f (y i)) := V.keep _ _ _ R (fun _ _ => ⟨I (by simp [F']), J⟩)
  exact T (fun _ m => I (by simp [F', m])) Z
    (Y _ _ V (fun _ m => I (by simp [F', m])))
    (C₂ _ _ V (fun _ m => I (by simp [F', m]))) _ U (g.trans_eq (V.pin _ s.le J).symm)

theorem PinStamp.toRelativeStamp (T : PinStamp b v l) : RelativeStamp b b v l := by
  obtain ⟨A, AL, AT⟩ := T
  exact ⟨A, AL, fun {_ _ _ _} I P fb _ => AT I P fb⟩

include hreg in
/-- Rising-origin upgrade for a fixed-origin `PinStamp b v l` under `BoundedOrigins d v`. -/
theorem PinStamp.rise_of_bounded_origins (T : PinStamp b v l) (L' : k ≤ l)
    (P : PinnedFrom d b v) (K : v ⋖ k) (BO : BoundedOrigins d v) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧ ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f →
      b ≤ f b → ∀ w, Reach (f b) w → v ≤ w → v ≤ f v := by
  obtain ⟨A, AL, AT⟩ := RelativeStamp.rise_of_bounded_origins hreg (PinStamp.toRelativeStamp T) L' P K BO
  exact ⟨A, AL, fun {_ _ _ _} I P' hb w R vw => AT I P' hb hb w R vw⟩

/-! ## Part 4: `ClearLimits`-free `SourceMarkers` and `StrongAnchors` reductions -/

include hreg in
/-- **Control 2 (`SourceMarkers`) reduction without `ClearLimits`:** under `BoundedOrigins d j`,
`SourceMarkers d p j` reduces strictly to fixed-origin `RelativeStamp` tests at each pivot
(the rising-origin `b < f b` barrier is completely eliminated). -/
theorem source_markers_of_relative_stamps (BO : BoundedOrigins d j)
    (HStamp : ∀ ⦃c r b k y_top⦄, SourcePivot d p c r → c ≤ j → b ≤ p → PinnedFrom d b r →
      r ⋖ k → j ≤ y_top → (j < y_top ∨ ¬Step j) →
      ∃ l, k ≤ l ∧ l < y_top ∧ RelativeStamp b p r l) :
    SourceMarkers d p j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro c r T C₀ n x y i e s g R H Z B
  rcases T.low.eq_or_lt with rfl | h
  · exact B.here
  obtain ⟨b, L, P⟩ := T.site.resolve_left h.ne'
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨l, kl, lyn, RS⟩ := HStamp T C₀ L P K H Z
  have hBO : BoundedOrigins d r := BO.lower (T.high.trans_le C₀).le
  refine RelativeStamp.mark_of_bounded_origins hreg RS kl P K hBO e s g
    (reach_trans (P.reach.lower L T.low) R) lyn B.here ?_
  rcases L.eq_or_lt with rfl | L
  · exact B.here
  exact B.prior _ (P.trim hreg L (R.lower T.low (g.trans (e.shape.le _ s.le))))

include hreg in
/-- **Pinned-child anchor step without `ClearLimits` or `GuardTail`:** replaces
`JointPinsClosureClearMark.SpineTests.pinned` using only `BoundedOrigins d v` and a
fixed-origin `PinStamp b v l`. -/
theorem spine_pinned_of_pin_stamp (T : SpineTests d p b c)
    (Hb : AnchoredBefore d p b c) (Hl : AnchoredBefore d p l c)
    (V : IsGreatest {w | Reach b w} l)
    (P : PinnedFrom d b v) (K : v ⋖ k) (B : k ≤ l)
    (BO : BoundedOrigins d v) (S : PinStamp b v l) :
    AnchoredBefore d p v c := by
  classical
  have L : l < c := T.low V.1
  obtain ⟨A, A₁, A₂⟩ := PinStamp.rise_of_bounded_origins hreg S B P K BO
  obtain ⟨a, W, G₀, H, Y⟩ := Hb
  obtain ⟨z, R, B₀, Q, Z⟩ := Hl
  let F' := {b, l} ∪ (G₀ ∪ (B₀ ∪ A))
  apply ClusterBound.anchor _ (K.lt.trans (B.trans_lt L))
  refine ⟨F', ?_, ?_⟩
  · intro x i
    simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at i
    rcases i with (rfl | rfl) | i | i | i
    exacts [T.low (reach_refl _), L, (H _ i).trans_lt W, (Q _ i).trans_lt R,
      (A₁ _ i).trans_lt L]
  intro F s f I P' fd fp
  have fb := Y (fun _ i => I (by simp [F', i])) P' fd fp
  have fl := Z (fun _ i => I (by simp [F', i])) P' fd fp
  have U' : Reach (f b) (f l) := P'.keep _ _ _ (show Reach b l from V.1)
    (fun _ _ => ⟨I (by simp [F']), I (by simp [F'])⟩)
  exact A₂ (fun _ i => I (by simp [F', i])) P' fb _ U' (K.le.trans (B.trans fl))

/-! ### `ClearLimits`-free pivot & plain-tail infrastructure for `StrongAnchors` -/

include hreg in
theorem source_tail (A : PinnedFrom d a u) (B : PinnedFrom d b v)
    (L : b < u) (U : u ≤ v) (M : a ≤ b) : PinnedFrom d a v := by
  rcases M.eq_or_lt with rfl | h
  · exact B
  have R := B.reach.lower L.le U
  exact pinned_trans hreg (A.trim hreg h R) B

include hreg in
theorem pivot_from_least_source (N : ∀ a ≤ p, AnyMotion (o) d a → LastAt a c)
    (M : ChainActive (o) d p) (H : p < c) : ∃ r, SourcePivot d p c r := by
  let O := {a | a ≤ p ∧ ∃ u, p < u ∧ u < c ∧ PinnedFrom d a u}
  by_cases Z : O.Nonempty
  · obtain ⟨a, ⟨g, u, g', L, A⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min O Z
    have M' := A.start hreg M g g'.le
    obtain ⟨r, l, I, J, Q, V⟩ := N _ g M' _ _ A.lt L A.pin.choose_spec
    have ub := V _ _ A.lt L A.pin.choose_spec
    refine ⟨r, g'.le.trans ub, J, .inr ⟨a, g, A.low, I, _, Q⟩, ?_⟩
    rintro w s T ⟨b, B, H⟩
    rcases le_or_gt w u with h | h
    · exact h.trans ub
    have bb := le_of_not_gt (Min b ⟨B, w, s, T, H⟩)
    obtain C := source_tail hreg A H (B.trans_lt g') h.le bb
    exact V _ _ C.lt T C.pin.choose_spec
  refine ⟨p, le_rfl, H, .inl rfl, ?_⟩
  rintro w s W ⟨a, g, P⟩
  exact (Z ⟨a, g, w, s, W, P⟩).elim

include hreg in
theorem pivot_later_source (D : SourcePivot d p c r)
    (P : PinnedFrom d b v) (h : r < v) (k : v < c) : r < b := by
  have H : p < b := lt_of_not_ge fun z => h.not_ge (D.last _ (D.low.trans_lt h) k ⟨_, z, P⟩)
  apply lt_of_not_ge
  intro Y
  obtain ⟨a, L, Q⟩ := D.site.resolve_left (H.trans_le Y).ne'
  have E := P.reach.lower Y h.le
  have T : PinnedFrom d a v := pinned_trans hreg (Q.trim hreg (L.trans_lt H) E) P
  exact h.not_ge (D.last _ (D.low.trans_lt h) k ⟨a, L, T⟩)

include hreg in
theorem pivot_change_parent (D : SourcePivot d p c r)
    (L : p ≤ u) (H : u ≤ r) (K : r < v) (Y : v ≤ c) :
    SourcePivot d u v r := by
  refine ⟨H, K, ?_, ?_⟩
  · rcases D.site with rfl | ⟨a, g, Q⟩
    · exact .inl (H.antisymm L).symm
    exact .inr ⟨a, g.trans L, Q⟩
  rintro a _ k ⟨b, g, P⟩
  exact le_of_not_gt fun h => (g.trans H).not_gt (pivot_later_source hreg D P h (k.trans_le Y))

include hreg in
theorem last_at_of_not_incomingPin (U : QuietObstruction q d t δ)
    (E' : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (K : c < j) (N : ¬IncomingPin d c) :
    LastAt b c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra Z
  obtain ⟨u, h, T, Y⟩ := input_limit_top Z
  have hu : u < j := h.trans_lt K
  obtain ⟨k, W⟩ := exists_covBy_of_noMaxOrder u
  have L := U.limit.flat (hu.le.trans B) U.base.bound (E'.quiet hreg U B T M hu)
  have g := M.choose_spec.1
  have Pu : PinnedFrom d b u :=
    ⟨g, T.lt, _, T.pin (fun _ _ _ e X Y' _ i a => L _ _ _ e X Y' _ i (g.le.trans a)) W⟩
  rcases h.eq_or_lt with rfl | hlt
  · exact N ⟨_, Pu⟩
  · exact lt_irrefl _ (Y _ _ T.lt hlt Pu.pin.choose_spec)

include hreg in
theorem plain_child_cofinal (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j)
    (N : ¬IncomingPin d j) :
    ∀ z < j, ∃ v, z < v ∧ v < j ∧ Reach v j ∧ ¬IncomingPin d v ∧ ¬ReachCofinal v v := by
  intro z Z
  obtain ⟨p, G, L, R⟩ := Q _ (max_lt M.choose_spec.1 Z)
  have dp := (le_max_left _ _).trans_lt G
  have zp := (le_max_right _ _).trans_lt G
  obtain ⟨u, A, T, K⟩ := Q.next_parent R L
  by_cases I : IncomingPin d u
  · let O := {b | b ≤ p ∧ ∃ v, p < v ∧ v < j ∧ Reach v j ∧ PinnedFrom d b v}
    obtain ⟨b, P⟩ := I
    have bb := le_of_not_gt fun Y => A.gap _ Y P.lt P.reach
    obtain ⟨b, ⟨bb, w, pw, wj, W, P⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min O
      ⟨b, bb, u, A.lt, K, T, P⟩
    obtain ⟨r, wr, rj, Last⟩ := no_input_bound hreg U P wj B M N
    obtain ⟨a, ra, aj, A'⟩ := Q _ rj
    obtain ⟨v, ⟨wv, vj, V, New⟩, First⟩ := (@wellFounded_lt Ω _ _).has_min
      {v | w < v ∧ v < j ∧ Reach v j ∧ ¬PinnedFrom d b v}
      ⟨a, wr.trans_lt ra, aj, A', Last _ ra aj⟩
    have Active := (ChainActive.before hreg (.inr M) V (dp.trans (pw.trans wv)).le).resolve_left
      (dp.trans (pw.trans wv)).ne'
    have NC : ¬ReachCofinal v v := by
      intro R'
      have Limit : InputLimit b v := by
        refine ⟨P.lt.trans wv, ?_⟩
        intro x h
        obtain ⟨u', g, k, T'⟩ := R' _ (max_lt wv h)
        have L' := (le_max_left _ _).trans_lt g
        have J := reach_trans T' V
        have Pin : PinnedFrom d b u' := by
          by_contra No
          exact First u' ⟨L', k.trans vj, J, No⟩ k
        exact ⟨u', _, (le_max_right _ _).trans_lt g, k, Pin.lt, Pin.pin.choose_spec⟩
      exact New (InputLimit.at_active hreg U Limit P.low (vj.le.trans B) Active)
    refine ⟨_, zp.trans (pw.trans wv), vj, V, ?_, NC⟩
    rintro ⟨c, C⟩
    have hbc : b ≤ c := le_of_not_gt fun H =>
      Min c ⟨(H.trans_le bb).le, v, pw.trans wv, vj, V, C⟩ H
    rcases hbc.eq_or_lt with rfl | hb
    · exact New C
    rcases le_or_gt c w with H | H
    · exact New (pinned_trans hreg (P.trim hreg hb (C.reach.lower H wv.le)) C)
    have R' := reach_trans C.reach V
    have Pin : PinnedFrom d b c := by
      by_contra No
      exact First c ⟨H, C.lt.trans vj, R', No⟩ C.lt
    exact New (pinned_trans hreg Pin C)
  exact ⟨u, zp.trans A.lt, K, T, I, A.no_cofinal⟩

include hreg in
theorem plain_guard_tail (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j)
    (N : ¬IncomingPin d j) (E' : EarlierSourceTests (o) d j t δ) :
    GuardTail d j t δ := by
  refine ⟨M.choose_spec.1, B, ?_⟩
  intro z Z
  obtain ⟨v, G, L, R, Plain, NC⟩ := plain_child_cofinal hreg U B M Q N _
    (max_lt M.choose_spec.1 Z)
  have dv := (le_max_left _ _).trans_lt G
  obtain ⟨r, H, A⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower dv.le (L.le.trans B)) dv NC
  have Act := ChainActive.before hreg (.inr M) (reach_trans A.reach R) H
  obtain ⟨_, C⟩ := E' _ L (no_step_of_reach R L) _ Act A
  exact ⟨_, (le_max_right _ _).trans_lt G, L, R, C.row.plain hreg Plain NC⟩

include hreg in
/-- **Plain cofinal limit anchor without `ClearLimits`:** every plain cofinal moving limit
below `j` with `SpineTests` is anchored before `j` directly from `EarlierSourceTests`. -/
theorem plain_cofinal_anchor (U : QuietObstruction q d t δ)
    (E' : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (K : v < j) (M : AnyMotion (o) d v) (Q : ReachCofinal v v) (N : ¬IncomingPin d v)
    (T : SpineTests d r v j) : AnchoredBefore d r v j := by
  have G := plain_guard_tail hreg U (K.le.trans B) M Q N (fun _ h => E' _ (h.trans K))
  exact T.unrestricted hreg U G M

/-- Control 3 (`StrongAnchors`), matching `DotJointPinsReachLimitWindow.StrongAnchors`. -/
def StrongAnchors (z d p j : Ω) : Prop :=
  ∀ ⦃c r v⦄, SourcePivot d p c r → c ≤ j → r ≤ v → v < c →
    (ChainActive z d v ∨ ∃ u, p ≤ u ∧ ChainActive z d u ∧ ReachParent u v) →
    ¬Step v → AnchoredBefore d r v j

include hreg in
/-- **Control 3 (`StrongAnchors`) reduction without `ClearLimits`:**
Under `BoundedOrigins d j` and `EarlierSourceTests (o) d j t δ`, every base case, every
non-cofinal plain child, every plain cofinal limit, and every rising-origin (`b < f b`) step
at pinned points are discharged unconditionally. `StrongAnchors` reduces purely to:
- `HPlainPin`: fixed-origin `PinStamp b v l` when the origin `b` is plain (`¬IncomingPin d b`);
- `HPinnedPin`: horizon anchor + `PinStamp b v l` when the origin `b` is itself pinned. -/
theorem strong_anchors_of_pin_stamps (U : QuietObstruction q d t δ)
    (Active : ChainActive (o) d p) (Parent : ReachParent p j) (B : j ≤ t)
    (E' : EarlierSourceTests (o) d j t δ) (BO : BoundedOrigins d j)
    (HPlainPin : ∀ ⦃b r v l⦄, r < b → b < v → v < j → AnyMotion (o) d b →
      ¬IncomingPin d b → PinnedFrom d b v → IsGreatest {w | Reach b w} l →
      PinStamp b v l)
    (HPinnedPin : ∀ ⦃b r v l⦄, r < b → b < v → v < j → AnyMotion (o) d b →
      IncomingPin d b → PinnedFrom d b v → SpineTests d r b j →
      AnchoredBefore d r b j → IsGreatest {w | Reach b w} l →
      AnchoredBefore d r l j ∧ (∃ k, v ⋖ k ∧ k ≤ l) ∧ PinStamp b v l) :
    StrongAnchors (o) d p j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro c r v E C₀ G L M N
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have K := L.trans_le C₀
    rcases G.eq_or_lt with rfl | g
    · exact ⟨_, K, AnchorTest.base _ _⟩
    have g₀ := E.low.trans_lt g
    have R := Parent.reach.lower g₀.le K.le
    have spine (u) (H : r < u) (Bu : u ≤ v) (Z : AnyMotion (o) d u) :
        SpineTests d r u j := by
      have ku := Bu.trans_lt K
      refine ⟨Active.low.trans E.low, H, ?_, ?_⟩
      · intro w Tw
        exact lt_of_not_ge fun h => Parent.gap _ (E.low.trans_lt H) ku (Tw.lower ku.le h)
      intro b f h Tb
      exact ih _ (h.trans_le Bu) f.le (h.trans (Bu.trans_lt L))
        (.inl (ChainActive.before hreg (.inr Z) Tb (Active.low.trans (E.low.trans f.le))))
        (no_step_of_reach Tb h)
    have pin (a) (sa : r < a) (ka : a ≤ v) (b) (Mb : AnyMotion (o) d b)
        (P : PinnedFrom d b a) : AnchoredBefore d r a j := by
      have ha : a < c := ka.trans_lt L
      have hb : r < b := pivot_later_source hreg E P sa ha
      have hba : b < a := P.lt
      have ha_j : a < j := ha.trans_le C₀
      have hb_j : b < j := hba.trans ha_j
      have hSp : SpineTests d r b j := spine b hb (hba.le.trans ka) Mb
      have hAb : AnchoredBefore d r b j :=
        ih b (hba.trans_le ka) hb.le (hba.trans ha) (.inl (.inr Mb)) P.cofinal.no_step
      have X (z) (Rz : Reach b z) : z ≤ t := U.base.top.2
        (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Mb.choose_spec.1).le
          (hb_j.le.trans B)) Rz)
      obtain ⟨l, V⟩ := bounded_reach_top X
      have hBOa : BoundedOrigins d a := BO.lower ha_j.le
      by_cases hIb : IncomingPin d b
      · obtain ⟨hAl, ⟨ka', Ka', hka'l⟩, hPS⟩ :=
          HPinnedPin hb hba ha_j Mb hIb P hSp hAb V
        exact spine_pinned_of_pin_stamp hreg hSp hAb hAl V P Ka' hka'l hBOa hPS
      · have hGb : GuardTail d b t δ :=
          plain_guard_tail hreg U (hb_j.le.trans B) Mb P.cofinal hIb
            (fun _ h => E' _ (h.trans hb_j))
        have hAl : AnchoredBefore d r l j := hSp.last hreg U hGb Mb V
        obtain ⟨ka', Ka'⟩ := exists_covBy_of_noMaxOrder a
        have hka'l : ka' ≤ l :=
          le_of_not_gt (Ka'.2 (hGb.taller hreg U Mb P.pin.choose_spec P.lt V))
        have hPS : PinStamp b a l := HPlainPin hb hba ha_j Mb hIb P V
        exact spine_pinned_of_pin_stamp hreg hSp hAb hAl V P Ka' hka'l hBOa hPS
    by_cases Q : ReachCofinal v v
    · rcases M with M | ⟨_, _, _, A'⟩
      · have X := M.resolve_left (Active.low.trans_lt g₀).ne'
        by_cases Tv : IncomingPin d v
        · obtain ⟨b, P⟩ := Tv
          have hb : r < b := pivot_later_source hreg E P g L
          have Mb : AnyMotion (o) d b :=
            (ChainActive.before hreg (.inr X) P.reach P.low.le).resolve_left P.low.ne'
          exact pin v g le_rfl b Mb P
        · exact plain_cofinal_anchor hreg U E' B K X Q Tv (spine v g le_rfl X)
      · exact (A'.no_cofinal Q).elim
    have AA : ∃ u, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u v := M.elim (fun H => by
      obtain ⟨u, h, A'⟩ := reach_parent_of_gap hreg R g₀ Q
      exact ⟨u, h, H.before hreg A'.reach (Active.low.trans h), A'⟩) id
    obtain ⟨u, h, Y, A'⟩ := AA
    obtain ⟨l, Bchild⟩ := E' _ K N _ Y A'
    have V : l < j := lt_of_not_ge fun hlj =>
      Parent.gap _ (h.trans_lt A'.lt) K (Reach.lower Bchild.top.1 K.le hlj)
    by_cases T' : IncomingPin d v
    · obtain ⟨b, P⟩ := T'
      have Hbu := le_of_not_gt fun q => A'.gap _ q P.lt P.reach
      have Mb : AnyMotion (o) d b := P.start hreg Y Hbu A'.lt.le
      exact pin v g le_rfl b Mb P
    · have F := Bchild.test.resolve_right T'
      rcases le_or_gt u r with z | z
      · exact ⟨_, V, F _ (pivot_change_parent hreg E h z g L.le)⟩
      obtain ⟨b, Tpiv⟩ := pivot_from_least_source hreg
        (fun a _ Ma => last_at_of_not_incomingPin hreg U E' B Ma K T') Y A'.lt
      suffices X : AnchoredBefore d r b j from X.trans (F _ Tpiv) (z.le.trans Tpiv.low) V
      rcases Tpiv.site with rfl | ⟨a, sa, P⟩
      · exact ih _ A'.lt z.le (A'.lt.trans L) (.inl Y) (no_step_of_reach A'.reach A'.lt)
      · have Ma : AnyMotion (o) d a := P.start hreg Y sa Tpiv.low
        exact pin b (z.trans_le Tpiv.low) Tpiv.high.le a Ma P

#print axioms direct_pin_trans
#print axioms pinned_trans
#print axioms finiteOrigins_of_bounded
#print axioms strictMono_finset_self_eq
#print axioms fixed_origins_of_fixed_target
#print axioms fixed_bottom_and_origins_of_finite
#print axioms RelativeStamp.rise_of_bounded_origins
#print axioms RelativeStamp.mark_of_bounded_origins
#print axioms PinStamp.rise_of_bounded_origins
#print axioms source_markers_of_relative_stamps
#print axioms spine_pinned_of_pin_stamp
#print axioms plain_cofinal_anchor
#print axioms strong_anchors_of_pin_stamps

end LogicUnity.CrossRepo.JointPinsOriginRigidity

import LogicUnity.CrossRepo.ImageCoreCrossingGreatestCut
import LogicUnity.CrossRepo.ImageCoreCrossingPeakPin
import LogicUnity.CrossRepo.ImageCoreCrossingMatrixGap

/-!
# New structural results on CLOSURE on I (stageOneI = leastCoreI)

Three contributions across both branches of `signed_gap_exact`:
1. Exact positioning of the unique greatest countable cut `GreatestCut` relative to
   `leastPosCoreI`, `stageOneI`, `CutLimit`, `ActiveRay`, and `Pin`.
2. Closing the `p = S` case of `StartPeak` under `LastCut a S` and
   `¬ Covers (stepUp reg a) S`: `Cut S` forces `¬ Pin a S` (and hence a persistent
   internal triple), and unconditionally either unpinned points or sparse pinned
   points are cofinal below `S`.
3. In the cofinal-cut branch (`ReplyMatrix`), showing that `xs ++ [d]` satisfies all
   `Basic` clauses (`Shape`, `Refl`, pointer) and `Suitable` at `d` (pure completion
   failure), and using `Covers O S` to reflect arbitrarily large finite `N × N`
   signed lower-triangular submatrices together with the failed parent row strictly
   below `S`.
-/

namespace GeminiClosureI

open LogicUnity.CrossRepo
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreBlocks
open LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot
open LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut
open LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open LogicUnity.CrossRepo.ImageCoreCrestTowerRestart
open LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart
open LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit
open LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen
open LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom
open LogicUnity.CrossRepo.ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e p q r s t x y z g : Ω} {xs ys zs : List Ω} {l n : ℕ}
variable {Y B : ℕ → Ω}
variable (reg : Reg Ω)

local notation "O" => botI reg
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-! ## Section 1: GreatestCut vs D, S, CutLimit, ActiveRay, and Pin -/

theorem GreatestCut.posCore_le (v : GreatestCut g) : D ≤ g :=
  leastPosCoreI_le reg (v.positive reg)

theorem CutLimit.le_greatestCut (c : CutLimit d) (cd : (Set.Iio d).Countable)
    (v : GreatestCut g) : d ≤ g :=
  v.greatest d cd c.cut

theorem CutLimit.stageOneI_le_greatestCut (c : CutLimit S) (v : GreatestCut g) : S ≤ g :=
  CutLimit.le_greatestCut c (next_spec reg (Iio_botI_countable reg)).2.2.1 v

theorem Cut.not_pin (c : Cut d) (ad : a < d) : ¬ Pin a d := by
  rintro ⟨w, h⟩
  have low := c h (by simp) ⟨a, by simp, ad⟩
  exact (low d (by simp)).false

theorem Pin.lt_greatestCut (v : GreatestCut g) (ad : a < d) (dg : d ≤ g) (h : Pin a d) :
    d < g :=
  dg.lt_of_ne fun eq => Cut.not_pin v.cut (eq ▸ ad) (eq ▸ h)

theorem ActiveRay.greatestCut_le (u : ActiveRay r) (v : GreatestCut g) : g ≤ r :=
  u.cut_le v.small v.cut

theorem GreatestCut.stageOneI_trichotomy (v : GreatestCut g) :
    (g < S ∧ LastCut g S ∧ ¬ Cut S ∧ ¬ CutLimit S) ∨
    (S = g ∧ Cut S ∧ PosCoreI S ∧ Separates S Set.univ ∧ ∀ a < S, ¬ Pin a S) ∨
    S < g := by
  have cS : (Set.Iio S).Countable := (next_spec reg (Iio_botI_countable reg)).2.2.1
  rcases lt_trichotomy g S with h | rfl | h
  · left
    refine ⟨h, v.last reg h, fun c => h.not_ge (v.greatest S cS c),
      fun c => h.not_ge (v.greatest S cS c.cut)⟩
  · right; left
    exact ⟨rfl, v.cut, v.positive reg, v.separates reg, fun _ l => Cut.not_pin v.cut l⟩
  · exact Or.inr (Or.inr h)

/-! ## Section 2: Closing the p = S case of StartPeak under LastCut a S -/

theorem StartPeak.not_pin_of_cut (w : StartPeak reg a S) (c : Cut S) : ¬ Pin a S :=
  Cut.not_pin c w.above

theorem StartPeak.triple_of_cut (w : StartPeak reg a S) (v : LastCut a S) (c : Cut S) :
    ∃ x y, a < x ∧ x < y ∧ y < S ∧
      Fact [x, y, S] 1 ∧ ¬ Pin a S ∧
      ∀ r, y < r → r ≤ S → Reach r S → Fact [x, y, r] 1 ∧ (Pin a r → Contact a) := by
  obtain ⟨x, y, ax, xy, yS, top, low⟩ := w.triple reg v (StartPeak.not_pin_of_cut reg w c)
  exact ⟨x, y, ax, xy, yS, (top S le_rfl le_rfl).1, (top S le_rfl le_rfl).2, low⟩

theorem StartPeak.at_stage_dichotomy (w : StartPeak reg a S) (v : LastCut a S)
    (n : ¬ Covers (stepUp reg a) S) :
    (∀ t < S, ∃ y, t < y ∧ y < S ∧ ¬ Pin a y) ∨
    (∀ t < S, ∃ r, t < r ∧ r < S ∧ Pin a r ∧ Sparse r) := by
  by_cases h : ∀ t < S, ∃ y, t < y ∧ y < S ∧ ¬ Pin a y
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨t₀, ht₀, allPin⟩ := h
  obtain ⟨F, u⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp n
  intro t ht
  let m := max a (max t₀ t)
  have hm : m < S := max_lt v.lt (max_lt ht₀ ht)
  obtain ⟨f, jf, bound, mf, _, _⟩ := w.near m hm F
  have af : a < f a := (le_max_left _ _).trans_lt mf
  have t₀f : t₀ < f a := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt mf
  have tf : t < f a := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt mf
  have fS : f a < S := bound a u.start
  have low : ∀ y ∈ F, a ≤ f y ∧ f y < S := fun y hy =>
    ⟨af.le.trans ((u.high y hy).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (jf.1 _ u.start _ hy e).le)), bound y hy⟩
  have pinfa : Pin a (f a) := allPin (f a) t₀f fS
  have str : Stretched a F f :=
    (u.obstacle f jf low).2.resolve_left (not_not.mpr pinfa)
  obtain ⟨r, _, tr, rfa, pinr, spr, _⟩ := str.many af (.inr pinfa) tf
  exact ⟨r, tr, rfa.trans fS, pinr, spr⟩

/-! ## Section 3: Pure completion failure and reflected finite signed matrices -/

theorem InteriorRequest.basic_at_top (v : InteriorRequest reg d p xs l x q) :
    Basic (BelowR Fact d) d (xs ++ [d]) l ∧ Suitable (xs ++ [d]) l := by
  have qf : Fact (xs ++ [q]) l := v.parent reg le_rfl v.room
  have qsh := fact_shape qf
  have len : (xs ++ [d]).length = 2 * l + 1 := by simp [v.size]
  have suit : Suitable (xs ++ [d]) l := ⟨len, v.wide⟩
  have pw_xs : xs.Pairwise (· < ·) := (List.pairwise_append.mp qsh.1).1
  have low_d : ∀ z ∈ xs, z < d := fun z hz => (v.low reg z hz).trans v.room
  have sh : ReflectionCompletion.ShapedFacts.Shape (xs ++ [d]) l := by
    refine ⟨List.pairwise_append.mpr ⟨pw_xs, List.pairwise_singleton _ _, ?_⟩, ?_, ?_⟩
    · intro z hz w hw
      rw [List.mem_singleton.mp hw]
      exact low_d z hz
    · have := v.wide; omega
    · have := v.wide; omega
  have refl_d : Refl (BelowR Fact d) (xs ++ [d]).dropLast d l := by
    rw [List.dropLast_concat]
    intro F hF
    let G := insert q F
    have hG : ∀ z ∈ G, z < d := fun z hz =>
      (Finset.mem_insert.mp hz).elim (fun e => e ▸ v.room) (hF z)
    have ne : G.Nonempty := Finset.insert_nonempty q F
    obtain ⟨y, qy, yd⟩ : ∃ y, G.max' ne < y ∧ y < d := by
      have max_lt_d : G.max' ne < d := hG _ (G.max'_mem ne)
      obtain ⟨y, hy, lyd, _, _⟩ := v.cofinal (G.max' ne) max_lt_d
      exact ⟨y, hy, lyd⟩
    have q_le_y : q ≤ y := (G.le_max' q (Finset.mem_insert_self q F)).trans qy.le
    have fy : Fact (xs ++ [y]) l := v.parent reg q_le_y yd
    have F_lt_y : ∀ z ∈ F, z < y := fun z hz =>
      (G.le_max' z (Finset.mem_insert_of_mem hz)).trans_lt qy
    obtain ⟨h, hmono, hfix, hpin, hkeep⟩ :=
      (fact_unfold (c := y) (by simp) fy).1.2.1 F F_lt_y
    rw [List.dropLast_concat] at hfix hpin
    refine ⟨h, hmono, hfix, hpin, ?_⟩
    intro ys m hys inF
    have hys_y : BelowR Fact y ys m :=
      ⟨hys.1, fun c' hc' => F_lt_y c' (inF c' (List.mem_of_getLast? hc'))⟩
    have mapped := hkeep ys m hys_y inF
    exact ⟨mapped.1, fun c' hc' => (mapped.2 c' hc').trans yd⟩
  have ptr : l = 3 → (xs ++ [d]).length = 6 →
      ReflectionCompletion.ShapedFacts.Shape ((xs ++ [d]).drop 3) 1 ∧
      Refl (BelowR Fact d) ((xs ++ [d]).drop 3).dropLast d 1 := by
    intro hl hlen; omega
  exact ⟨⟨sh, refl_d, ptr⟩, suit⟩

theorem ReplyMatrix.pure_completion_failure (m : ReplyMatrix reg d p xs l x q b Y B) :
    Basic (BelowR Fact d) d (xs ++ [d]) l ∧
    Suitable (xs ++ [d]) l ∧
    ¬ Fact (xs ++ [d]) l :=
  let ⟨hb, hs⟩ := InteriorRequest.basic_at_top reg m.test
  ⟨hb, hs, m.test.top_fails reg (m.no_best reg)⟩

theorem ReplyMatrix.finite_signed_submatrix_below (m : ReplyMatrix reg S p xs l x q b Y B)
    (N : ℕ) :
    ∃ (xs' : List Ω) (x' q' b' s' : Ω) (Y' B' : Fin N → Ω),
      s' < S ∧
      (∀ z ∈ xs', z < b') ∧ b' < q' ∧ q' < s' ∧
      Fact (xs' ++ [q']) l ∧
      ¬ Fact (xs' ++ [s']) l ∧
      ¬ Fact (extendPair xs' l x' b' ++ [q']) (l + 1) ∧
      ∀ i j : Fin N,
        Fact (extendPair xs' l x' (B' i) ++ [Y' j]) (l + 1) ↔ j ≤ i := by
  let F : Finset Ω :=
    insert S (insert q (insert b (insert x xs.toFinset))) ∪
      (Finset.univ.image (fun i : Fin N => Y i.1)) ∪
      (Finset.univ.image (fun i : Fin N => B i.1))
  have hS : S ∈ F := by simp [F]
  have hq : q ∈ F := by simp [F]
  have hb : b ∈ F := by simp [F]
  have hx : x ∈ F := by simp [F]
  have hxs : ∀ z ∈ xs, z ∈ F := fun z hz => by simp [F, hz]
  have hY : ∀ i : Fin N, Y i.1 ∈ F := fun i => by simp [F]
  have hB : ∀ i : Fin N, B i.1 ∈ F := fun i => by simp [F]
  obtain ⟨f, jf, bound⟩ := (next_spec reg (Iio_botI_countable reg)).2.1 F
  have mem_ext : ∀ a' w', a' ∈ F → w' ∈ F →
      ∀ z ∈ extendPair xs l x a' ++ [w'], z ∈ F := by
    intro a' w' ha' hw' z hz
    simp only [extendPair, expand, List.mem_append, List.mem_singleton] at hz
    rcases hz with (((hz | rfl) | hz) | rfl) | rfl
    · exact hxs z (List.mem_of_mem_take hz)
    · exact hx
    · exact hxs z (List.mem_of_mem_drop hz)
    · exact ha'
    · exact hw'
  have map_ext : ∀ a' w',
      (extendPair xs l x a' ++ [w']).map f =
        extendPair (xs.map f) l (f x) (f a') ++ [f w'] := by
    intro a' w'
    simp [extendPair, expand, List.map_take, List.map_drop]
  refine ⟨xs.map f, f x, f q, f b, f S, fun i => f (Y i.1), fun i => f (B i.1),
    bound S hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact jf.1 w (hxs w hw) b hb
      ((((answer_one_iff m.test.size).mp (m.correct 0).1).1 w hw).trans (m.bounded 0))
  · exact jf.1 b hb q hq m.inside
  · exact jf.1 q hq S hS m.test.room
  · have hmem : ∀ z ∈ xs ++ [q], z ∈ F := fun z hz =>
      (List.mem_append.mp hz).elim (hxs z) (fun e => List.mem_singleton.mp e ▸ hq)
    have hmap := (jf.2.2 (xs ++ [q]) l hmem).mp (m.test.parent reg le_rfl m.test.room)
    simpa [List.map_append] using hmap
  · intro hfalse
    have hmem : ∀ z ∈ xs ++ [S], z ∈ F := fun z hz =>
      (List.mem_append.mp hz).elim (hxs z) (fun e => List.mem_singleton.mp e ▸ hS)
    have horig := (jf.2.2 (xs ++ [S]) l hmem).mpr (by simpa [List.map_append] using hfalse)
    exact m.test.top_fails reg (m.no_best reg) horig
  · intro hfalse
    have horig := (jf.2.2 (extendPair xs l x b ++ [q]) (l + 1) (mem_ext b q hb hq)).mpr
      (map_ext b q ▸ hfalse)
    exact m.absent horig
  · intro i j
    rw [← map_ext (B i.1) (Y j.1)]
    exact (jf.2.2 (extendPair xs l x (B i.1) ++ [Y j.1]) (l + 1)
      (mem_ext (B i.1) (Y j.1) (hB i) (hY j))).symm.trans (m.signs i.1 j.1)

#print axioms GreatestCut.posCore_le
#print axioms CutLimit.le_greatestCut
#print axioms CutLimit.stageOneI_le_greatestCut
#print axioms Cut.not_pin
#print axioms Pin.lt_greatestCut
#print axioms ActiveRay.greatestCut_le
#print axioms GreatestCut.stageOneI_trichotomy
#print axioms StartPeak.not_pin_of_cut
#print axioms StartPeak.triple_of_cut
#print axioms StartPeak.at_stage_dichotomy
#print axioms InteriorRequest.basic_at_top
#print axioms ReplyMatrix.pure_completion_failure
#print axioms ReplyMatrix.finite_signed_submatrix_below

end GeminiClosureI

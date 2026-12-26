-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3LawBase; 174 of 231 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkConverse
import LogicUnity.CrossRepo.DotWalls3TransfiniteGeneralIndex
import LogicUnity.CrossRepo.RoadWalls3LevelsBase
import LogicUnity.CrossRepo.RoadWalls3Values

/-! # RoadWalls3LawBase

19 of the 19 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3Law:
`O`, `Lev`, `Lev.mono`, `lev_range`, `Lev.eps`, `lev_self`, `depth_exact`, `level_exists`, `Pres`, `Pres.le`,
`exists_least`, `h3`, `ix`, `wval`, `w_mono`, `wk`, `w_sup`, `ctx`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Law

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence RoadWalls3EpsLaw

open DotWallsPositiveCode Walls3GlobalBoundBarrier Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof

open RoadWalls3Levels RoadWalls3Values

open DotWalls3Transfinite (lhB_succ_exact)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

open Classical

abbrev O := Ordinal.{0}

/-! ### Levels -/

def Lev (ζ i : O) : Prop := ∀ ξ < ζ, veblen ξ i = i

variable {ζ ξ i j d : O}

theorem Lev.mono (h : Lev ζ i) (l : ξ ≤ ζ) : Lev ξ i := fun η hη => h η (hη.trans_le l)

theorem lev_range (h : 0 < ζ) (i : O) : Lev ζ i ↔ ∃ a, veblen ζ a = i := (mem_range_veblen h.ne').symm

theorem Lev.eps (h : Lev ζ i) (p : 0 < ζ) : ω ^ i = i := by simpa using h 0 p

theorem lev_self (p : 0 < ζ) (h : Lev ζ i) : MarkDepth (Lev ζ) i i ↔ veblen ζ i = i :=
  mark_self_iff_fixed (isNormal_veblen ζ) (lev_range p) (h.eps p)

theorem dvd_last (a : O) : ∃ b, a = ω ^ lastE a * b := by
  refine ⟨a / ω ^ lastE a, ?_⟩
  have dm := Ordinal.div_add_mod a (ω ^ lastE a)
  have ml := Ordinal.mod_lt a (opos (lastE a)).ne'
  rcases eq_zero_or_pos (a % ω ^ lastE a) with h | h
  · rw [h, add_zero] at dm; exact dm.symm
  · refine (lt_irrefl (lastE a) ?_).elim
    refine lastE_between (γ := ω ^ lastE a * (a / ω ^ lastE a)) ?_ ?_
    · conv_rhs => rw [← dm]
      exact lt_add_of_pos_right _ h
    · conv_lhs => rw [← dm]
      exact (add_lt_add_iff_left _).2 ml

/-- The exact depth of `φ_ζ a` is the last exponent of `a`. -/
theorem depth_exact (p : 0 < ζ) (a : O) :
    MarkDepth (Lev ζ) (lastE a) (veblen ζ a) ∧ ¬ MarkDepth (Lev ζ) (lastE a + 1) (veblen ζ a) := by
  have rg := lev_range p
  have all : ∀ a, Lev ζ (veblen ζ a) := fun a => (rg _).2 ⟨a, rfl⟩
  have nm := isNormal_veblen ζ
  rcases eq_zero_or_pos a with rfl | a0
  · rw [lastE_zero]
    refine ⟨markDepth_zero (all 0), fun h => ?_⟩
    obtain ⟨j, _, jl, D⟩ := markDepth_cofinal h (lt_add_one 0) (b := 0) (zero_le.trans_lt (veblen_pos (o := ζ) (a := 0)))
    obtain ⟨b, rfl⟩ := (rg j).1 (markDepth_mark D)
    exact not_lt_zero (nm.strictMono.lt_iff_lt.1 jl)
  constructor
  · obtain ⟨b, e⟩ := dvd_last a
    have b0 : 0 < b := by
      by_contra c
      rw [le_antisymm (not_lt.1 c) zero_le, mul_zero] at e; exact a0.ne' e
    have := markDepth_multiples nm all (lastE a) b0
    rwa [← e] at this
  · intro h
    obtain ⟨γ, γl, e⟩ := lastE_spec a0
    have := mark_index_gap nm rg _ h γl
    conv_rhs at this => rw [e]
    exact (this.trans_lt ((add_lt_add_iff_left γ).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one (lastE a))))
      |> lt_irrefl _)

/-- An epsilon number that is not strongly critical has an exact level. -/
theorem level_exists (e : ω ^ i = i) (h : veblen ξ i ≠ i) : ∃ ζ, 0 < ζ ∧ ζ ≤ ξ ∧ Lev ζ i ∧ veblen ζ i ≠ i := by
  have ne : {ζ : O | veblen ζ i ≠ i}.Nonempty := ⟨ξ, h⟩
  have m := csInf_mem ne
  refine ⟨sInf {ζ : O | veblen ζ i ≠ i}, ?_, csInf_le' h, fun η hη => ?_, m⟩
  · rw [pos_iff_ne_zero]
    intro z
    rw [z] at m
    exact m (by simpa using e)
  · by_contra c
    exact notMem_of_lt_csInf' hη c

/-! ### Patterns of finite sets -/

section pattern

variable {R : Rows} {n : ℕ}

/-- `f` keeps order and relations on `F`. -/
structure Pres (R : Rows) (n : ℕ) (F : Finset O) (f : O → O) : Prop where
  mono : ∀ s ∈ F, ∀ u ∈ F, s < u → f s < f u
  rel : ∀ s ∈ F, ∀ u ∈ F, s < u → ∀ j, 1 ≤ j → j ≤ n → R j s u → R j (f s) (f u)

theorem Pres.le {F : Finset O} {f : O → O} (P : Pres R n F f) {s u : O} (hs : s ∈ F) (hu : u ∈ F) (l : s ≤ u) : f s ≤ f u := by
  rcases l.lt_or_eq with l | rfl
  · exact (P.mono s hs u hu l).le
  · exact le_rfl

theorem exists_least (F : Finset O) {T : O} (TF : T ∈ F) (top : ∀ s ∈ F, s ≤ T) :
    ∃ W ∈ PosMinSet R n, W ≤ T ∧ (∃ f, Pres R n F f ∧ f T = W) ∧ ∀ g, Pres R n F g → W ≤ g T := by
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 := ⟨F.card - 1, by have := Finset.card_pos.2 ⟨T, TF⟩; omega⟩
  let e := F.orderEmbOfFin hm
  have eF : ∀ i, e i ∈ F := fun i => F.orderEmbOfFin_mem hm i
  have sur : ∀ x ∈ F, ∃ i, e i = x := fun x hx => by
    have := F.range_orderEmbOfFin hm
    have h : x ∈ Set.range e := by rw [this]; exact hx
    exact h
  have eT : e (Fin.last m) = T := by
    obtain ⟨i, hi⟩ := sur T TF
    exact le_antisymm (top _ (eF _)) (hi ▸ e.monotone (Fin.le_last i))
  let D : PosDemand n m := fun i j r => decide (i < j ∧ R (r.val + 1) (e i) (e j))
  have fwd : ∀ g, Pres R n F g → SatPos R n m D fun i => g (e i) := fun g P =>
    ⟨fun i j ij => P.mono _ (eF i) _ (eF j) (e.strictMono ij), fun i j r dd => by
      obtain ⟨ij, rr⟩ := of_decide_eq_true dd
      exact P.rel _ (eF i) _ (eF j) (e.strictMono ij) _ (by omega) (by omega) rr⟩
  let V : Set O := {t | ∃ u, SatPos R n m D u ∧ u (Fin.last m) = t}
  have idP : Pres R n F id := ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ h => h⟩
  have TV : T ∈ V := ⟨_, fwd id idP, eT⟩
  obtain ⟨u, us, uW⟩ := csInf_mem ⟨T, TV⟩
  refine ⟨sInf V, ⟨m, D, ⟨u, us, uW⟩, fun v hv => csInf_le' ⟨v, hv, rfl⟩⟩, csInf_le' TV, ?_,
    fun g hg => csInf_le' ⟨_, fwd g hg, by rw [eT]⟩⟩
  let f : O → O := fun x => if h : ∃ i, e i = x then u h.choose else 0
  have fe : ∀ i, f (e i) = u i := fun i => by
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    show (if h : ∃ j, e j = e i then u h.choose else 0) = _
    rw [dif_pos h, e.injective h.choose_spec]
  refine ⟨f, ⟨fun s hs t ht st => ?_, fun s hs t ht st j j1 jn r => ?_⟩, by rw [← eT, fe, uW]⟩
  · obtain ⟨a, rfl⟩ := sur s hs
    obtain ⟨b, rfl⟩ := sur t ht
    rw [fe, fe]; exact us.1 (e.strictMono.lt_iff_lt.1 st)
  · obtain ⟨a, rfl⟩ := sur s hs
    obtain ⟨b, rfl⟩ := sur t ht
    rw [fe, fe]
    have h := us.2 a b ⟨j - 1, by omega⟩ (decide_eq_true ⟨e.strictMono.lt_iff_lt.1 st, by
      show R (j - 1 + 1) _ _
      rwa [Nat.sub_add_cancel j1]⟩)
    simpa only [Nat.sub_add_cancel j1] using h

end pattern

local notation "R₃" => canon (· ≤ 3) false

local notation "C" => coreBoundN 3

local notation "w" => lhB R₃ C

local notation "k" => kappaB R₃ C

/-! ### The context at a wall -/

theorem h3 : presents (· ≤ 3) false R₃ := presents_canon _ _

theorem ix (hi : i < canonicalAnswer 3) : i < thetaB R₃ C := by
  rwa [thetaB_eq (exact_three h3) h3 (by decide)]

theorem wval (hi : i < canonicalAnswer 3) : w i ∈ PosMinSet R₃ 3 := by
  rw [posMinSet_eq_canonicalRange (by decide) h3]
  exact (hardWall_iff_three h3).1 (lhB_wall (ix hi))

theorem w_mono (ij : i < j) (hj : j < canonicalAnswer 3) : w i < w j := lhB_strictMono ij (ix hj)

theorem wk (ij : i < j) (hj : j < canonicalAnswer 3) : w i < k j := lhB_lt_kappaB_of_lt h3 (by decide) ij (ix hj)

theorem w_sup (hi : i < canonicalAnswer 3) (l : Order.IsSuccLimit i) {a : O} (h : a < k i) : ∃ j < i, a < w j := by
  rw [← iSup_lhB_eq_kappaB_limit h3 (by decide) l (ix hi)] at h
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 h
  exact ⟨j.1, j.2, hj⟩

theorem ctx (hi : i < canonicalAnswer 3) (e : ω ^ i = i) : Ctx R₃ 3 (k i) (w i) w i := by
  have one : (1 : ℕ) ≤ 3 := by decide
  have ll := eps_limit e
  have sp := kappaB_spec h3 one (ix hi)
  refine ⟨epsilon_base (by decide) (ix hi) e (earlier_three hi), sp.2.1, fun z hz => sp.2.2 hz, ?_,
    lhB_zero h3 one (coreBoundN_add_indecomp one).1, fun a b ab bi => w_mono ab (bi.trans hi), fun a ai => wk ai hi,
    fun a ai => wval (ai.trans hi), ?_⟩
  · intro a ha b hb
    obtain ⟨x, xi, ax⟩ := w_sup hi ll ha
    obtain ⟨y, yi, by'⟩ := w_sup hi ll hb
    have xy : x + y < i := by
      have := isPrincipal_add_omega0_opow i
      rw [e] at this; exact this xi yi
    refine lt_of_le_of_lt ?_ (wk xy hi)
    rw [lhB_add h3 (by decide) (coreBoundN_add_indecomp one) (ix (xi.trans hi)) (ix (yi.trans hi))]
    exact add_le_add ax.le by'.le
  · intro a ai a0 Z hZ
    have ha := ai.trans hi
    by_cases suc : ∃ t, a = t + 1
    · obtain ⟨t, rfl⟩ := suc
      have se := lhB_succ_exact (B := C) h3 (by decide) (coreBoundN_add_indecomp one) (ix ha)
      refine ⟨t, lt_add_one t, id, ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl⟩, rfl, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact zero_le
      · have := hZ z hz
        rw [se] at this; exact Order.lt_add_one_iff.1 this
    have al : Order.IsSuccLimit a := by
      refine Ordinal.isSuccLimit_iff.2 ⟨a0.ne', fun t cov => suc ⟨t, ?_⟩⟩
      rw [← Order.succ_eq_add_one]; exact cov.succ_eq.symm
    have spa := kappaB_spec h3 one (ix ha)
    have ka : 0 < k a := zero_le.trans_lt (wk a0 ha)
    let X := insert 0 (Z.filter (· < k a))
    let Y := Z.filter (k a ≤ ·)
    obtain ⟨g, gi, gX, gY⟩ := (rows1_iff_isoReflects h3 one (kappaB_le_lhB h3 one)).mp spa.2.1 X Y
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ka
        · exact (Finset.mem_filter.1 hx).2)
      (fun y hy => ⟨(Finset.mem_filter.1 hy).2, hZ y (Finset.mem_filter.1 hy).1⟩)
    have sub : insert 0 Z ⊆ X ∪ Y := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · rcases lt_or_ge z (k a) with l | l
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hz, l⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hz, l⟩)
    have gk : ∀ z ∈ insert 0 Z, g z < k a := fun z hz => by
      rcases Finset.mem_union.1 (sub hz) with h | h
      · rw [gX z h]
        rcases Finset.mem_insert.1 h with rfl | h
        · exact ka
        · exact (Finset.mem_filter.1 h).2
      · exact gY z h
    have ne : ((insert 0 Z).image g).Nonempty := ⟨g 0, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
    obtain ⟨t, ta, ht⟩ := w_sup ha al (a := ((insert 0 Z).image g).max' ne) (by
      obtain ⟨z, hz, ez⟩ := Finset.mem_image.1 (Finset.max'_mem _ ne)
      rw [← ez]; exact gk z hz)
    refine ⟨t, ta, g, ⟨fun x hx y hy => gi.1 (sub hx) (sub hy), fun x hx y hy => gi.2 x (sub hx) y (sub hy)⟩,
      gX 0 (Finset.mem_insert_self _ _), fun z hz => ?_⟩
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)).trans ht.le

end LogicUnity.CrossRepo.RoadWalls3Law

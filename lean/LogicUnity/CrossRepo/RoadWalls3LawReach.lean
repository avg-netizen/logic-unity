import LogicUnity.CrossRepo.RoadWalls3LawBase

/-! The law for the walls of pure order 3, part 2: what the wall number `i` reaches at least.
Let `ζ > 0` and let `i > ζ` be a value of `φ_ζ`, `L = k i`, `Q = L ω^ζ`, `cap = Q + L ζ + w (lastE ζ)`.
* `reflect`: if `Q` reaches `cap + s`, and the same holds in geometries over cofinally many smaller `L'`, then `Q` reaches `cap + s + 1`.
* `tail_reach`: if `i` has depth `d < i` at level `ζ`, then `Q` reaches `cap + w d`.
* `absorb`: if `i` has depth `i`, that is `φ_ζ i = i`, then `cap + w i = w i`.
* `supply`: `Q` has the complete geometry of level `ζ`. By induction on `ζ`: the points `cap` of the levels below `ζ` are periods. -/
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

section step
variable {R : Rows} {n : ℕ} {L H J Q ξ s : O} {v : O → O} {Gd : O → Prop}

theorem reflect (K : Ctx R n L H v J) (F : Cofp R n L H Q Gd) (G : Full R n L H v Q ξ) (e : lastE ξ < J) (sL : s < L)
    (reach : R 1 Q (Q + wid L v ξ + s))
    (cof : ∀ b < L, ∃ L' H' J' Q', b < L' ∧ Ctx R n L' H' v J' ∧ Full R n L' H' v Q' ξ ∧ Q' + wid L' v ξ + s ≤ H' ∧
      Q' + wid L' v ξ + s < L) : R 1 Q (Q + wid L v ξ + s + 1) := by
  have topH : Q + wid L v ξ + s ≤ H := K.greatest _ (rowsN_trans K.hR le_rfl K.n1 (K.laws.between K.one F.LQ.le (F.QH K)) reach)
  have wsL : v (lastE ξ) + s < L := K.prin _ (K.wL _ e) _ sL
  apply (rows1_iff_isoReflects K.hR K.n1 (le_self_add.trans (le_self_add.trans le_self_add))).mpr
  intro X Y xQ yQ
  obtain ⟨P, XP, PQ, A⟩ := F.bound X xQ
  let c (y : O) := y - Q
  have ec : ∀ y ∈ Y, Q + c y = y := fun y hy => Ordinal.add_sub_cancel_of_le (yQ y hy).1
  have cle : ∀ y ∈ Y, c y ≤ L * ξ + (v (lastE ξ) + s) := fun y hy => by
    refine (add_le_add_iff_left Q).1 ?_
    rw [ec y hy]
    have := Order.lt_add_one_iff.1 (yQ y hy).2
    simpa only [wid, add_assoc] using this
  have clt : ∀ y ∈ Y, c y < L * (ξ + 1) := fun y hy => (cle y hy).trans_lt (by
    rw [mul_add_one]; exact (add_lt_add_iff_left _).2 wsL)
  have yH : ∀ y ∈ Y, y ≤ H := fun y hy => (Order.lt_add_one_iff.1 (yQ y hy).2).trans topH
  obtain ⟨b, bL, hb⟩ : ∃ b < L, ∀ y ∈ Y, c y % L ≤ b := by
    clear * - K
    induction Y using Finset.induction_on with
    | empty => exact ⟨0, K.base.pos, by simp⟩
    | insert a Y _ ih =>
      obtain ⟨b, bL, h⟩ := ih
      refine ⟨max b (c a % L), max_lt bL (Ordinal.mod_lt _ K.base.pos.ne'), fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_max_right _ _
      · exact (h y hy).trans (le_max_left _ _)
  obtain ⟨L', H', J', Q', bL', K', G', topH', topL⟩ := cof b bL
  let p (y : O) := Q' + L' * (c y / L) + c y % L
  have q0 : 0 < Q' := (G' 0).pos
  have p0 : ∀ y, 0 < p y := fun y => q0.trans_le (le_self_add.trans le_self_add)
  have ptop : ∀ y ∈ Y, p y ≤ Q' + wid L' v ξ + s := fun y hy => by
    have ml := (hb y hy).trans_lt bL'
    show Q' + L' * (c y / L) + c y % L ≤ Q' + (L' * ξ + v (lastE ξ)) + s
    rw [add_assoc, add_assoc, add_assoc, add_le_add_iff_left]
    rcases (Geo.coord K (clt y hy)).1 with ⟨l, _⟩ | ⟨l, _⟩
    · exact (((add_le_add_iff_left _).2 ml.le).trans (mul_lt_mul_L l)).trans le_self_add
    · rw [l, add_le_add_iff_left]
      have := cle y hy
      rw [← Ordinal.div_add_mod (c y) L, l] at this
      exact (add_le_add_iff_left _).1 this
  have pL : ∀ y ∈ Y, p y < L := fun y hy => (ptop y hy).trans_lt topL
  let f (x : O) := if x < Q then x else P + p x
  have fX : ∀ x ∈ X, f x = x := fun x h => if_pos (xQ x h)
  have fY : ∀ y ∈ Y, f y = P + p y := fun y h => if_neg (yQ y h).1.not_gt
  have fQ : ∀ y ∈ Y, f y < Q := fun y h => by
    rw [fY y h]; exact F.prin _ PQ _ ((pL y h).trans F.LQ)
  have Pf : ∀ y ∈ Y, P < f y := fun y h => by
    rw [fY y h]; exact lt_add_of_pos_right _ (p0 y)
  refine ⟨f, iso_of_pairs K.hR ?_, fX, fQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hy with hy | hy
    · rw [fX x hx, fX y hy]; exact ⟨xy, fun _ _ _ => Iff.rfl⟩
    · rw [fX x hx]
      refine ⟨(XP x hx).trans (Pf y hy), fun j j1 jn => ?_⟩
      rcases j1.eq_or_lt with rfl | j2
      · exact ⟨fun r => K.laws.between (A.reaches x (XP x hx).le _ (Pf y hy) r) xy.le (yH y hy),
          fun r => K.laws.between (A.reaches x (XP x hx).le y (PQ.trans_le (yQ y hy).1) r) ((XP x hx).trans (Pf y hy)).le
            ((fQ y hy).le.trans (F.QH K))⟩
      · exact iff_of_false (fun r => A.cut x (XP x hx).le _ (Pf y hy) (K.down j2 jn r))
          (fun r => A.cut x (XP x hx).le y (PQ.trans_le (yQ y hy).1) (K.down j2 jn r))
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact ((((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))).elim
    · rw [fY x hx, fY y hy]
      have cxy : c x < c y := (add_lt_add_iff_left Q).1 (by rw [ec x hx, ec y hy]; exact xy)
      obtain ⟨cx, ex⟩ := Geo.coord K (clt x hx)
      obtain ⟨cy, ey⟩ := Geo.coord K (clt y hy)
      have lt := Geo.coord_lt K cxy
      have tr : ∀ {y}, y ∈ Y → Co L ξ L (c y / L) (c y % L) → Co L' ξ L' (c y / L) (c y % L) := fun hy h => by
        have ml := (hb _ hy).trans_lt bL'
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl ⟨h, ml⟩
        · exact Or.inr ⟨h, ml⟩
      have plt : p x < p y := by
        show Q' + L' * (c x / L) + c x % L < Q' + L' * (c y / L) + c y % L
        rcases lt with l | ⟨l, l'⟩
        · rw [add_assoc, add_assoc, add_lt_add_iff_left]
          exact (((add_lt_add_iff_left _).2 ((hb x hx).trans_lt bL')).trans_le (mul_lt_mul_L l)).trans_le le_self_add
        · rw [l]; exact (add_lt_add_iff_left _).2 l'
      refine ⟨(add_lt_add_iff_left _).2 plt, fun j j1 jn => ?_⟩
      have key := Geo.pair_iff K K' (G L) (G' L') cx cy (tr hx cx) (tr hy cy) lt
        (by rw [add_assoc, ey, ec y hy]; exact yH y hy) ((ptop y hy).trans topH') j1 jn
      rw [add_assoc, add_assoc Q, ex, ey, ec x hx, ec y hy] at key
      rw [A.shift _ _ (p0 x) plt.le j j1 jn]
      exact key.symm
end step

local notation "R₃" => canon (· ≤ 3) false
local notation "C" => coreBoundN 3
local notation "w" => lhB R₃ C
local notation "k" => kappaB R₃ C
variable {ζ ξ i j d : O}

/-- The point `Q + L ζ + w (lastE ζ)`. -/
noncomputable def cap (ζ i : O) : O := k i * ω ^ ζ + wid (k i) w ζ

def Sup (ζ : O) : Prop := ∀ i, i < canonicalAnswer 3 → ζ < i → Lev ζ i →
  Cofp R₃ 3 (k i) (w i) (k i * ω ^ ζ) (Cnt R₃ 3 w i ζ) ∧ Full R₃ 3 (k i) (w i) w (k i * ω ^ ζ) ζ

theorem lastE_lt (h : ζ < i) : lastE ζ < i := (lastE_le ζ).trans_lt h

theorem tail_reach (p : 0 < ζ) (U : Sup ζ) (d : O) : ∀ {i}, d < i → i < canonicalAnswer 3 → ζ < i → MarkDepth (Lev ζ) d i →
    R₃ 1 (k i * ω ^ ζ) (cap ζ i + w d) := by
  have one : (1 : ℕ) ≤ 3 := by decide
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro i di hi ζi D
    have E := (markDepth_mark D).eps p
    have K := ctx hi E
    obtain ⟨F, G⟩ := U i hi ζi (markDepth_mark D)
    have FS := G.after K p (lastE_lt ζi)
    have cr : R₃ 1 (k i * ω ^ ζ) (cap ζ i) := (G _).capReach K p (lastE_lt ζi)
    rcases eq_zero_or_pos d with rfl | d0
    · rw [K.w0, add_zero]; exact cr
    by_cases suc : ∃ t, d = t + 1
    · obtain ⟨t, rfl⟩ := suc
      have td : t < t + 1 := lt_add_one t
      have ti := td.trans di
      rw [lhB_succ_exact h3 (by decide) (coreBoundN_add_indecomp one) (ix (di.trans hi)), ← add_assoc]
      refine reflect K F G (lastE_lt ζi) (K.wL _ ti) (ih t td ti hi ζi (markDepth_mono D td.le)) fun b bL => ?_
      obtain ⟨a, ai, ba⟩ := w_sup hi (eps_limit E) bL
      obtain ⟨j, aj, ji, Dj⟩ := markDepth_cofinal D td (max_lt ai (max_lt ti ζi))
      have hj := ji.trans hi
      have tj : t < j := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt aj
      have ζj : ζ < j := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt aj
      have Kj := ctx hj ((markDepth_mark Dj).eps p)
      obtain ⟨Fj, Gj⟩ := U j hj ζj (markDepth_mark Dj)
      have top : cap ζ j + w t ≤ w j := Kj.greatest _ (rowsN_trans h3 le_rfl one
        (Kj.laws.between Kj.one Fj.LQ.le (Fj.QH Kj)) (ih t td tj hj ζj Dj))
      exact ⟨k j, w j, j, k j * ω ^ ζ, ba.trans (wk ((le_max_left _ _).trans_lt aj) hj), Kj, Gj, top, top.trans_lt (wk ji hi)⟩
    have dl : Order.IsSuccLimit d := by
      refine Ordinal.isSuccLimit_iff.2 ⟨d0.ne', fun t cov => suc ⟨t, ?_⟩⟩
      rw [← Order.succ_eq_add_one]; exact cov.succ_eq.symm
    have hd := di.trans hi
    have kp : 0 < k d := zero_le.trans_lt (wk d0 hd)
    have rk : R₃ 1 (k i * ω ^ ζ) (cap ζ i + k d) := by
      apply rowsN_closed1 h3 one _ _ (le_self_add.trans le_self_add)
      intro q qq
      rcases lt_or_ge q (cap ζ i) with l | l
      · exact ⟨cap ζ i, l, lt_add_of_pos_right _ kp, cr⟩
      · obtain ⟨a, rfl⟩ := exists_add_of_le l
        obtain ⟨t, td, ht⟩ := w_sup hd dl ((add_lt_add_iff_left _).1 qq)
        exact ⟨cap ζ i + w t, (add_lt_add_iff_left _).2 ht, (add_lt_add_iff_left _).2 (wk td hd),
          ih t td (td.trans di) hi ζi (markDepth_mono D td.le)⟩
    exact rowsN_trans h3 le_rfl one rk ((FS.shift _ _ (kappaB_le_lhB h3 one) 1 le_rfl one).2 (kappaB_spec h3 one (ix hd)).2.1)

theorem cap_reach_le (p : 0 < ζ) (U : Sup ζ) (hi : i < canonicalAnswer 3) (ζi : ζ < i) (V : Lev ζ i) {b : O}
    (r : R₃ 1 (k i * ω ^ ζ) b) : b ≤ w i := by
  have K := ctx hi (V.eps p)
  obtain ⟨F, _⟩ := U i hi ζi V
  exact K.greatest _ (rowsN_trans h3 le_rfl K.n1 (K.laws.between K.one F.LQ.le (F.QH K)) r)

/-- The lower half of the law. -/
theorem lower (p : 0 < ζ) (U : Sup ζ) (di : d < i) (hi : i < canonicalAnswer 3) (ζi : ζ < i) (D : MarkDepth (Lev ζ) d i) :
    cap ζ i + w d ≤ w i := cap_reach_le p U hi ζi (markDepth_mark D) (tail_reach p U d di hi ζi D)

theorem absorb (p : 0 < ζ) (U : Sup ζ) (hi : i < canonicalAnswer 3) (ζi : ζ < i) (D : MarkDepth (Lev ζ) i i) :
    cap ζ i + w i = w i := by
  have one : (1 : ℕ) ≤ 3 := by decide
  have E := (markDepth_mark D).eps p
  have K := ctx hi E
  obtain ⟨F, G⟩ := U i hi ζi (markDepth_mark D)
  have FS := G.after K p (lastE_lt ζi)
  have rk : R₃ 1 (k i * ω ^ ζ) (cap ζ i + k i) := by
    apply rowsN_closed1 h3 one _ _ (le_self_add.trans le_self_add)
    intro q qq
    rcases lt_or_ge q (cap ζ i) with l | l
    · exact ⟨cap ζ i, l, lt_add_of_pos_right _ K.base.pos, (G _).capReach K p (lastE_lt ζi)⟩
    · obtain ⟨a, rfl⟩ := exists_add_of_le l
      obtain ⟨t, ti, ht⟩ := w_sup hi (eps_limit E) ((add_lt_add_iff_left _).1 qq)
      exact ⟨cap ζ i + w t, (add_lt_add_iff_left _).2 ht, (add_lt_add_iff_left _).2 (wk ti hi),
        tail_reach p U t ti hi ζi (markDepth_mono D ti.le)⟩
  refine le_antisymm (cap_reach_le p U hi ζi (markDepth_mark D) (rowsN_trans h3 le_rfl one rk ?_)) le_add_self
  exact (FS.shift _ _ (kappaB_le_lhB h3 one) 1 le_rfl one).2 K.one

theorem prin_mul (K : Ctx R₃ 3 (k i) (w i) w i) (ζ : O) : ∀ a < k i * ω ^ ζ, ∀ b < k i * ω ^ ζ, a + b < k i * ω ^ ζ := by
  obtain ⟨x, hx⟩ : k i ∈ Set.range (ω ^ · : O → O) := by
    have h : IsPrincipal (· + ·) (k i) := fun a b ha hb => K.prin a ha b hb
    exact (isPrincipal_add_iff_zero_or_omega0_opow.1 h).resolve_left K.base.pos.ne'
  intro a ha b hb
  have e : k i * ω ^ ζ = ω ^ (x + ζ) := by rw [← hx, opow_add]
  rw [e] at ha hb ⊢
  exact isPrincipal_add_omega0_opow _ ha hb

/-- The complete geometry of every level at every wall of that level. -/
theorem supply (ζ : O) : 0 < ζ → Sup ζ := by
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro p i hi ζi V
    have E := V.eps p
    have K := ctx hi E
    have hH : HardWall R₃ (w i) := lhB_wall (ix hi)
    have Lp := K.base.pos
    have pr := prin_mul K ζ
    have mlt : ∀ {a b : O}, a < b → k i * a < k i * b := fun h => (mul_lt_mul_iff_right₀ Lp).2 h
    have one : (1 : O) < ω ^ ζ := by simpa using (opow_lt_opow_iff_right one_lt_omega0).2 p
    have LQ : k i < k i * ω ^ ζ := by simpa using mlt one
    -- one period for each lower level
    have per : ∀ ξ < ζ, ∃ P, k i * ω ^ ξ ≤ P ∧ P < k i * ω ^ ζ ∧ Per R₃ 3 (k i) (w i) P ∧ Cnt R₃ 3 w i (ξ + 1) P ∧
        ∃ A, Full R₃ 3 (k i) (w i) w A ξ ∧ A + k i * (ξ + 1) < k i * ω ^ ζ := by
      intro ξ l
      have x1 : ξ + 1 < ω ^ ζ := isPrincipal_add_omega0_opow ζ ((right_le_opow ξ one_lt_omega0).trans_lt
        ((opow_lt_opow_iff_right one_lt_omega0).2 l)) one
      rcases eq_zero_or_pos ξ with rfl | ξ0
      · exact ⟨k i, by simp, LQ, Per.first K hH, by simpa using Cnt.first K, k i, fun B => Geo.first K hH B,
          pr _ LQ _ (mlt x1)⟩
      have ξi := l.trans ζi
      have U := ih ξ l ξ0
      have Vξ := V.mono l.le
      obtain ⟨F, G⟩ := U i hi ξi Vξ
      have abs := absorb ξ0 U hi ξi ((lev_self ξ0 Vξ).2 (V ξ l))
      obtain ⟨X, Y⟩ := next_period K F ξ0 ξi G abs
      have Q1 : k i * ω ^ ξ < k i * ω ^ ζ := mlt ((opow_lt_opow_iff_right one_lt_omega0).2 l)
      exact ⟨_, le_self_add, pr _ Q1 _ ((wid_lt K (lastE_lt ξi)).trans (mlt x1)), X, Y, _, G, pr _ Q1 _ (mlt x1)⟩
    have F : Cofp R₃ 3 (k i) (w i) (k i * ω ^ ζ) (Cnt R₃ 3 w i ζ) := by
      refine ⟨LQ, pr, fun b hb => ?_⟩
      have ll : Order.IsSuccLimit ((ω : O) ^ ζ) := isSuccLimit_opow_left isSuccLimit_omega0 p.ne'
      obtain ⟨c, hc, bc⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit ll).1 hb
      obtain ⟨ξ, l, m, cm⟩ := (lt_omega0_opow p.ne').1 hc
      obtain ⟨P, lP, PQ, X, Y, _⟩ := per ξ l
      refine ⟨P * ((m + 1 : ℕ) : O), ?_, ?_, X.mul K m, (Y.mul K X m).mono (Order.add_one_le_of_lt l)⟩
      · calc b < k i * c := bc
          _ ≤ k i * (ω ^ ξ * m) := mul_le_mul_right cm.le _
          _ = k i * ω ^ ξ * m := (mul_assoc _ _ _).symm
          _ ≤ P * m := mul_le_mul_left lP _
          _ ≤ P * ((m + 1 : ℕ) : O) := mul_le_mul_right (by exact_mod_cast Nat.le_succ m) _
      · clear bc cm
        induction m with
        | zero => simpa using PQ
        | succ m ihm => rw [mul_succ_right P (m + 1)]; exact pr _ ihm _ PQ
    refine ⟨F, full_level K F p ζi fun ξ l => ?_⟩
    obtain ⟨_, _, _, _, _, h⟩ := per ξ l
    exact h

#print axioms reflect
#print axioms tail_reach
#print axioms absorb
#print axioms supply
end LogicUnity.CrossRepo.RoadWalls3Law

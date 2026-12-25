import LogicUnity.CrossRepo.RoadWalls3LawReach

/-! The law for the walls of pure order 3, part 3.
**`law`**: let `i` be the number of a wall, `0 < ζ < i`, `i` a value of `φ_ζ` of exact depth `d < i`. Then
`w i = k i · ω^ζ + k i · ζ + w (lastE ζ) + w d`.
The upper bound: the finite set that shows `ζ` targets of `Q = k i · ω^ζ`, a copy of the least pattern of `w c` above `Q`, and after the last
target a copy of the least pattern of `w d`, has a least top `W`; `W` is a wall `w j`, `j ≤ i`. If `j < i`, then `c < j`; `c` is chosen so
that `j` has a lower level or a lower depth, and the law for `j` leaves no room for the image of the set (`no_shift`, `not_below`).
`law_phi`: the same for `i = φ_ζ x`, where `d = lastE x`. `cases_all`: every number is `0`, a sum, a power of `ω`, of this form, or strongly
critical. -/
namespace LogicUnity.CrossRepo.RoadWalls3Law
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWallsPositiveCode Walls3GlobalBoundBarrier Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof
open RoadWalls3Levels RoadWalls3Values
open RnCarlsonRecurrence (exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open scoped Ordinal
open Classical

local notation "R₃" => canon (· ≤ 3) false
local notation "C" => coreBoundN 3
local notation "w" => lhB R₃ C
local notation "k" => kappaB R₃ C
variable {ζ ξ i j d c : O}

/-- A least image cannot be shifted down. -/
theorem no_shift {F : Finset O} {f : O → O} {Q V W A r : O} (P : Pres R₃ 3 F f) (VF : V ∈ F) (low : ∀ s ∈ F, Q ≤ s) (top : ∀ s ∈ F, s ≤ V)
    (QF : Q ∈ F) (fV : f V = W) (min : ∀ g, Pres R₃ 3 F g → W ≤ g V) (eW : W = A + r) (rW : r < W) (Ax : A ≤ f Q)
    (sh : ∀ a b, f Q ≤ A + a → a ≤ b → A + b ≤ W → ∀ j, 1 ≤ j → j ≤ 3 → R₃ j (A + a) (A + b) → R₃ j a b) : False := by
  have ge : ∀ s ∈ F, A + (f s - A) = f s := fun s hs => Ordinal.add_sub_cancel_of_le (Ax.trans (P.le QF hs (low s hs)))
  have mono : ∀ s ∈ F, ∀ u ∈ F, s < u → f s - A < f u - A := fun s hs u hu l =>
    (add_lt_add_iff_left A).1 (by rw [ge s hs, ge u hu]; exact P.mono s hs u hu l)
  have := min (fun s => f s - A) ⟨mono, fun s hs u hu l j j1 jn r => by
    refine sh _ _ ?_ (mono s hs u hu l).le ?_ j j1 jn ?_
    · rw [ge s hs]; exact P.le QF hs (low s hs)
    · rw [ge u hu, ← fV]; exact P.le hu VF (top u hu)
    · rw [ge s hs, ge u hu]; exact P.rel s hs u hu l j j1 jn r⟩
  refine this.not_gt ?_
  show f V - A < W
  rw [fV]
  conv_lhs => rw [eW, Ordinal.add_sub_cancel]
  exact rW

/-- The law for the wall `j`, at level `ζ` and depth `d`. -/
def LawAt (j : O) : Prop := ∀ ζ d, 0 < ζ → ζ < j → Lev ζ j → d < j → MarkDepth (Lev ζ) d j → ¬ MarkDepth (Lev ζ) (d + 1) j →
  w j = cap ζ j + w d

/-- The image of the set is not topped by a wall `w j` with `c < j`, if `j` does not have level `ζ` and depth `d`. -/
theorem not_below {F S : Finset O} {f : O → O} {Q T V q : _} {E : PosDemand 3 q} {u : Fin (q + 1) → O} (P : Pres R₃ 3 F f) (p : 0 < ζ)
    (hj : j < canonicalAnswer 3) (ζj : ζ < j) (dj : d < j) (gap : ¬ MarkDepth (Lev ζ) d j) (law : LawAt j)
    (VF : V ∈ F) (low : ∀ s ∈ F, Q ≤ s) (top : ∀ s ∈ F, s ≤ V) (SF : S ⊆ F) (hS : Real R₃ 3 w ζ Q S) (TF : T ∈ F) (ST : ∀ s ∈ S, s ≤ T)
    (hE : IsPosMinOf R₃ 3 q E (w d)) (uF : ∀ a, u a ∈ F) (uT : Placed R₃ 3 q E T u) (ul : u (Fin.last q) = V) (one : R₃ 1 Q V) (QV : Q < V)
    (fV : f V = w j) (min : ∀ g, Pres R₃ 3 F g → w j ≤ g V) : False := by
  have hn : (1 : ℕ) ≤ 3 := by decide
  have QS := hS.mem
  have QF := SF QS
  have L1 := rowsN_laws1 h3 hn
  have r1 : R₃ 1 (f Q) (w j) := fV ▸ P.rel Q QF V VF QV 1 le_rfl hn one
  have xW : f Q < w j := fV ▸ P.mono Q QF V VF QV
  have hS' : Real R₃ 3 w ζ (f Q) (S.image f) := hS.map h3 (fun s hs t ht => P.mono s (SF hs) t (SF ht))
    (fun s hs t ht => P.rel s (SF hs) t (SF ht)) (by decide)
  obtain ⟨t, xt, two⟩ := hS'.target p
  have j0 : 0 < j := zero_le.trans_lt dj
  obtain ⟨γ, α, ej, pj⟩ := exists_add_opow_last j j0
  have γj : γ < j := by
    conv_rhs => rw [ej]
    exact lt_add_of_pos_right _ (opos α)
  rcases pj.lt_or_eq with l | l
  · -- `j` is a sum
    have γx : w γ < f Q := by
      by_contra c
      exact lhB_wall (ix (γj.trans hj)) (f Q) (not_lt.1 c) (w j) (w_mono γj hj) r1
    refine no_shift P VF low top QF fV min (A := w γ) (r := w (ω ^ α)) ?_ (w_mono l hj) γx.le fun a b _ ab _ j j1 jn r =>
      (hardWall_shiftN h3 (by decide) (lhB_wall (ix (γj.trans hj))) ab j1 jn).1 r
    conv_lhs => rw [ej]
    exact lhB_add h3 (by decide) (coreBoundN_add_indecomp hn) (ix (γj.trans hj)) (ix (l.trans hj))
  have spec := kappaB_spec h3 hn (ix hj)
  have kx : k j < f Q ∨ f Q < k j := by
    rcases lt_trichotomy (f Q) (k j) with h | h | h
    · exact Or.inr h
    · exact (Walls3LaneMin1Source.not_min1_of_rowTwo h3 (by decide) xt two (h ▸ spec.1)).elim
    · exact Or.inl h
  have kx : k j < f Q := kx.resolve_right fun h => spec.1 _ h (L1.between r1 h.le (kappaB_le_lhB h3 hn))
  rcases (right_le_opow α one_lt_omega0).lt_or_eq with h | h
  · -- `j` is a power of `ω`, no epsilon number
    have αj : α < j := by rw [← l]; exact h
    have rc := sum_law (c := 0) (b := α) (by rw [zero_add, l]; exact hj)
    rw [zero_add, l] at rc
    exact no_shift P VF low top QF fV min rc (w_mono αj hj) kx.le fun a b xa ab _ j j1 jn r =>
      (min1_shiftN_iff h3 (by decide) spec.1 (by
        have := kx.trans_le xa
        simpa using this) ab j1 jn).1 r
  -- `j` is an epsilon number
  have e : ω ^ j = j := by rw [← l, ← h, ← h]
  have K := ctx hj e
  obtain ⟨ζ', ζ0, le, V', m, mj, D, N, lt⟩ : ∃ ζ', 0 < ζ' ∧ ζ' ≤ ζ ∧ Lev ζ' j ∧ ∃ m < j, MarkDepth (Lev ζ') m j ∧
      ¬ MarkDepth (Lev ζ') (m + 1) j ∧ (ζ' = ζ → m < d) := by
    by_cases V : Lev ζ j
    · obtain ⟨m, md, D, N⟩ := markDepth_below V gap
      exact ⟨ζ, p, le_rfl, V, m, md.trans dj, D, N, fun _ => md⟩
    · obtain ⟨ξ, ξl, hξ⟩ : ∃ ξ < ζ, veblen ξ j ≠ j := by
        unfold Lev at V; push Not at V; exact V
      obtain ⟨ζ', ζ0, le, V', ne⟩ := level_exists e hξ
      obtain ⟨m, mj, D, N⟩ := markDepth_below V' fun h => ne ((lev_self ζ0 V').1 h)
      exact ⟨ζ', ζ0, le.trans ξl.le, V', m, mj, D, N, fun h => ((le.trans_lt ξl).ne h).elim⟩
  have ζ'j := le.trans_lt ζj
  have eq := law ζ' m ζ0 ζ'j V' mj D N
  obtain ⟨Co', G⟩ := supply ζ' ζ0 j hj ζ'j V'
  have FS := G.after K ζ0 (lastE_lt ζ'j)
  have capW : cap ζ' j ≤ w j := by rw [eq]; exact le_self_add
  have Qcap : k j * ω ^ ζ' ≤ cap ζ' j := le_self_add
  rcases lt_trichotomy (f Q) (k j * ω ^ ζ') with x | x | x
  · obtain ⟨P', xP, PQ, _, Y⟩ := Co'.per _ x
    exact Y _ xP.le _ (PQ.trans_le (Qcap.trans capW)) r1 ζ le ζj _ hS'
  · rw [x] at hS'
    obtain ⟨l1, s, hs, cs⟩ := hS'.low K G ζ'j ζj
    have eζ := le_antisymm le l1
    subst eζ
    obtain ⟨s', s'S, rfl⟩ := Finset.mem_image.1 hs
    have cT : cap ζ' j ≤ f T := cs.trans (P.le (SF s'S) TF (ST s' s'S))
    have B := uT.map h3 TF uF P.mono P.rel
    have B' : Placed R₃ 3 q E (cap ζ' j) (fun a => f (u a)) :=
      ⟨B.sat, fun a => cT.trans (B.ge a), fun a b r dd ab => cT.trans_lt (B.src a b r dd ab)⟩
    have := B'.back h3 hE fun a b _ ab _ j j1 jn r => (FS.shift a b ab j j1 jn).1 r
    rw [ul, fV, eq, add_le_add_iff_left] at this
    exact this.not_gt (w_mono (lt rfl) (dj.trans hj))
  rcases lt_or_ge (cap ζ' j) (f Q) with x' | x'
  · refine no_shift P VF low top QF fV min eq (w_mono mj hj) x'.le fun a b _ ab _ j j1 jn r => (FS.shift a b ab j j1 jn).1 r
  have Wc : w j ≤ cap ζ' j := by
    by_contra c
    exact (G (k j)).out K ζ0 (lastE_lt ζ'j) _ x x' _ (not_le.1 c) r1
  have eW : w j = k j * ω ^ ζ' + k j * ζ' + w (lastE ζ') := by
    rw [le_antisymm Wc capW, cap, wid, add_assoc]
  have lo : k j * ω ^ ζ' + k j * ζ' ≤ f Q := by
    by_contra c
    exact (G 0).cut ζ' le_rfl _ x (not_le.1 c) _ (by rw [eW]; exact le_self_add) r1
  rcases lo.lt_or_eq with lo' | lo'
  · refine no_shift P VF low top QF fV min eW (w_mono (lastE_lt ζ'j) hj) lo fun a b xa ab _ j j1 jn r =>
      ((G (b + 1)).shift ζ' a b (Or.inr ⟨rfl, lt_add_one _⟩) ?_ ab j j1 jn).1 r
    have := lo'.trans_le xa
    simpa using this
  · obtain ⟨b, rfl⟩ := exists_add_of_le xt.le
    rw [← lo'] at two xt
    exact (G (b + 1)).dead2 ζ' b ζ0 (Or.inr ⟨rfl, lt_add_one _⟩) (by simpa using xt) two

/-- **The law for the walls of pure order 3.** -/
theorem law_at (i : O) : i < canonicalAnswer 3 → LawAt i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi ζ d p ζi V di D N
    have K := ctx hi (V.eps p)
    have U := supply ζ p
    obtain ⟨Co', G⟩ := U i hi ζi V
    have FS := G.after K p (lastE_lt ζi)
    have G0 := G (k i)
    have reach := tail_reach p U d di hi ζi D
    have bound := lower p U di hi ζi D
    refine le_antisymm ?_ bound
    obtain ⟨b, bi, gap⟩ := markDepth_gap D N
    let c := max b (max d ζ)
    have ci : c < i := max_lt bi (max_lt di ζi)
    obtain ⟨m, Dc, ⟨v, vs, vl⟩, least⟩ := wval (ci.trans hi)
    obtain ⟨q, E, hE⟩ := wval (di.trans hi)
    obtain ⟨u, us, ul⟩ := hE.1
    obtain ⟨S, hS, Slow⟩ := exists_real K G0 ζi
    set Q := k i * ω ^ ζ with hQ
    have vL : ∀ a, 1 + v a < k i := fun a => K.base.one_add_lt (((vs.1.monotone (Fin.le_last a)).trans_eq vl).trans_lt (K.wL _ ci))
    have eT : Q + wid (k i) w ζ = cap ζ i := rfl
    have L1 : Q + k i ≤ cap ζ i := by
      rw [← eT, add_le_add_iff_left, wid]
      refine le_trans ?_ le_self_add
      simpa using mul_le_mul_right (Order.one_le_iff_pos.2 p) (k i)
    -- the finite set
    let V := cap ζ i + w d
    let F : Finset O := S ∪ (insert (cap ζ i) (Finset.univ.image fun a => cap ζ i + u a) ∪ Finset.univ.image fun a => Q + (1 + v a))
    have mS : S ⊆ F := Finset.subset_union_left
    have mT : cap ζ i ∈ F := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have mu : ∀ a, cap ζ i + u a ∈ F := fun a => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
    have mv : ∀ a, Q + (1 + v a) ∈ F := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    have VF : V ∈ F := by have := mu (Fin.last q); rwa [ul] at this
    have vV : ∀ a, Q + (1 + v a) < V := fun a => (((add_lt_add_iff_left Q).2 (vL a)).trans_le L1).trans_le le_self_add
    have cases : ∀ s ∈ F, Q ≤ s ∧ s ≤ V := by
      intro s hs
      rcases Finset.mem_union.1 hs with h | h
      · exact ⟨hS.ge s h, (Slow s h).trans le_self_add⟩
      rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact ⟨le_self_add, le_self_add⟩
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h
          exact ⟨le_self_add.trans le_self_add, (add_le_add_iff_left _).2 ((us.1.monotone (Fin.le_last a)).trans_eq ul)⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h
        exact ⟨le_self_add, (vV a).le⟩
    obtain ⟨W, WP, WV, ⟨f, Pf, fV⟩, min⟩ := exists_least (R := R₃) (n := 3) F VF fun s hs => (cases s hs).2
    refine le_trans ?_ WV
    by_contra c'
    have Wi := not_le.1 c'
    have wall := signedMinSet_subset_hardWall h3 (by decide) (posMinSet_subset_signedMinSet R₃ 3 WP)
    obtain ⟨j, hj, ej⟩ := exists_index_of_mem_wallsBelow (rows := R₃) (B := C) ⟨Wi.trans (lhB_lt_B (ix hi)), wall⟩
    subst ej
    have ji : j < i := by
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with l | rfl
      · exact (lhB_strictMono l hj).not_gt Wi
      · exact lt_irrefl _ Wi
    have hj' := ji.trans hi
    have cj : c < j := by
      have sat : SatPos R₃ 3 m Dc fun a => f (Q + (1 + v a)) := by
        refine ⟨fun a b ab => Pf.mono _ (mv a) _ (mv b) ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (vs.1 ab))), fun a b r dd => ?_⟩
        have rel := vs.2 a b r dd
        have le := rowsN_le h3 (by omega) rel
        rcases le.lt_or_eq with l | l
        · refine Pf.rel _ (mv a) _ (mv b) ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 l)) _ (by omega) (by omega) ?_
          have := G0.shift 0 (1 + v a) (1 + v b) (Or.inl ⟨p, vL b⟩) (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 le)
            (r.val + 1) (by omega) (by omega)
          rw [mul_zero, add_zero] at this
          exact this.2 ((hardWall_shiftN h3 (by decide) K.base.wall_one le (by omega) (by omega)).2 rel)
        · show R₃ _ (f (Q + (1 + v a))) (f (Q + (1 + v b)))
          rw [l]; exact rowsN_refl h3 (by omega) _
      have h1 := (least _ sat).trans_lt (fV ▸ Pf.mono _ (mv (Fin.last m)) _ VF (vV _))
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with l | l
      · exact (w_mono l (ci.trans hi)).not_gt h1
      · rw [l] at h1; exact lt_irrefl _ h1
    have dj : d < j := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt cj
    have ζj : ζ < j := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt cj
    have pl : Placed R₃ 3 q E (cap ζ i) fun a => cap ζ i + u a := by
      refine ⟨⟨fun a b ab => (add_lt_add_iff_left _).2 (us.1 ab), fun a b r dd => ?_⟩, fun a => le_self_add, fun a b r dd ab => ?_⟩
      · have rel := us.2 a b r dd
        exact (FS.shift _ _ (rowsN_le h3 (by omega) rel) _ (by omega) (by omega)).2 rel
      · exact lt_add_of_pos_right _ (strict_row_source_isLimit h3 (j := r.val + 1) (by omega) (by omega) (us.1 ab) (us.2 a b r dd)).bot_lt
    exact not_below Pf p hj' ζj dj (gap j ((le_max_left _ _).trans_lt cj) ji) (ih j ji hj') VF (fun s hs => (cases s hs).1)
      (fun s hs => (cases s hs).2) mS hS mT Slow hE mu pl (congrArg _ ul) reach
      ((lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)).trans (vV 0)) fV min

theorem law (hi : i < canonicalAnswer 3) (p : 0 < ζ) (ζi : ζ < i) (di : d < i) (D : MarkDepth (Lev ζ) d i) (N : ¬ MarkDepth (Lev ζ) (d + 1) i) :
    w i = k i * ω ^ ζ + k i * ζ + w (lastE ζ) + w d := by
  rw [law_at i hi ζ d p ζi (markDepth_mark D) di D N, cap, wid]; simp only [add_assoc]

/-- The law for the number `φ_ζ x`: here the depth is the last exponent of `x`. -/
theorem law_phi {x : O} (p : 0 < ζ) (hζ : ζ < veblen ζ x) (hx : x < veblen ζ x) (hi : veblen ζ x < canonicalAnswer 3) :
    w (veblen ζ x) = k (veblen ζ x) * ω ^ ζ + k (veblen ζ x) * ζ + w (lastE ζ) + w (lastE x) :=
  law hi p hζ ((lastE_le x).trans_lt hx) (depth_exact p x).1 (depth_exact p x).2

/-- Every number has a law, or it is strongly critical. -/
theorem cases_all (i : O) : i = 0 ∨ (∃ γ α, i = γ + ω ^ α ∧ α < i) ∨ (∃ ζ x, 0 < ζ ∧ ζ < i ∧ x < i ∧ veblen ζ x = i) ∨ veblen i 0 = i := by
  rcases eq_zero_or_pos i with h | h
  · exact Or.inl h
  obtain ⟨γ, _, eq⟩ := lastE_spec h
  rcases (lastE_le i).lt_or_eq with l | l
  · exact Or.inr (Or.inl ⟨γ, _, eq, l⟩)
  have e : ω ^ i = i := by
    refine le_antisymm ?_ (right_le_opow i one_lt_omega0)
    conv_rhs => rw [eq, l]
    exact le_add_self
  by_cases s : ∃ ξ < i, veblen ξ i ≠ i
  · obtain ⟨ξ, ξi, hξ⟩ := s
    obtain ⟨ζ, p, le, V, ne⟩ := level_exists e hξ
    obtain ⟨x, hx⟩ := (lev_range p i).1 V
    refine Or.inr (Or.inr (Or.inl ⟨ζ, x, p, le.trans_lt ξi, ?_, hx⟩))
    refine lt_of_le_of_ne (hx ▸ right_le_veblen ζ x) fun h => ne ?_
    rw [h] at hx; exact hx
  · push Not at s
    obtain ⟨x, hx⟩ := (lev_range h i).1 s
    refine Or.inr (Or.inr (Or.inr (le_antisymm ?_ (left_le_veblen i 0))))
    conv_rhs => rw [← hx]
    exact (isNormal_veblen i).strictMono.monotone zero_le

#print axioms law
#print axioms law_phi
#print axioms cases_all
end LogicUnity.CrossRepo.RoadWalls3Law

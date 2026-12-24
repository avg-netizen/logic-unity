import LogicUnity.CrossRepo.RoadWeakBaseRcmBlk

/-!
# WEAK BASE, covering by the rows, part 8: the tree is read from the rows of a source, in every model of RCA₀

* `good_fac`: the five rows of the seed.
* `good_mv`: the rows of a move: the operands from regions, the kids from `blks`.
* **`rea_good`**: for a notation e that is printable at the base i, the tree `th i e` is read from the rows of `rea i e`, from the last piece that names the first row.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k l m n o p q r s t e f h x y z a b c d v w u T W P Q A Z C E : 𝔐.N} {G : 𝔐.N → 𝔐.N}

/-! ### The seed -/

theorem nu_s (n : ℕ) : (nu (n + 1) : 𝔐.N) = nu n + 1 := by simp only [nu]
theorem nth_li (a : 𝔐.N) (l : List 𝔐.N) : nth (li (a :: l)) 0 = a ∧ ∀ i, nth (li (a :: l)) (i + 1) = nth (li l) i := by
  rw [li]; exact ⟨nth_zero _ _, fun i => nth_succ _ _ _⟩
theorem fac_pl : pl fac (nu 4 : 𝔐.N) = row [0, 1, nu 2, nu 3, nu 4, nu 5] (nu 3) ∧ pl fac (nu 5 : 𝔐.N) = row [nu 3, nu 4, nu 5, nu 6] 1 ∧ pl fac (nu 6 : 𝔐.N) = row [nu 3, nu 4, nu 5, nu 6, nu 7] (nu 2) ∧
    pl fac (nu 7 : 𝔐.N) = row [nu 5, nu 6, nu 7, nu 8] 1 ∧ pl fac (nu 8 : 𝔐.N) = row [0, 1, nu 2, nu 6, nu 8, nu 9] (nu 3) := by
  have h5 : (nu 5 : 𝔐.N) = nu 4 + (0 + 1) := by simp only [nu]; ring
  have h6 : (nu 6 : 𝔐.N) = nu 4 + (0 + 1 + 1) := by simp only [nu]; ring
  have h7 : (nu 7 : 𝔐.N) = nu 4 + (0 + 1 + 1 + 1) := by simp only [nu]; ring
  have h8 : (nu 8 : 𝔐.N) = nu 4 + (0 + 1 + 1 + 1 + 1) := by simp only [nu]; ring
  have h4 : (nu 4 : 𝔐.N) = nu 4 + 0 := (RCA0.add_zero _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [h4]
    rw [pl_add, fac, (nth_li _ _).1]
  · conv_lhs => rw [h5]
    rw [pl_add, fac, (nth_li _ _).2, (nth_li _ _).1]
  · conv_lhs => rw [h6]
    rw [pl_add, fac, (nth_li _ _).2, (nth_li _ _).2, (nth_li _ _).1]
  · conv_lhs => rw [h7]
    rw [pl_add, fac, (nth_li _ _).2, (nth_li _ _).2, (nth_li _ _).2, (nth_li _ _).1]
  · conv_lhs => rw [h8]
    rw [pl_add, fac, (nth_li _ _).2, (nth_li _ _).2, (nth_li _ _).2, (nth_li _ _).2, (nth_li _ _).1]
theorem fac_le (h : nu 4 ≤ y) (l : y < slo (fac : 𝔐.N)) : y = nu 4 ∨ y = nu 5 ∨ y = nu 6 ∨ y = nu 7 ∨ y = nu 8 := by
  rw [slo, leng_fac] at l
  obtain ⟨i, rfl⟩ := exists_add_of_le h
  have l : i < nu 4 + 1 := by simp only [nu] at *; mo
  rcases (lt_succ_le _ _).mp l |>.lt_or_eq with l | rfl
  · rcases lt4 l with rfl | rfl | rfl | rfl
    · exact .inl (RCA0.add_zero _)
    · exact .inr (.inl (nu_s 4).symm)
    · exact .inr (.inr (.inl (by simp only [nu]; ring)))
    · exact .inr (.inr (.inr (.inl (by simp only [nu]; ring))))
  · exact .inr (.inr (.inr (.inr (by simp only [nu]; ring))))
theorem good_fac (h : 𝔐.N) : Good fac h (atom (1 + 1)) := by
  obtain ⟨p4, p5, p6, p7, p8⟩ := fac_pl (𝔐 := 𝔐)
  have n30 : (nu 3 : 𝔐.N) ≠ 0 := nu3_ne
  have n50 : (nu 5 : 𝔐.N) ≠ 0 := nu_ne (j := 0) (by decide)
  have lt {i j : ℕ} (h : i < j) : (nu i : 𝔐.N) < nu j := nu_lt h
  have sl : slo (fac : 𝔐.N) = nu 9 := by rw [slo, leng_fac]; simp only [nu]; ring
  have r4 : Sh fac (nu 4 : 𝔐.N) = 0 ∧ Nm fac (nu 4 : 𝔐.N) = nu 3 ∧ Fe fac (nu 4 : 𝔐.N) = 0 := by
    rw [Sh, Nm, Fe, p4, nmd, if_pos (fe_row _ _ _), ff_row, fe_row]; exact ⟨shp0 (fe_row _ _ _) (row_ne _), rfl, rfl⟩
  have r5 : Sh fac (nu 5 : 𝔐.N) = 1 ∧ Nm fac (nu 5 : 𝔐.N) = nu 4 ∧ Fe fac (nu 5 : 𝔐.N) = nu 3 := by
    rw [Sh, Nm, Fe, p5, nmd, if_neg (by rw [fe_row]; exact n30), e3_row, if_neg (lt_irrefl _), e2_row, fe_row]
    exact ⟨(shp_row (by rw [fe_row]; exact n30) (row_ne _)).1 (by rw [hd_row]; simp only [li, leng_cons, leng_nil, nu]; exact le_rfl), rfl, rfl⟩
  have r6 : Sh fac (nu 6 : 𝔐.N) = 1 + 1 ∧ Nm fac (nu 6 : 𝔐.N) = nu 5 ∧ Fe fac (nu 6 : 𝔐.N) = nu 3 := by
    rw [Sh, Nm, Fe, p6, nmd, if_neg (by rw [fe_row]; exact n30), e3_row, if_pos (lt (by decide)), fe_row]
    exact ⟨(shp_row (by rw [fe_row]; exact n30) (row_ne _)).2.1 (by rw [hd_row]; simp only [li, leng_cons, leng_nil, nu]), rfl, rfl⟩
  have r7 : Sh fac (nu 7 : 𝔐.N) = 1 ∧ Nm fac (nu 7 : 𝔐.N) = nu 6 ∧ Fe fac (nu 7 : 𝔐.N) = nu 5 := by
    rw [Sh, Nm, Fe, p7, nmd, if_neg (by rw [fe_row]; exact n50), e3_row, if_neg (lt_irrefl _), e2_row, fe_row]
    exact ⟨(shp_row (by rw [fe_row]; exact n50) (row_ne _)).1 (by rw [hd_row]; simp only [li, leng_cons, leng_nil, nu]; exact le_rfl), rfl, rfl⟩
  have r8 : Sh fac (nu 8 : 𝔐.N) = 0 ∧ Nm fac (nu 8 : 𝔐.N) = nu 6 ∧ Fe fac (nu 8 : 𝔐.N) = 0 := by
    rw [Sh, Nm, Fe, p8, nmd, if_pos (fe_row _ _ _), ff_row, fe_row]; exact ⟨shp0 (fe_row _ _ _) (row_ne _), rfl, rfl⟩
  have no : ∀ y, ¬ It (fac : 𝔐.N) y := fun y c => by
    have l := c.lt
    rcases fac_le (ge4 (by rw [c.1]; exact nu4_ne.2.1.symm)) l with rfl | rfl | rfl | rfl | rfl
    · rw [It, r4.1] at c; exact one_ne c.1.symm
    · have := c.2.2; rw [← nu_s 5, r6.1] at this; exact two_ne.1 this
    · rw [It, r6.1] at c; exact two_ne.2 c.1
    · have := c.2.1; rw [r7.2.1, r6.1] at this; exact two_ne.1 this
    · rw [It, r8.1] at c; exact one_ne c.1.symm
  have nle {i j : ℕ} (h : i < j) : ¬ (nu j : 𝔐.N) ≤ nu i := not_le.mpr (nu_lt h)
  refine ⟨⟨by rw [sl]; exact (lt (by decide)).le, r4.1, by rw [r4.2.1]; exact lt (by decide), fun y a l => ?_, fun y a l => ?_, fun y e => ?_, fun y a l => ?_⟩, ⟨r4.2.1, r4.2.2, r5.2.2, fun y l c => ?_, sl.ge⟩, .inr ⟨fun y _ c => no y c.1.1.1, rfl⟩⟩
  · rcases fac_le ((lt (by decide)).le.trans a) l with rfl | rfl | rfl | rfl | rfl
    · exact absurd a (nle (by decide))
    · rw [r5.2.1]; exact ⟨le_rfl, lt (by decide)⟩
    · rw [r6.2.1]; exact ⟨(lt (by decide)).le, lt (by decide)⟩
    · rw [r7.2.1]; exact ⟨(lt (by decide)).le, lt (by decide)⟩
    · rw [r8.2.1]; exact ⟨(lt (by decide)).le, lt (by decide)⟩
  · rcases fac_le ((lt (by decide)).le.trans a) l with rfl | rfl | rfl | rfl | rfl
    · exact absurd a (nle (by decide))
    · rw [r5.1]; exact fun e => absurd e one_ne
    · rw [r6.1]; exact fun e => absurd e two_ne.1
    · rw [r7.1]; exact fun e => absurd e one_ne
    · rw [r8.2.1]; exact fun _ => (lt (by decide)).ne'
  · rw [sl, nu_s 8] at e; rw [add_right_cancel e]; exact r8.1
  · rcases fac_le a l with rfl | rfl | rfl | rfl | rfl
    · rw [r4.2.2]; exact .inl (nu_lt (i := 0) (by decide))
    · rw [r5.2.2]; exact .inl (lt (by decide))
    · rw [r6.2.2]; exact .inl (lt (by decide))
    · rw [r7.2.2]; exact .inr ⟨lt (by decide), lt (by decide)⟩
    · rw [r8.2.2]; exact .inl (nu_lt (i := 0) (by decide))
  · rcases lt_or_ge y (nu 4) with u | u
    · exact .inl (low_row u).2.1
    rcases fac_le u l with rfl | rfl | rfl | rfl | rfl
    · exact .inl r4.2.2
    · exact .inr r5.2.2
    · exact .inr r6.2.2
    · rw [r7.2.2] at c; exact absurd c (lt (by decide)).not_gt
    · exact .inl r8.2.2

/-! ### The rows of a move -/

theorem up_id (o : 𝔐.N) : up o 0 = fun x => x := funext fun x => by rw [up]; split_ifs <;> simp only [RCA0.add_zero]
theorem gm_id : Gm (fun x : 𝔐.N => x) 0 := ⟨rfl, fun _ h => h, fun _ h => by rwa [RCA0.add_zero], fun _ _ => (RCA0.add_zero _).symm⟩
/-- L behind the rows P. -/
theorem isL_app (gP : Wf P) (Z : 𝔐.N) : IsL (app (app P (Lb k P Q (slo P))) Z) k P Q (slo P) := by
  have := isL (w := 0) gP.ge (by rw [up_id, RCA0.add_zero]; exact (st_app P (Lb k P Q (slo P))).ext (slo_app _ _).ge Z)
  rwa [RCA0.add_zero] at this
theorem slo_L (k P Q : 𝔐.N) : slo (app P (Lb k P Q (slo P))) = slo P + lL k P Q := by rw [slo_app, leng_Lb, lL]
theorem Wf.ol (g : Wf W) : ∀ y, y < slo W → nu 4 ≤ y → Nm W y < y ∧ Fe W y ≤ y := fun y l h => by
  constructor
  · rcases eq_or_lt_of_le h with rfl | h
    · exact g.z'
    · exact (g.nm y ((succ_le _ _).mpr h) l).2
  · rcases g.fe y h l with a | a
    · exact a.le.trans h
    · exact a.2.le
theorem ol_L (gP : Wf P ∧ Gf P) (gQ : Wf Q ∧ Gf Q) : Ol (app P (Lb k P Q (slo P))) := by
  have g := isL_app (k := k) (Q := Q) gP.1 0
  have e0 {y : 𝔐.N} (l : y < slo (app P (Lb k P Q (slo P)))) := sh_app l 0
  refine ol_app ⟨gP.1.z, gP.1.ol⟩ ((nu_lt (by decide)).trans_le gP.1.ge) fun y l l' => ?_
  rw [← (e0 l).2.1, ← (e0 l).2.2]
  rcases eq_or_lt_of_le l' with rfl | l'
  · rw [g.nm, g.fe]; exact ⟨(nu_lt (by decide)).trans_le gP.1.ge, (nu_lt (by decide)).le.trans gP.1.ge⟩
  · obtain ⟨-, a, b, -⟩ := g.nms gP.1 gP.2 gQ.1 gQ.2 l' (by rwa [slo_L] at l)
    refine ⟨a, ?_⟩
    rcases b with (b | b) | b
    · rw [b]; exact _root_.zero_le
    · rw [b]; exact (nu_lt (by decide)).le.trans (gP.1.ge.trans l'.le)
    · exact b.2.le

theorem good_mv (gP : Good P h a) (gQ : Good Q h b) (eh : h = tbl k + nu 2) (hT : T = app (app P (Lb k P Q (slo P))) Z) (C1 : Ol T) (C2 : Cn T (slo P + lL k P Q)) (C3 : Nxt T (slo P + lL k P Q) h c) :
    Wf T ∧ Gf T ∧ ∃ m, m < slo T ∧ Lst T (cR T) m ∧ Rd T m h (node (1 + 1) a b c) := by
  have g : IsL T k P Q (slo P) := by rw [hT]; exact isL_app gP.wf Z
  have lo {y : 𝔐.N} (l : y < slo P) : Sh T y = Sh P y ∧ Nm T y = Nm P y ∧ Fe T y = Fe P y := by rw [hT, app_as]; exact sh_app l _
  have SP : St T P (nu 4) (fun x => x) := by rw [hT, app_as]; exact st_self _ _
  have lE : slo P + lL k P Q ≤ slo T := by rw [hT, slo_app _ Z, slo_L]; exact le_self_add
  set m := slo P with hm
  set E := m + lL k P Q with hE
  have m9 : nu 9 ≤ m := gP.gf.ge
  have m5 : nu 5 ≤ m := gP.wf.ge
  have m4 : nu 4 < m := (nu_lt (by decide)).trans_le m5
  have m3 : nu 3 < m := (nu_lt (by decide)).trans_le m5
  have b2 := tbl2 k
  have mE : m + (tbl k + nu 4 + leng P) < E := by have := gQ.gf.ge; rw [slo] at this; rw [hE, lL]; clear g SP C1 C2 C3; mo
  have mE' : m < E := le_self_add.trans_lt mE
  have mT : m < slo T := mE'.trans_le lE
  have mid {y : 𝔐.N} (l : m < y) (l' : y < E) := g.nms gP.wf gP.gf gQ.wf gQ.gf l l'
  have ca (y : 𝔐.N) : y < m ∨ y = m ∨ m < y ∧ y < E ∨ E ≤ y := by
    rcases lt_trichotomy y m with u | u | u
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr ((lt_or_ge y E).imp (fun v => ⟨u, v⟩) fun v => v))
  -- the names and the first entries of the later rows
  have fe' {y : 𝔐.N} (l : y < slo T) (u : m < y) : (Fe T y = 0 ∨ Fe T y = nu 3) ∨ m < Fe T y ∧ Fe T y < y := by
    rcases lt_or_ge y E with v | v
    · exact (mid u v).2.2.1
    · rcases (C2 y l v).2.2.1 with x | x | x
      exacts [.inl (.inl x), .inl (.inr x), .inr ⟨mE'.trans_le x.1, x.2⟩]
  have nm' {y : 𝔐.N} (l : y < slo T) (u : m < y) : (m ≤ Nm T y ∨ Nm T y = nu 4 ∧ E ≤ y) ∧ Nm T y < y := by
    rcases lt_or_ge y E with v | v
    · exact ⟨.inl (mid u v).1, (mid u v).2.1⟩
    · obtain ⟨x, x', -⟩ := C2 y l v
      exact ⟨x.elim (fun x => .inr ⟨x, v⟩) fun x => .inl (mE'.le.trans x), x'⟩
  have im : It T m := g.it C1.1
  have pm : Pc T m := ⟨im, fun ⟨_, y, l, l', e⟩ => by
    rcases fe' l l' with (x | x) | x <;> rw [e] at x
    · rw [x] at m4; exact absurd m4 (not_lt.mpr _root_.zero_le)
    · exact m3.ne' x
    · exact lt_irrefl _ x.1⟩
  have wf : Wf T := by
    refine ⟨m5.trans mT.le, C1.1, by rw [(lo m4).2.1]; exact gP.wf.z', fun y u l => ⟨?_, (C1.2 y l ((nu_lt (by decide)).le.trans u)).1⟩, fun y u l s e => ?_, fun y e => ?_, fun y u l => ?_⟩
    · rcases lt_trichotomy y m with v | rfl | v
      · rw [(lo v).2.1]; exact (gP.wf.nm y u v).1
      · exact g.nm.ge
      · rcases (nm' l v).1 with x | x
        exacts [m4.le.trans x, x.1.ge]
    · rcases ca y with v | rfl | v | v
      · rw [(lo v).2.1] at e; rw [(lo v).1] at s; exact gP.wf.ln y u v s e
      · exact one_ne (g.sh.symm.trans s)
      · have := (mid v.1 v.2).1; rw [e] at this; exact absurd m4 this.not_gt
      · exact (C2 y l v).2.2.2.1 s e
    · have l : y < slo T := by rw [← e]; exact lt_succ_self _
      rcases lt_or_ge y E with v | v
      · have e : y + 1 = E := le_antisymm ((succ_le _ _).mpr v) (by rw [e]; exact lE)
        obtain ⟨G', c', e'⟩ := g.cq
        obtain ⟨-, n⟩ := c'.names gQ.wf gQ.gf e'
        have q9 := gQ.gf.ge
        have r4 : slo Q + (m + (tbl k + leng P)) = E := by rw [hE, slo, lL]; ring
        exact (n y (by clear g SP C1 C2 C3 c' n mid; mo) (by rwa [r4])).2.2.2.2 (by rwa [r4])
      · exact (C2 y l v).2.2.2.2.1 e
    · rcases lt_trichotomy y m with v | rfl | v
      · rw [(lo v).2.2]; exact gP.wf.fe y u v
      · rw [g.fe]; exact .inl (nu_lt (by decide))
      · rcases fe' l v with (x | x) | x
        · rw [x]; exact .inl (nu_lt (i := 0) (by decide))
        · rw [x]; exact .inl (nu_lt (by decide))
        · exact .inr ⟨m4.trans x.1, x.2⟩
  have gf : Gf T := by
    refine ⟨by rw [(lo m4).2.1]; exact gP.gf.z3, by rw [(lo m4).2.2]; exact gP.gf.f4, by rw [(lo ((nu_lt (by decide)).trans_le m9)).2.2]; exact gP.gf.f5, fun y l e => ?_, m9.trans mT.le⟩
    rcases lt_trichotomy y m with v | rfl | v
    · rw [(lo v).2.2] at e ⊢; exact gP.gf.f3 y v e
    · exact .inr g.fe
    · rcases fe' l v with x | x
      · exact x
      · exact absurd (x.1.trans e) m4.not_gt
  -- the regions of the operands
  have RP : Reg P T 0 := by
    have c0 : Cp P T 0 (fun x => x) := St.cp (by rwa [RCA0.add_zero]) gm_id
    refine c0.reg gP.wf (by rw [RCA0.add_zero]; exact mT.le) (fun y l u => ?_) (fun y l u => ?_) fun y l u i e => ?_
    all_goals simp only [RCA0.add_zero, ← hm] at *
    · rcases u with u | u
      · rw [(low_row u).1]; exact .inl (nu_lt (i := 0) (by decide))
      · rcases eq_or_lt_of_le u with rfl | u'
        · exact .inr (.inr ⟨g.nm, le_rfl⟩)
        · rcases (nm' l u').1 with x | x
          exacts [.inr (.inl x), .inr (.inr ⟨x.1, u⟩)]
    · rcases u with u | u
      · rw [(low_row u).2.1]; exact .inl _root_.zero_le
      · rcases eq_or_lt_of_le u with rfl | u'
        · rw [g.fe]; exact .inl (nu_lt (by decide)).le
        · rcases fe' l u' with (x | x) | x
          · rw [x]; exact .inl _root_.zero_le
          · rw [x]; exact .inl (nu_lt (by decide)).le
          · exact .inr x.1.le
    · exact ⟨m, u, le_rfl, im, g.nm, pm.2⟩
  obtain ⟨G', c', e'⟩ := g.cq
  obtain ⟨⟨zq1, zq2, -⟩, -⟩ := c'.names gQ.wf gQ.gf e'
  set dq := m + (tbl k + leng P) with hdq
  have r2 : nu 4 + dq = m + (tbl k + nu 4 + leng P) := by rw [hdq]; ring
  have r4 : slo Q + dq = E := by rw [hE, slo, lL, hdq]; ring
  have zm : m < nu 4 + dq := by rw [r2]; clear g SP C1 C2 C3 c' mid; mo
  have RQ : Reg Q T dq := by
    refine c'.reg gQ.wf (by rw [r4]; exact lE) (fun y l u => ?_) (fun y l u => ?_) fun y l u i e => ?_
    all_goals rw [r4] at *
    · rcases u with u | u
      · rcases lt_or_ge y (nu 4) with v | v
        · rw [(low_row v).1]; exact .inl (_root_.zero_le.trans_lt zm)
        · exact .inl ((C1.2 y l v).1.trans u)
      · rcases (C2 y l u).1 with x | x
        · rw [x]; exact .inl (m4.trans zm)
        · exact .inr (.inl x)
    · rcases u with u | u
      · rcases lt_or_ge y (nu 4) with v | v
        · rw [(low_row v).2.1]; exact .inl _root_.zero_le
        · exact .inl ((C1.2 y l v).2.trans u.le)
      · rcases (C2 y l u).2.2.1 with x | x | x
        · rw [x]; exact .inl _root_.zero_le
        · rw [x]; exact .inl (m3.trans zm).le
        · exact .inr x.1
    · exfalso
      rcases (C2 y l u).1 with x | x <;> rw [e] at x
      · exact (m4.trans zm).ne' x
      · rw [r2] at x; exact absurd mE x.not_gt
  refine ⟨wf, gf, m, mT, ⟨⟨pm, g.nm⟩, fun y l c => ?_⟩, rd_n2 pm ?_ ?_ ?_ ?_⟩
  · by_contra v
    have v := not_le.mp v
    rcases lt_or_ge y E with u | u
    · have := (mid v u).1; rw [c.2] at this; exact absurd m4 this.not_gt
    · exact c.1.2 ((C2 y l u).2.2.2.2.2 c.1.1 c.2)
  · rw [eh]
    refine g.lv gP.wf gP.gf gQ.wf gQ.gf lE fun y l u _ e => ?_
    rcases (C2 y l u).1 with x | x <;> rw [e] at x
    · exact m4.ne' x
    · exact absurd mE' x.not_gt
  · have tr : Tra P T 0 (cP1 T m) (cR P) := fun y l => by
      constructor
      · rintro ⟨u, v, w⟩
        have y5 := Reg.It5 wf v.1
        exact ⟨y, y5, u, (RCA0.add_zero _).symm, (RP.pc y5 u).mp (by rwa [RCA0.add_zero]), by rw [← (lo u).2.1, w, g.nm]⟩
      · rintro ⟨y, i, j, rfl, u, v⟩
        have := (RP.pc i j).mpr u
        rw [RCA0.add_zero] at this ⊢
        exact ⟨j, this, by rw [(lo j).2.1, v, g.nm]⟩
    have h5 : ∀ y, cR P y → nu 5 ≤ y := fun y c => Reg.It5 gP.wf c.1.1
    exact RP.op (RP.last tr h5) (fun y c => h5 y c.1) (fun p i j r => RP.read i j r) gP.rt
  · have q4 : nu 4 < slo Q := (nu_lt (by decide)).trans_le gQ.gf.ge
    have tr : Tra Q T dq (cP2 T m) (cR Q) := fun y l => by
      constructor
      · rintro ⟨u, v, w⟩
        have y5 := Reg.It5 wf u.1
        obtain ⟨n1, n2⟩ := wf.nm y y5 l
        have zl : Nm T y < slo T := n2.trans l
        set z := Nm T y with hz
        set r := Nm T z with hr
        have r4' : nu 4 ≤ r := ge4 (by rw [v]; exact nu4_ne.2.2.1.symm)
        have rz : r < z := (C1.2 z zl n1).1
        have rl : r < slo T := rz.trans zl
        have mr : m < r := by have := (C1.2 r rl r4').1; rwa [w] at this
        have rE : r < E := by
          by_contra x
          rcases (C2 r rl (not_lt.mp x)).1 with x | x <;> rw [w] at x
          · exact m4.ne' x
          · exact absurd mE' x.not_gt
        have rb := (mid mr rE).2.2.2 w
        have zE : z < E := by
          by_contra x
          rcases (C2 z zl (not_lt.mp x)).1 with x | x <;> rw [← hr] at x
          · rw [x] at mr; exact absurd mr m4.not_gt
          · exact absurd rE x.not_gt
        have ez : z = nu 4 + dq := by
          rw [r2]
          rcases g.cases gP.wf gP.gf gQ.wf gQ.gf (mr.trans rz) zE with ⟨-, x, -⟩ | ⟨-, x, -⟩ | ⟨-, -, x, -⟩ | ⟨x, -⟩ | ⟨-, x, -⟩
          · rw [← hr] at x; rw [x] at mr; exact absurd mr (lt_irrefl _)
          · rw [← hr] at x; rw [x, g.sc] at v; exact absurd v three_ne.2.2
          · rw [← hr] at x; exact absurd rb x.not_gt
          · exact x
          · rw [← hr] at x; exact absurd rb ((by rw [← add_assoc]; exact le_self_add : m + (tbl k + nu 4) ≤ m + (tbl k + nu 4) + leng P).trans ((by ring : m + (tbl k + nu 4) + leng P = m + (tbl k + nu 4 + leng P)).le.trans x)).not_gt
        have yE : y < slo Q + dq := by
          rw [r4]; by_contra x
          rcases (C2 y l (not_lt.mp x)).1 with x | x <;> rw [← hz] at x
          · rw [x] at rz; exact absurd r4' rz.not_ge
          · exact absurd zE x.not_gt
        obtain ⟨y, i, j, rfl, e⟩ := RQ.named l le_rfl q4 (hz.symm.trans ez) (.inr yE)
        exact ⟨y, i, j, rfl, (RQ.pc i j).mp u, e⟩
      · rintro ⟨y, i, j, rfl, u, v⟩
        have e : Nm T (y + dq) = nu 4 + dq := by rw [RQ.nm y i j, v]
        exact ⟨(RQ.pc i j).mpr u, by rw [e, zq1, g.sb], by rw [e, zq1]; exact (g.pad _ (by clear g SP C1 C2 C3 c' mid RP RQ; mo) (by clear g SP C1 C2 C3 c' mid RP RQ; mo)).1⟩
    have h5 : ∀ y, cR Q y → nu 5 ≤ y := fun y c => Reg.It5 gQ.wf c.1.1
    exact RQ.op (RQ.last tr h5) (fun y c => h5 y c.1) (fun p i j r => RQ.read i j r) gQ.rt
  · have hc : ∀ y, y < slo T → cNx T m y → E ≤ y := fun y l ⟨u, _, w⟩ => by
      rw [g.nm] at w
      rcases (nm' l u).1 with x | x
      · rw [w] at x; exact absurd m4 x.not_gt
      · exact x.2
    rcases C3 with ⟨u, v⟩ | ⟨u, v, w, x⟩
    · exact .inr ⟨fun y l c => absurd (hc y l c.1.1) (by rw [← u]; exact not_le.mpr l), v⟩
    · exact .inl ⟨E, u, ⟨⟨⟨mE', w.1, by rw [v, g.nm]⟩, fun y l c => hc y l c⟩, w⟩, x⟩

theorem RR_rs (p k r : 𝔐.N) : RR k (rais p r) = RR (k + r) p := by
  refine strong2 (R := fun r k => RR k (rais p r) = RR (k + r) p) (by rdd [fn_RR.app2, fn_rais.app2]) (fun r ih k => ?_) r k
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [rais_zero, RCA0.add_zero]
  · rw [rais_succ, RR_rai, ih r (lt_succ_self r)]; congr 1; ring
/-- **The tree is read from the rows.** -/
theorem rea_good (e i : 𝔐.N) (h : HP i e) : Good (RR i (rea i e)) (tbl i + nu 2) (th i e) := by
  refine strong2 (R := fun e i => HP i e → Good (RR i (rea i e)) (tbl i + nu 2) (th i e)) (by rdd [sig_hp.ap2, sig_Good.ap3, fn_RR.app2, fn_rea.app2, fn_tbl.app1, fn_th.app2]) (fun e ih i h => ?_) e i h
  rcases hp_iff.mp h with rfl | ⟨eq, l, h1, h2, h3, h4⟩
  · rw [rea_seed, RR_seed, th_seed]; exact good_fac _
  have e0 : e ≠ 0 := by rw [eq]; exact mv_ne _ _ _ _
  have gP := ih _ (t1_lt e0) _ h1
  have gQ := ih _ (t2_lt e0) _ h2
  have lt3 := t3_lt e0
  obtain ⟨l1, -, -⟩ := (rea_real (t3 e) (hd e) 0).2 h3
  have rr : RR i (rea i e) = RR (hd e) (mov (rea (hd e) (t1 e)) (rea (hd e) (t2 e)) (real (hd e) (t3 e)) (digs (leng (t3 e)) 0 (t3 e))) := by
    conv_lhs => rw [eq, rea_mv]
    rw [RR_rs, mns_add l]
  set j := hd e with hj
  set P := RR j (rea j (t1 e)) with hP
  set Q := RR j (rea j (t2 e)) with hQ
  set A := app P (Lb j P Q (slo P)) with hA
  have wf := gP.wf
  have o5 : nu 5 ≤ slo A := gP.wf.ge.trans (by rw [hA, slo_app]; exact le_self_add)
  have B := blks (k := j) (d := leng (t3 e)) (Kl := Rl j (real j (t3 e))) o5 ⟨gP.wf, gP.gf⟩ ⟨gQ.wf, gQ.gf⟩ (fun u l hu => ih u l j hu) (t3 e) 0 0 A lt3.le h3 h4 ls_nil (by rw [tot_nil, RCA0.add_zero]) (by rw [_root_.zero_add])
    (fun r l => by rw [_root_.zero_add, nth_Rl _ _ _ (by rwa [l1])]) (ol_L ⟨gP.wf, gP.gf⟩ ⟨gQ.wf, gQ.gf⟩)
  have eT : RR i (rea i e) = app A (kds j P Q (slo A) (leng (t3 e)) (Rl j (real j (t3 e))) 0 0 (t3 e)) := by
    rw [rr, RR_blk, ← app_as, blk, kds, leng_nil, wsh_zero (wl_digs h4 _ _), l1]
    rw [hA, hP, hQ, frs]
  rw [← eT] at B
  obtain ⟨B1, B2, B3⟩ := B
  rw [hA, slo_L] at B2 B3
  obtain ⟨w, f, m, lm, la, rd⟩ := good_mv gP gQ rfl eT B1 B2 B3
  refine ⟨w, f, .inl ⟨m, lm, la, ?_⟩⟩
  have : th i e = ups (node (1 + 1) (th j (t1 e)) (th j (t2 e)) (tc j (t3 e))) (mns j i) := th_ne e0 i
  rw [this]
  refine rd_ups la.1.1.1.1 _ ?_
  have e1 := mns_add l
  have e2 : tbl i + nu 2 + mns j i * nu 6 = tbl j + nu 2 := by
    conv_rhs => rw [← e1]
    unfold tbl; ring
  rwa [e2]
end

end LogicUnity.CrossRepo.WeakBase.Rcm

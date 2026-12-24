import LogicUnity.CrossRepo.RoadWeakBaseRcmKid

/-!
# WEAK BASE, covering by the rows, part 7: all kid blocks, in every model of RCA₀

* `raw_of`: the rows for the letter of a kid and for the links of its exponent are a kid block.
* **`blks`**: after rows A, the rows for the word of a sum s: no later row points into an earlier block, each item that names the first row is a kid, and from the first one the tree of s is read.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k l m n o p q r s t e f h x y z a b c d v w u xs s0 T W P Q K Kl A Z C E1 E2 E X : 𝔐.N} {G : 𝔐.N → 𝔐.N}

theorem St.ext (H : St T X m G) (l : m + leng X ≤ slo T) (Z : 𝔐.N) : St (WeakBase.app T Z) X m G := fun i h => by
  rw [pl_app1 ((add_lt_add_right h m).trans_le l)]; exact H i h
theorem Im.shp {r r' : 𝔐.N} (H : Im (fun x => x) r r') : shp r' = shp r := by unfold Rcm.shp; simp only [H.z, H.f, H.l]
theorem sh_app (h : y < slo A) (Z : 𝔐.N) : Sh (app A Z) y = Sh A y ∧ Nm (app A Z) y = Nm A y ∧ Fe (app A Z) y = Fe A y := by
  unfold Sh Nm Fe; rw [pl_app1 h]; exact ⟨rfl, rfl, rfl⟩

/-- The rows for a kid and for its links are a kid block. -/
theorem raw_of (ho : nu 5 ≤ o) (gP : Wf P ∧ Gf P) (gQ : Wf Q ∧ Gf Q) (hi : i < d) (gK : Good (nth Kl i) h t) (hf : NF f) (hx : Ls xs) (hq : q = o + tot xs) (hE : E = q + leng (pce (dat (Lb k P Q o) o d Kl) xs i))
    (S1 : St T (pce (dat (Lb k P Q o) o d Kl) xs i) q (fun x => x)) (hv : Wl v) (lv : leng v = leng (pwW f))
    (H : ∀ r, r < leng v → d ≤ nth v r ∧ (nth (pwW f) r = 0 → mns (nth v r) d = leng xs) ∧ ∀ t, nth (pwW f) r = thr + t → mns (nth v r) d = leng xs + 1 + t)
    (S2 : St T (wr (dat (Lb k P Q o) o d Kl) (snc xs (leng (pce (dat (Lb k P Q o) o d Kl) xs i))) v) E (fun x => x)) :
    Raw T k P Q (nth Kl i) h t f q (tot xs + (mns o (nu 4) + lL k P Q)) E (E + leng (pwW f)) ∧ leng (wr (dat (Lb k P Q o) o d Kl) (snc xs (leng (pce (dat (Lb k P Q o) o d Kl) xs i))) v) = leng (pwW f) := by
  have o4 : nu 4 + mns o (nu 4) = o := mns_add ((nu_lt (by decide)).le.trans ho)
  have o3 : nu 3 + mns o (nu 3) = o := mns_add ((nu_lt (by decide)).le.trans ho)
  have l0 : 0 < o := n05.trans_le ho
  have lp : leng (pce (dat (Lb k P Q o) o d Kl) xs i) = lL k P Q + leng (nth Kl i) := by rw [leng_kid hi, leng_Lb, lL]
  have pw := (Skl.pwW_spec hf).1
  set pc := pce (dat (Lb k P Q o) o d Kl) xs i with hpc
  have l1 : leng (snc xs (leng pc)) = leng xs + 1 := leng_snc _ _
  obtain ⟨w1, w2⟩ := wr_links (L := Lb k P Q o) (o := o) (K := Kl) hv (snc_ls hx (leng pc)) (d := d) fun r l => by
    obtain ⟨a, b, c⟩ := H r l
    refine ⟨a, ?_⟩
    rw [leng_snc]
    rcases pw.2.2 r (by rwa [← lv]) with e | e
    · rw [b e]; exact le_self_add.trans le_self_add
    · obtain ⟨t, e⟩ := exists_add_of_le e
      have := pw.2.1 r (by rwa [← lv]); rw [e] at this
      rw [c t e]; exact add_le_add_right (lt_of_add_lt_add_left this).le _
  have S3 : St T (app (Lb k P Q o) (trel (mns o (nu 3)) (mns o (nu 4) + lL k P Q) (nth Kl i))) q (up o (tot xs)) := by
    rw [hpc, pce_kid hi, tup, dbl, leng_Lb] at S1
    have := S1.act (by rw [eact_up, if_pos l0])
    rwa [show (fun x => eact (pair 1 (pair o (tot xs))) x) = up o (tot xs) from funext fun x => by rw [eact_up, up]] at this
  obtain ⟨S4, S5⟩ := S3.app
  refine ⟨⟨ho.trans (by rw [hq]; exact le_self_add), by rw [hq]; exact isL ho (by rwa [← hq]), gP, gQ, gK, ?_, ?_, ?_, rfl, hf, fun r l => ?_⟩, by rw [w1, lv]⟩
  · have mi : min (mns o (nu 3)) (mns o (nu 4) + lL k P Q) = mns o (nu 3) := min_eq_left (by unfold lL; clear S1 S2 S3 S4 S5 H w2; mo)
    obtain ⟨g1, g2⟩ := rel_gm (c := mns o (nu 3)) (d := mns o (nu 4) + lL k P Q) (by rw [mi]; unfold lL; clear S1 S2 S3 S4 S5 H w2; mo)
    have g3 := up_gm (w := tot xs) g1 l0 (by clear S1 S2 S3 S4 S5 H w2; mo)
    refine ⟨fun x => up o (tot xs) (eact (pair 0 (pair (mns o (nu 3)) (mns o (nu 4) + lL k P Q))) x), St.cp ?_ ?_, ?_⟩
    · rw [trel, leng_Lb] at S5
      have := S5.act (rel_zero _ _)
      rwa [show q + (tbl k + (nu 4 + (leng P + leng Q))) = nu 4 + (tot xs + (mns o (nu 4) + lL k P Q)) by rw [hq, lL]; clear S1 S2 S3 S4 S5 H w2; mo] at this
    · rwa [add_comm (tot xs)]
    · beta_reduce; rw [g2, mi, o3, up, if_neg (lt_irrefl _), hq]
  · rw [hq]; clear S1 S2 S3 S4 S5 H w2; mo
  · rw [hE, lp, hq, slo]; clear S1 S2 S3 S4 S5 H w2; mo
  · rw [← lv] at l
    obtain ⟨a, b, c⟩ := H r l
    have I := S2 r (by rwa [w1])
    rw [w2 r l] at I
    have f0 : fe (pl T (E + r)) = 0 := by rw [I.f, nod_eq, fe_row]
    have nn : Nm T (E + r) = o + pos (snc xs (leng pc)) (mns (nth v r) d) := by rw [Nm, nmd, if_pos f0, I.k, nod_eq, ff_row]
    refine ⟨by rw [Sh, I.shp, nod_eq]; exact shp0 (fe_row _ _ _) (row_ne _), f0, fun e => ?_, fun t e => ?_⟩
    · rw [nn, b e, pos, if_pos (by rw [l1]; exact le_self_add), tak_sn le_rfl, tak_self hx, hq]
    · rw [nn, c t e, hE, hq, pos, l1]
      split_ifs with u
      · have : t = 0 := by clear S1 S2 S3 S4 S5 H w2 I; mo
        rw [this, RCA0.add_zero, ← l1, tak_self (snc_ls hx _), tot_snc']; ring
      · rw [show mns (leng xs + 1 + t) (leng xs + 1) = t by rw [add_comm, mns_ad], tot_snc']; ring

/-! ### The rows of a sum -/

/-- What is known of all rows of a tape. -/
def Ol (T : 𝔐.N) : Prop := Sh T (nu 4) = 0 ∧ ∀ y, y < slo T → nu 4 ≤ y → Nm T y < y ∧ Fe T y ≤ y
theorem sig_Ol : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ol (v 0) := by unfold Ol; rdd [fn_Sh.app2, fn_Nm.app2, fn_Fe.app2, fn_slo.app1]
/-- What is known of the rows from the place E on, where the kids begin. -/
def Cn (T E : 𝔐.N) : Prop := ∀ y, y < slo T → E ≤ y → (Nm T y = nu 4 ∨ E ≤ Nm T y) ∧ Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = nu 3 ∨ E ≤ Fe T y ∧ Fe T y < y) ∧ (Sh T y = 0 → ¬ Nm T y = nu 4) ∧ (y + 1 = slo T → Sh T y = 0) ∧ (It T y → Nm T y = nu 4 → Kd T y)
theorem sig_Cn : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Cn (v 0) (v 1) := by unfold Cn; rdd [fn_Sh.app2, fn_Nm.app2, fn_Fe.app2, fn_slo.app1, sig_It.ap2, sig_Kd.ap2]
/-- The tree C of the kids is read from the place E on. -/
def Nxt (T E h C : 𝔐.N) : Prop := slo T = E ∧ C = atom 0 ∨ E < slo T ∧ Nm T E = nu 4 ∧ Kd T E ∧ Rd T E h C
theorem sig_Nxt : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Nxt (v 0) (v 1) (v 2) (v 3) := by unfold Nxt; tdd [fn_Nm.app2, fn_slo.app1, sig_Kd.ap2, sig_Rd.ap4]
theorem ol_app (H : Ol A) (h4 : nu 4 < slo A) (h : ∀ y, y < slo (app A Z) → slo A ≤ y → Nm (app A Z) y < y ∧ Fe (app A Z) y ≤ y) : Ol (app A Z) := by
  refine ⟨by rw [(sh_app h4 Z).1]; exact H.1, fun y l l4 => ?_⟩
  rcases lt_or_ge y (slo A) with u | u
  · rw [(sh_app u Z).2.1, (sh_app u Z).2.2]; exact H.2 y u l4
  · exact h y l u
theorem Raw.y0 (g : Raw T k P Q K h t f q d E1 E2) (l : q ≤ y) (l' : y < E2) : Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = nu 3 ∨ q ≤ Fe T y ∧ Fe T y < y) := by
  rcases eq_or_lt_of_le l with rfl | l
  · exact ⟨by rw [g.L.nm]; exact (nu_lt (by decide)).trans_le g.q5, .inr (.inl g.L.fe)⟩
  · exact ⟨(g.n0 l l').1, (g.n0 l l').2.1⟩

noncomputable def kds (k P Q o d Kl xs i s : 𝔐.N) : 𝔐.N := wr (dat (Lb k P Q o) o d Kl) xs (wsh d (leng xs) (digs d i s))
theorem kds_nil : kds k P Q o d Kl xs i 0 = 0 := by rw [kds, digs_nil, wsh_nil, wr_nil]
/-- **The rows of the kids of a sum.** -/
theorem blks (ho : nu 5 ≤ o) (gP : Wf P ∧ Gf P) (gQ : Wf Q ∧ Gf Q) (IH : ∀ u, u < s0 → HP k u → Good (RR k (rea k u)) (tbl k + nu 2) (th k u)) (s i xs A : 𝔐.N) (h1 : s ≤ s0) (h2 : HS k s) (h3 : Go s) (hx : Ls xs)
    (h4 : slo A = o + tot xs) (h5 : i + leng s ≤ d) (h6 : ∀ r, r < leng s → nth Kl (i + r) = RR k (nth (real k s) r)) (h7 : Ol A) :
    Ol (app A (kds k P Q o d Kl xs i s)) ∧ Cn (app A (kds k P Q o d Kl xs i s)) (slo A) ∧ Nxt (app A (kds k P Q o d Kl xs i s)) (slo A) (tbl k + nu 2) (tc k s) := by
  refine strong4 (R := fun s i xs A => s ≤ s0 → HS k s → Go s → Ls xs → slo A = o + tot xs → i + leng s ≤ d → (∀ r, r < leng s → nth Kl (i + r) = RR k (nth (real k s) r)) → Ol A →
      Ol (app A (kds k P Q o d Kl xs i s)) ∧ Cn (app A (kds k P Q o d Kl xs i s)) (slo A) ∧ Nxt (app A (kds k P Q o d Kl xs i s)) (slo A) (tbl k + nu 2) (tc k s))
    (by unfold kds; rdd [sig_hs.ap2, sig_go.ap1, sig_ls.ap1, fn_slo.app1, fn_tot.app1, fn_leng.app1, fn_nth.app2, fn_RR.app2, fn_real.app2, sig_Ol.ap1, sig_Cn.ap2, sig_Nxt.ap4, fn_app.app2, fn_wr.app3, fn_wsh.app3, fn_digs.app3, fn_tc.app2])
    (fun s ih i xs A h1 h2 h3 hx h4 h5 h6 h7 => ?_) s i xs A h1 h2 h3 hx h4 h5 h6 h7
  have q5 : nu 5 ≤ slo A := by rw [h4]; exact ho.trans le_self_add
  have q4 : nu 4 < slo A := (nu_lt (by decide)).trans_le q5
  by_cases hs : s = 0
  · rw [hs, kds_nil]
    have e : slo (app A 0) = slo A := by rw [slo_app, leng_nil, RCA0.add_zero]
    exact ⟨ol_app h7 q4 fun y l l' => absurd l' (by rw [e] at l; exact not_le.mpr l), fun y l l' => absurd l' (by rw [e] at l; exact not_le.mpr l), .inl ⟨e, tc_nil _⟩⟩
  obtain ⟨-, a1, a2⟩ := (hs_iff.mp h2).resolve_left hs
  obtain ⟨-, hf, -, a3⟩ := (go_iff.mp h3).resolve_left hs
  have ls := Skl.leng_ne hs
  have hi : i < d := by rw [ls] at h5; clear h6; mo
  obtain ⟨v, v1, v2, v3, v4⟩ := word_kid h3 hs hi (leng xs)
  have K0 : nth Kl i = RR k (rea k (ato s)) := by
    have := h6 0 (by rw [ls]; clear h6; mo)
    rwa [RCA0.add_zero, (real_nth hs k 0).1 ((hs_iff.mp h2).resolve_left hs).1] at this
  have gK : Good (nth Kl i) (tbl k + nu 2) (th k (ato s)) := by rw [K0]; exact IH _ ((ato_lt hs).trans_le h1) a1
  set c := dat (Lb k P Q o) o d Kl with hc
  set pc := pce c xs i with hpc
  set xs1 := snc xs (leng pc) with hxs1
  set W1 := wr c xs1 v with hW1
  set A1 := app A pc with hA1
  set A2 := app A1 W1 with hA2
  have sA1 : slo A1 = slo A + leng pc := slo_app _ _
  have sA2 : slo A2 = slo A + leng pc + leng W1 := by rw [hA2, slo_app, sA1]
  obtain ⟨b1, b2, b3⟩ := fx_spec c v xs1 0
  have hx1 : Ls xs1 := snc_ls hx _
  have eT : app A (kds k P Q o d Kl xs i s) = app A2 (kds k P Q o d Kl (fx c xs1 v) (i + 1) (tl s)) := by
    rw [kds, kds, v4, wr_cons, wr_app, b2, hxs1, leng_snc, hA2, hA1, app_as, app_as]
  have S1 : St A2 pc (slo A) (fun x => x) := (st_app A pc).ext (by rw [sA1]) W1
  have S2 : St A2 W1 (slo A1) (fun x => x) := st_app A1 W1
  have rw_ {T : 𝔐.N} (S1 : St T pc (slo A) (fun x => x)) (S2 : St T W1 (slo A1) (fun x => x)) := raw_of (h := tbl k + nu 2) ho gP gQ hi gK hf hx h4 sA1 S1 v1 v2 v3 S2
  obtain ⟨R2, lW⟩ := rw_ S1 S2
  have eE : slo A2 = slo A1 + leng (pwW (xp s)) := by rw [hA2, slo_app, lW]
  have o2 : Ol A2 := by
    have e : A2 = app A (app pc W1) := by rw [hA2, hA1, app_as]
    rw [← eE] at R2
    rw [e] at R2 ⊢
    refine ol_app h7 q4 fun y l l' => ?_
    obtain ⟨x1, x2⟩ := R2.y0 l' l
    refine ⟨x1, ?_⟩
    rcases x2 with x | x | x
    · rw [x]; exact _root_.zero_le
    · rw [x]; exact (nu_lt (by decide)).le.trans (q5.trans l')
    · exact x.2.le
  obtain ⟨T1, T2, T3⟩ := ih _ (tl_lt hs) (i + 1) (fx c xs1 v) A2 ((tl_lt hs).le.trans h1) a2 a3 (b1 hx1)
    (by have t1 : tot xs1 = tot xs + leng pc := tot_snc' _ _
        rw [b3, sA2, h4, t1]; ring) (by rw [ls] at h5; exact (by ring : i + 1 + leng (tl s) = i + (leng (tl s) + 1)).le.trans h5)
    (fun r l => by rw [show i + 1 + r = i + (r + 1) by ring, h6 (r + 1) (by rw [ls]; exact add_lt_add_left l 1), (real_nth hs k r).2]) o2
  rw [eT]
  set T := app A2 (kds k P Q o d Kl (fx c xs1 v) (i + 1) (tl s)) with hT
  obtain ⟨R, -⟩ := rw_ (S1.ext (by rw [sA2]; exact le_self_add) _) (S2.ext (slo_app A1 W1).ge (kds k P Q o d Kl (fx c xs1 v) (i + 1) (tl s)))
  rw [← eE] at R
  rw [← hT] at R
  have le2 : slo A2 ≤ slo T := le_self_add.trans (slo_app A2 _).ge
  have l12 : slo A ≤ slo A2 := by rw [sA2, add_assoc]; exact le_self_add
  have B : Blk T k P Q (nth Kl i) (tbl k + nu 2) (th k (ato s)) (xp s) (tc k (tl s)) (slo A) (tot xs + (mns o (nu 4) + lL k P Q)) (slo A1) (slo A2) :=
    { toRaw := R, nl := fun y a b => (T1.2 y b a).1, fl := fun y a b => (T1.2 y b a).2, z0 := T1.1, le := le2
      re := fun y a b => by
        obtain ⟨x1, -, x2, -⟩ := T2 y a b
        refine ⟨x1, ?_⟩
        rcases x2 with x | x | x
        exacts [.inl (by rw [x]; exact nu_lt (i := 0) (by decide)), .inl (by rw [x]; exact nu_lt (by decide)), .inr x.1]
      nx := T3.imp (fun ⟨a, b⟩ => ⟨fun y l l' => absurd l' (by rw [← a]; exact not_le.mpr l), b⟩) fun x => x }
  have ne4 : slo A ≠ nu 4 := q4.ne'
  refine ⟨T1, fun y l l' => ?_, .inr ⟨(le_self_add.trans_lt B.lT), R.L.nm, B.kd, by rw [tc_ne hs]; exact B.rd rfl⟩⟩
  rcases lt_or_ge y (slo A2) with u | u
  · obtain ⟨x1, x2⟩ := R.y0 l' u
    refine ⟨?_, x1, x2, ?_⟩
    · rcases eq_or_lt_of_le l' with rfl | w
      exacts [.inl R.L.nm, .inr (R.n1 w u)]
    · rcases eq_or_lt_of_le l' with rfl | w
      · refine ⟨fun e => absurd (R.L.sh.symm.trans e) one_ne, fun e => ?_, fun _ _ => B.kd⟩
        exfalso; have x1 := B.lT; have x2 := tbl2 k; unfold lL at x1; clear * - e x1 x2; mo
      · have n4 : Nm T y ≠ nu 4 := (q4.trans_le (R.n1 w u)).ne'
        exact ⟨fun _ => n4, fun e => (R.n0 w u).2.2 (le_antisymm ((succ_le _ _).mpr u) (by rw [e]; exact le2)), fun _ e => absurd e n4⟩
  · obtain ⟨x1, x2, x3, x4⟩ := T2 y l u
    exact ⟨x1.imp_right l12.trans, x2, x3.imp_right (Or.imp_right (And.imp_left l12.trans)), x4⟩
end

end LogicUnity.CrossRepo.WeakBase.Rcm

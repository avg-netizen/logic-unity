import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdMin

/-!
# The letters of a copy are a copy of the translation

`ye`: the points of the old language that belong to letters t: the exponents of the letters, 0 at the other places, and the added points 1, ω, ω², ….
* `to_tr`: a minimal choice of letters with the facts of D gives a copy of `tr D`.
* `of_tr`: every copy of `tr D` comes from letters with the facts of D.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In closed_name)
open LogicUnity.CrossRepo.MainMeasSum (plus pt Tm nrm cmp cmp_iff pt_eq_iff imul imul_pt iadd iadd_pt Closed ltG_cons ltG_nil)
open LogicUnity.CrossRepo.MainMeasExp (mj patx factx fholds Cop Ind ind_iff ind_pt le_foldr_max)
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasFin (Lt cop_codes fact_mul)

set_option autoImplicit false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem pt_nf (t : Nm I) : pt r h [nf t] = pt r h [t] := (pt_eq_iff r h _ _).mpr (by change [nf (nf t)] = [nf t]; rw [nf_idem])

theorem pt_inj {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') : pt r h [t] = pt r h [t'] ↔ t = t' := by
  rw [pt_eq_iff]
  change [nf t] = [nf t'] ↔ _
  rw [n, n', List.cons.injEq]; simp

theorem pt_nlt {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') : pt r h [t] < pt r h [t'] ↔ nlt t t' = true := by
  rw [← cmp_iff]
  change MainMeasSum.ltG nlt [nf t] [nf t'] = true ↔ _
  rw [ltG_cons, n, n', ltG_nil]
  simp

theorem pt_imul (j : ℕ) {t t' : Nm I} (n' : nf t' = t') : imul r h j (pt r h [t]) = pt r h [t'] ↔ t' = mj j t := by
  obtain ⟨o, l⟩ := t
  rw [imul_pt, ← pt_nf]
  exact (pt_inj r h (nf_idem _) n').trans eq_comm

theorem pt_closed {t : Nm I} (n : nf t = t) : Closed r h (pt r h [t]) ↔ t.2 = [] := by
  rw [closed_name]
  change ([nf t].length ≤ 1 ∧ ∀ t' ∈ [nf t], t'.2 = []) ↔ _
  rw [n]; simp

/-- **The points of the old language that belong to letters.** -/
noncomputable def yv (D : Dat) (t : ℕ → Nm I) (a : ℕ) : (plus r h).Iter I :=
  if a < D.1 then (if Lr D a then pt r h [t a] else pt r h []) else pt r h [fn (a - D.1)]

/-- The same as a tuple. -/
noncomputable def ye (D : Dat) (t : ℕ → Nm I) (a : Fin (tr D).1) : (plus r h).Iter I := yv r h D t a

theorem in3 {N k a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) : In N (k, a, b, c) := ⟨ha, hb, hc⟩

variable {D : Dat} {t : ℕ → Nm I}

theorem yv_lr (G : Good D) {a : ℕ} (ha : Lr D a) : yv r h D t a = pt r h [t a] := by rw [yv, if_pos (G.lr_lt ha), if_pos ha]

theorem yv_no {a : ℕ} (l : a < D.1) (ha : ¬ Lr D a) : yv r h D t a = pt r h [] := by rw [yv, if_pos l, if_neg ha]

theorem yv_add (i : ℕ) : yv r h D t (D.1 + i) = pt r h [fn i] := by rw [yv, if_neg (by omega), Nat.add_sub_cancel_left]

theorem kp_lt (G : Good D) {m : ℕ} (hm : Mk D m) : kv D m < kp D :=
  Nat.lt_of_succ_le (le_foldr_max (List.mem_map_of_mem (f := fun a => kv D a + 1)
    (List.mem_filter.mpr ⟨List.mem_range.mpr (G.lr_lt (G.mk_lr hm)), decide_eq_true hm⟩)))

theorem kp_ex {i : ℕ} (hi : i < kp D) : ∃ m, Mk D m ∧ i ≤ kv D m := by
  by_contra no
  push Not at no
  refine absurd hi (not_lt.mpr (MainMeasFin.foldr_max_le fun k hk => ?_))
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  exact no m (of_decide_eq_true (List.mem_filter.mp hm).2)

/-- **A minimal choice of letters is a copy of the translation.** -/
theorem to_tr (G : Good D) (S : Stat D) (M : Mn D t) : Cop r h (patx (tr D)) (ye r h D t) := by
  have H := M.1
  refine (cop_codes r h (tr D) _).mpr fun g hg hc => ?_
  rw [mem_tr] at hg
  rcases hg with ⟨a, ha, hg⟩ | ⟨f, hf, hg⟩ | ⟨i, hi, hg⟩ | ⟨a, ha, i, hi, hg⟩ | ⟨n, -⟩
  · unfold t1 at hg
    split_ifs at hg with c <;> obtain rfl := List.mem_singleton.mp hg
    · refine iff_of_true ?_ rfl
      change Ind r h (yv r h D t a)
      rw [yv_lr r h G c]; exact ind_pt r h _
    · refine iff_of_true ?_ rfl
      change iadd r h (yv r h D t a) (yv r h D t a) = yv r h D t a
      rw [yv_no r h ha c, iadd_pt]; rfl
  · obtain ⟨F1, F2, F3⟩ := H.2 f hf
    obtain ⟨-, -, o5, o6⟩ := G.2.2 f hf
    unfold t2 at hg
    split_ifs at hg with c1 c2 c3
    · obtain rfl := List.mem_singleton.mp hg
      rw [← F1 c1.1 c1.2.1 c1.2.2, ← pt_nlt r h (H.1 _) (H.1 _), ← yv_lr r h G c1.2.1, ← yv_lr r h G c1.2.2]
      exact Iff.rfl
    · obtain rfl := List.mem_singleton.mp hg
      rw [← F2 c2, ← pt_closed r h (H.1 _), ← yv_lr r h G (o5 c2)]
      exact Iff.rfl
    · obtain rfl := List.mem_singleton.mp hg
      obtain ⟨⟨la, lm, lc⟩, mk, -⟩ := o6 c3
      rw [← F3 c3]
      refine (fact_mul r h _ hc).trans ?_
      change imul r h _ (yv r h D t _) = yv r h D t _ ↔ _
      rw [yv_lr r h G la, yv_lr r h G lc, pt_imul r h _ (H.1 _)]
      obtain ⟨j, hj⟩ := H.mark mk
      rw [min_kv G M mk lm hj]
      exact ⟨fun e => ⟨j, hj, e⟩, fun ⟨i, e, e'⟩ => by rw [fn_inj (hj.symm.trans e)]; exact e'⟩
    · exact absurd hg List.not_mem_nil
  · unfold t3 at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · refine iff_of_true ?_ rfl
        change Ind r h (yv r h D t (D.1 + i))
        rw [yv_add]; exact ind_pt r h _
      · have hg := List.mem_singleton.mp hg
        split_ifs at hg with c
        · subst hg
          refine iff_of_true ?_ rfl
          change yv r h D t D.1 = pt r h [(none, [])]
          exact yv_add r h 0
        · subst hg
          refine iff_of_true ((fact_mul r h _ (j := 0) hc).mpr ?_) rfl
          change imul r h _ (yv r h D t _) = yv r h D t _
          rw [yv_add, yv_add, pt_imul r h _ (fn_nf _), mj_zero]
          congr 1; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
      rw [decide_eq_true_iff]
      change yv r h D t (D.1 + i) < yv r h D t (D.1 + j) ↔ _
      rw [yv_add, yv_add, pt_nlt r h (fn_nf _) (fn_nf _), fn_nlt]
  · unfold t4 at hg
    split_ifs at hg with c
    swap; · exact absurd hg List.not_mem_nil
    obtain ⟨m0, hm0, le0⟩ := kp_ex hi
    have un : Un D a → t a = fn (kv D a) := by
      rintro ⟨m, -, hm, nl⟩
      obtain ⟨j, hj⟩ := H.mark hm
      rw [H.lt_iff G (G.mk_lr hm) c, hj] at nl
      rcases nlt_tri (H.1 a) (fn_nf j) with k | k | k
      · obtain ⟨i, -, e⟩ := below_fn (H.1 a) k
        rw [min_kv G M hm c e]; exact e
      · rw [min_kv G M hm c k]; exact k
      · exact absurd k nl
    have not (n : ¬ Un D a) : nlt (fn i) (t a) = true := by
      have l : Lt D m0 a := by
        by_contra l
        exact n ⟨m0, G.lr_lt (G.mk_lr hm0), hm0, l⟩
      rw [H.lt_iff G (G.mk_lr hm0) c] at l
      obtain ⟨j, hj⟩ := H.mark hm0
      have := min_kv G M hm0 (G.mk_lr hm0) hj
      rw [hj] at l
      rcases Nat.lt_or_ge i j with k | k
      · exact nlt_trans ((fn_nlt _ _).mpr k) l
      · have : i = j := by omega
        rw [this]; exact l
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [decide_eq_true_iff]
      change yv r h D t a < yv r h D t (D.1 + i) ↔ _
      rw [yv_lr r h G c, yv_add, pt_nlt r h (H.1 _) (fn_nf _)]
      by_cases u : Un D a
      · rw [un u, fn_nlt]; exact ⟨fun k => ⟨u, k⟩, fun k => k.2⟩
      · exact iff_of_false (fun k => by rw [nlt_asymm (not u)] at k; exact Bool.false_ne_true k) fun k => u k.1
    · obtain rfl := List.mem_singleton.mp hg
      rw [decide_eq_true_iff]
      change yv r h D t (D.1 + i) < yv r h D t a ↔ _
      rw [yv_lr r h G c, yv_add, pt_nlt r h (fn_nf _) (H.1 _)]
      by_cases u : Un D a
      · rw [un u, fn_nlt]; exact ⟨fun k _ => k, fun k => k u⟩
      · exact iff_of_true (not u) fun k => absurd k u
  · exact absurd S n

/-- **Every copy of the translation comes from letters with the facts of the pattern.** -/
theorem of_tr (G : Good D) {z : Fin (tr D).1 → (plus r h).Iter I} (H : Cop r h (patx (tr D)) z) : Stat D ∧ ∃ t : ℕ → Nm I, LT D t ∧ z = ye r h D t := by
  classical
  have H := (cop_codes r h (tr D) z).mp H
  have nn : (tr D).1 = D.1 + kp D := rfl
  have st : Stat D := by
    by_contra n
    have n0 : 0 < D.1 := by
      by_contra c
      refine n fun f hf _ => ?_
      have := (G.2.2 f hf).2.1.1
      omega
    have hc : In (tr D).1 (0, 0, 0, 0) := in3 (by omega) (by omega) (by omega)
    have := (H _ (mem_tr.mpr (.inr (.inr (.inr (.inr ⟨n, rfl⟩))))) hc).mpr rfl
    exact lt_irrefl _ (show z ⟨0, hc.1⟩ < z ⟨0, hc.1⟩ from this)
  have ex (a : ℕ) : ∃ s : Nm I, nf s = s ∧ ∀ l : Lr D a, z ⟨a, by have := G.lr_lt l; omega⟩ = pt r h [s] := by
    by_cases l : Lr D a
    · have ha := G.lr_lt l
      have hc : In (tr D).1 (4, a, a, a) := in3 (by omega) (by omega) (by omega)
      have : Ind r h (z ⟨a, hc.1⟩) := (H ((4, a, a, a), true) (mem_tr.mpr (.inl ⟨a, ha, by rw [t1, if_pos l]; exact List.mem_singleton_self _⟩)) hc).mpr rfl
      obtain ⟨s, hs⟩ := (ind_iff r h _).mp this
      exact ⟨nf s, nf_idem s, fun _ => hs.trans (pt_nf r h s).symm⟩
    · exact ⟨fn 0, fn_nf 0, fun k => absurd k l⟩
  choose t n e using ex
  -- the added points
  have ch (i : ℕ) : ∀ hi : i < kp D, z ⟨D.1 + i, by omega⟩ = pt r h [fn i] := by
    have m3 {i : ℕ} (hi : i < kp D) {g : Cd × Bool} (hg : g ∈ t3 D i) : g ∈ (tr D).2 := mem_tr.mpr (.inr (.inr (.inl ⟨i, hi, hg⟩)))
    induction i with
    | zero =>
      intro hi
      have hc : In (tr D).1 (3, D.1, D.1, D.1) := in3 (by omega) (by omega) (by omega)
      have := (H ((3, D.1, D.1, D.1), true) (m3 hi (by simp [t3])) hc).mpr rfl
      exact this
    | succ i ih =>
      intro hi
      have hc : In (tr D).1 (5 + 0, D.1 + i, D.1 + (i+1), D.1 + (i+1)) :=
        in3 (by omega) (by omega) (by omega)
      have := (H ((5 + 0, D.1 + i, D.1 + (i+1), D.1 + (i+1)), true) (m3 hi (by simp [t3])) hc).mpr rfl
      have := (fact_mul r h z hc).mp this
      rw [ih (by omega)] at this
      rw [← this, pt_imul r h _ (fn_nf _), mj_zero]
  have e' {a : ℕ} (l : Lr D a) (k : a < (tr D).1) : z ⟨a, k⟩ = pt r h [t a] := e a l
  have hz : z = ye r h D t := by
    funext ⟨a, ha⟩
    change _ = yv r h D t a
    by_cases c : a < D.1
    · by_cases l : Lr D a
      · rw [yv_lr r h G l]; exact e a l
      · rw [yv_no r h c l]
        have hc : In (tr D).1 (1, a, a, a) := ⟨ha, ha, ha⟩
        have : iadd r h (z ⟨a, ha⟩) (z ⟨a, ha⟩) = z ⟨a, ha⟩ :=
          (H ((1, a, a, a), true) (mem_tr.mpr (.inl ⟨a, c, by rw [t1, if_neg l]; exact List.mem_singleton_self _⟩)) hc).mpr rfl
        obtain ⟨L, hL⟩ := MainMeasSum.all_named r h (z ⟨a, ha⟩)
        rw [← hL] at this ⊢
        by_contra ne
        rw [iadd_pt] at this
        obtain ⟨s, g, q⟩ := MainMeasSum.sample_eq r h _ _ (MainMeasSum.supp L) this
        rw [MainMeasSum.ev_append] at q
        have q0 : MainMeasSum.ev s L = 0 := add_left_cancel (q.trans (add_zero _).symm)
        refine ne (le_antisymm (not_lt.mp fun k => ?_) (MainMeasExp.zero_le r h _))
        rw [MainMeasPat.lt_at r h g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => MainMeasSum.over_supp L ht), q0] at k
        exact lt_irrefl _ k
    · obtain ⟨i, rfl⟩ : ∃ i, a = D.1 + i := ⟨a - D.1, by omega⟩
      rw [yv_add]; exact ch i (by omega)
  refine ⟨st, t, ⟨n, fun f hf => ?_⟩, hz⟩
  obtain ⟨-, inn, o5, o6⟩ := G.2.2 f hf
  have m2 {g : Cd × Bool} (hg : g ∈ t2 D f) : g ∈ (tr D).2 := mem_tr.mpr (.inr (.inl ⟨f, hf, hg⟩))
  have la : f.1.2.1 < (tr D).1 := by have := inn.1; omega
  have lb : f.1.2.2.1 < (tr D).1 := by have := inn.2.1; omega
  have lc : f.1.2.2.2 < (tr D).1 := by have := inn.2.2; omega
  have lt {f : Cd × Bool} (hf : f ∈ D.2) (k : f.1.1 = 0) (ha : Lr D f.1.2.1) (hb : Lr D f.1.2.2.1) :
      nlt (t f.1.2.1) (t f.1.2.2.1) = true ↔ f.2 = true := by
    have la := G.lr_lt ha
    have lb := G.lr_lt hb
    have hc : In (tr D).1 (0, f.1.2.1, f.1.2.2.1, f.1.2.1) := in3 (by omega) (by omega) (by omega)
    have := H ((0, f.1.2.1, f.1.2.2.1, f.1.2.1), f.2) (mem_tr.mpr (.inr (.inl ⟨f, hf, by rw [t2, if_pos ⟨k, ha, hb⟩]; exact List.mem_singleton_self _⟩))) hc
    rw [← this, ← pt_nlt r h (n _) (n _), ← e' ha hc.1, ← e' hb hc.2.1]
    exact Iff.rfl
  refine ⟨lt hf, fun k => ?_, fun k => ?_⟩
  · have hc : In (tr D).1 (2, f.1.2.1, f.1.2.1, f.1.2.1) := ⟨la, la, la⟩
    have := H ((2, f.1.2.1, f.1.2.1, f.1.2.1), f.2) (m2 (by rw [t2, if_neg (by omega), if_pos k]; exact List.mem_singleton_self _)) hc
    rw [← this, ← pt_closed r h (n _), ← e' (o5 k) la]
    exact Iff.rfl
  · obtain ⟨⟨a1, a2, a3⟩, mk, -⟩ := o6 k
    have hc : In (tr D).1 (5 + kv D f.1.2.2.1, f.1.2.1, f.1.2.2.2, f.1.2.1) := ⟨la, lc, la⟩
    have K := H ((5 + kv D f.1.2.2.1, f.1.2.1, f.1.2.2.2, f.1.2.1), f.2)
      (m2 (by rw [t2, if_neg (by omega), if_neg (by omega), if_pos k]; exact List.mem_singleton_self _)) hc
    have K := (fact_mul r h z hc).symm.trans K
    rw [e' a1 la, e' a3 lc, pt_imul r h _ (n _)] at K
    -- the mark has the right number
    have hm : t f.1.2.2.1 = fn (kv D f.1.2.2.1) := by
      generalize f.1.2.2.1 = m at mk a2
      have km := kp_lt G mk
      have lm := G.lr_lt a2
      have un : Un D m := by
        refine ⟨m, lm, mk, ?_⟩
        rintro ⟨f', hf', f1, f2, e1, e2⟩
        have := (lt hf' f2 (e1.symm ▸ a2) (e2.symm ▸ a2)).mpr f1
        rw [e1, e2, nlt_irrefl] at this; exact Bool.false_ne_true this
      have m4 {g : Cd × Bool} (hg : g ∈ t4 D m (kv D m)) : g ∈ (tr D).2 := mem_tr.mpr (.inr (.inr (.inr (.inl ⟨m, lm, _, km, hg⟩))))
      have i1 : m < (tr D).1 := by omega
      have i2 : D.1 + kv D m < (tr D).1 := by omega
      have h1 := H ((0, m, D.1 + kv D m, m), decide (Un D m ∧ kv D m < kv D m)) (m4 (by rw [t4, if_pos a2]; exact List.mem_cons_self)) ⟨i1, i2, i1⟩
      have h2 := H ((0, D.1 + kv D m, m, m), decide (Un D m → kv D m < kv D m)) (m4 (by rw [t4, if_pos a2]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        ⟨i2, i1, i1⟩
      have h1 : ¬ z ⟨m, i1⟩ < z ⟨D.1 + kv D m, i2⟩ := fun k => lt_irrefl _ (of_decide_eq_true (h1.mp k)).2
      have h2 : ¬ z ⟨D.1 + kv D m, i2⟩ < z ⟨m, i1⟩ := fun k => lt_irrefl _ (of_decide_eq_true (h2.mp k) un)
      have := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      rw [e' a2 i1, ch _ km, pt_inj r h (n _) (fn_nf _)] at this
      exact this
    rw [← K]
    exact ⟨fun ⟨i, q, q'⟩ => by rw [fn_inj (hm.symm.trans q)]; exact q', fun q => ⟨_, hm, q⟩⟩

end

end LogicUnity.CrossRepo.MainMeasPrd

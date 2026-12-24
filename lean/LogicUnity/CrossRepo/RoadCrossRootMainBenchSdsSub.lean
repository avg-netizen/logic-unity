import LogicUnity.CrossRepo.RoadCrossRootMainBenchSdsDef

/-!
# What "same seed" adds, and what it does not

* `sds_same_maps`: **the maps that carry copies to copies are the same as without the relation.** So the relation follows from recovery: every map that keeps +, · and
  powers by marks keeps it.
* `frl_forces`: if p and q have the same seed, then a pattern of `frl` says so: in all its copies in all worlds the two points have the same seed. `frl_never_apart`: **no
  pattern of `frl` says that two letters have different seeds**: each has a copy, in every world, in which all letters have the same seed as ω. `same_new`: two closed sets
  with the same facts of `frl`, and with different facts "same seed".
* `sds_const`, `sds_const_iff`: the constants of the level are still exactly the points without seeds.
* `sds_not_rigid`: there is a pattern with a seed and a power whose copies are not the images of one copy.
* `sds_all`: the results together.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt norm val val_norm)
open LogicUnity.CrossRepo.MainMeasSum (val_append)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu ptS ptS_finite let_mem)
open LogicUnity.CrossRepo.MainMeasFrl
open LogicUnity.CrossRepo.MainMeasSds

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The relation and the other relations -/

/-- **The maps that carry copies to copies are the same as without the relation "same seed".** -/
theorem sds_same_maps (w w' : Iterate.{u, v}) (g : (times w.reg w.unc).Iter w.I → (times w'.reg w'.unc).Iter w'.I) : sds.Carries w w' g ↔ frl.Carries w w' g :=
  (sds_recover w w' g).trans (frl_recover w w' g).symm

/-- **If p and q have the same seed, a pattern of `frl` says so.** -/
theorem frl_forces (w : Iterate.{u, v}) {p q : (times w.reg w.unc).Iter w.I} (H : Sm w.reg w.unc p q) : ∃ (D : FPat) (a b : Fin D.1.1),
    (∃ x, frl.Copy D w x ∧ x a = p ∧ x b = q) ∧ ∀ (w' : Iterate.{u, v}) (y), frl.Copy D w' y → Sm w'.reg w'.unc (y a) (y b) := by
  obtain ⟨m, y, y', h1, h2, l1, l2⟩ := H
  obtain ⟨D, x, hx, s⟩ := in_copyF w {p, q, m, y, y'} (by simp)
  obtain ⟨a, rfl⟩ := s (show p ∈ _ by simp)
  obtain ⟨b, rfl⟩ := s (show q ∈ _ by simp)
  obtain ⟨c, rfl⟩ := s (show m ∈ _ by simp)
  obtain ⟨d, rfl⟩ := s (show y ∈ _ by simp)
  obtain ⟨e, rfl⟩ := s (show y' ∈ _ by simp)
  refine ⟨D, a, b, ⟨x, hx, rfl, rfl⟩, fun w' z hz => ⟨z c, z d, z e, ?_, ?_, ?_, ?_⟩⟩
  · exact (copies_relf D hx hz 6 (by norm_num) a c d).mp h1
  · exact (copies_relf D hx hz 6 (by norm_num) b c e).mp h2
  · exact not_lt.mp fun k => not_lt.mpr l1 ((copies_relf D hx hz 0 (by norm_num) d b b).mpr k)
  · exact not_lt.mp fun k => not_lt.mpr l2 ((copies_relf D hx hz 0 (by norm_num) e a a).mpr k)

/-- **No pattern of `frl` says that two letters have different seeds**: in the least copy, in every world, any two letters are in the relation. -/
theorem frl_never_apart (D : FPat) (w : Iterate.{u, v}) : ∃ x, frl.Copy D w x ∧ ∀ a b, IndA w.reg w.unc (x a) ∧ IndM w.reg w.unc (x a) →
    IndA w.reg w.unc (x b) ∧ IndM w.reg w.unc (x b) → Sm w.reg w.unc (x a) (x b) := by
  refine ⟨lcF D w, (frl_least D w).1, fun a b ha hb => ?_⟩
  have go (a : Fin D.1.1) (ha : IndA w.reg w.unc (lcF D w a) ∧ IndM w.reg w.unc (lcF D w a)) : ∃ l : List ℕ, lcF D w a = ptx w.reg w.unc [[(none, l)]] := by
    obtain ⟨M, hM⟩ := frl_seedless.{u, v} D a
    have e : lcF D w a = ptx w.reg w.unc (cx M w.I) := hM w
    rw [e] at ha ⊢
    obtain ⟨t, ht, k⟩ := let_mem w.reg w.unc ha
    obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨L', -, rfl⟩ := List.mem_map.mp hL
    obtain ⟨⟨_ | i, l⟩, -, rfl⟩ := List.mem_map.mp ht
    · exact ⟨l, k⟩
    · exact i.elim
  obtain ⟨l, e⟩ := go a ha
  obtain ⟨l', e'⟩ := go b hb
  rw [e, e', sm_let]

/-- ω, κ_i and κ_i^(ω^ω). -/
def tq {I : Type v} (i : I) (a : ℕ) : Nm I := if a = 2 then fn 0 else if a = 3 then (some i, []) else (some i, [1])

theorem tq_up {I : Type v} [LinearOrder I] (i : I) : Up (tq i) 5 := by
  refine ⟨fun a _ => by unfold tq; split_ifs <;> rfl, fun a b ha hb k => ?_⟩
  unfold S5 at ha hb
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by omega
  · rfl
  · rfl
  · rw [MainMeasExp.nlt_iff]; exact .inr ⟨rfl, by simp only [tq]; norm_num [MainMeasCalc.val, MainCoitPart.W_pos]⟩

theorem tq_nop {I : Type v} [LinearOrder I] (i : I) : NoP (tq i) 5 := by
  intro a b c ha hb hc
  unfold S5 at ha hb hc
  by_cases c4 : c = 4
  swap
  · exact pwn_nil (by unfold tq; split_ifs <;> first | rfl | omega)
  subst c4
  rw [pwn_iff]
  rintro ⟨j, e1, e2, e3⟩
  by_cases b2 : b = 2
  swap
  · have : (tq i b).1 = none := congrArg Prod.fst e1
    unfold tq at this
    rw [if_neg b2] at this
    split_ifs at this
  subst b2
  obtain rfl : j = 0 := (fn_inj ((fn_nf 0).symm.trans e1)).symm
  obtain rfl | rfl | rfl : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  · exact Option.some_ne_none i e2
  · have e3 : ([1] : List ℕ) = [0] := e3
    simp at e3
  · have e3 : ([1] : List ℕ) = [1, 0] := e3
    simp at e3

/-- **The relation says something new**: in every world with two seeds there are two closed sets, {0, 1, ω, κ, κ'} and {0, 1, ω, κ, κ^(ω^ω)}, with the same facts of
`frl`; in the second one the last two points have the same seed, in the first one they have not. -/
theorem same_new (w : Iterate.{u, v}) {i j : w.I} (l : i < j) : ∃ x y : Fin 5 → (times w.reg w.unc).Iter w.I,
    (StrictMono x ∧ Cf w.reg w.unc (range x)) ∧ (StrictMono y ∧ Cf w.reg w.unc (range y)) ∧
    (∀ k < 7, ∀ a b c, relf w.reg w.unc k (x a) (x b) (x c) ↔ relf w.reg w.unc k (y a) (y b) (y c)) ∧
    ¬ Sm w.reg w.unc (x 3) (x 4) ∧ Sm w.reg w.unc (y 3) (y 4) := by
  have U := t3_up l
  have U' := tq_up i
  have P : NoP (t3 i j) 5 := fun _ _ _ _ _ _ => pwn_nil (t3_nil i j _)
  have e3 (t : ℕ → Nm w.I) : tw w.reg w.unc 5 t 3 = ptx w.reg w.unc [[t 3]] := tw_let w.reg w.unc (a := 3) (by decide)
  have e4 (t : ℕ → Nm w.I) : tw w.reg w.unc 5 t 4 = ptx w.reg w.unc [[t 4]] := tw_let w.reg w.unc (a := 4) (by decide)
  refine ⟨tw w.reg w.unc 5 (t3 i j), tw w.reg w.unc 5 (tq i), ⟨tw_mono _ _ U, tw_cf _ _ U (by norm_num) rfl⟩, ⟨tw_mono _ _ U', tw_cf _ _ U' (by norm_num) rfl⟩,
    fun k _ => tw_relf w w (al_of U U' rfl rfl fun a b c ha hb hc => iff_of_false (P a b c ha hb hc) (tq_nop i a b c ha hb hc)) k, ?_, ?_⟩
  · rw [e3, e4, sm_let]
    exact fun e => l.ne (Option.some_injective _ e)
  · rw [e3, e4, sm_let]; rfl

/-! ### Constants -/

/-- **Every point without a seed is a constant of the level**: one pattern that occurs in all worlds has a place with this value in all copies in all worlds. -/
theorem sds_const (M : N0) : ∃ (D : SPat) (a : Fin D.1.1), (∀ w : Iterate.{u, v}, sds.Occurs D w) ∧
    ∀ (w : Iterate.{u, v}) (x), sds.Copy D w x → x a = ptx w.reg w.unc (cx M w.I) := by
  obtain ⟨D, a, H⟩ := frl_const.{u, v} M
  let W : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, PEmpty.{v+1}⟩
  obtain ⟨x, hx⟩ := frl_occurs D W
  have C := copF_closed W.reg W.unc D.2.full D.2.2 hx
  obtain ⟨p, e, hp, -⟩ := sds_types W D.1.1 x C.1 C.2
  refine ⟨p, Fin.cast e.symm a, fun w => (sds_occurs p w).mpr (.inr ?_), fun w y hy => ?_⟩
  · have := ((sds_occurs p W).mp ⟨_, hp⟩).resolve_left (not_infinite_iff_finite.mpr (inferInstanceAs (Finite PEmpty)))
    rw [show Nat.card W.I = 0 from Nat.card_of_isEmpty (α := PEmpty)] at this
    exact this.trans (Nat.zero_le _)
  · have key : frl.Copy D w fun b => y (Fin.cast e.symm b) := copy_of_relf D hx fun k hk b c d => by
      have := copies_rels p (w := W) (w' := w) hp hy k (by omega) (Fin.cast e.symm b) (Fin.cast e.symm c) (Fin.cast e.symm d)
      rw [rels_relf _ _ (by omega), rels_relf _ _ (by omega)] at this
      exact this
    exact H w _ key

/-- **The constants are exactly the points without a seed.** -/
theorem sds_const_iff (w : Iterate.{u, v}) (p : sds.Pt w) : (∃ (D : SPat) (a : Fin D.1.1), (∃ x, sds.Copy D w x ∧ x a = p) ∧
    ∀ (w' : Iterate.{u, v}) (x y), sds.Copy D w' x → sds.Copy D w' y → x a = y a) ↔ ∃ M : N0, p = ptx w.reg w.unc (cx M w.I) := by
  constructor
  · rintro ⟨D, a, ⟨x, hx, rfl⟩, H⟩
    have wf : WellFoundedLT (w.I ⊕ₗ w.I) := ⟨Sum.lex_wf w.wf.wf w.wf.wf⟩
    let W : Iterate.{u, v} := ⟨w.θ, w.reg, w.unc, w.I ⊕ₗ w.I⟩
    choose nm hnm using ptx_onto w.reg w.unc (I := w.I)
    have go {σ : w.I → W.I} (hσ : StrictMono σ) : sds.Copy D W ((fun p => ptx W.reg W.unc (rnx σ (nm p))) ∘ x) :=
      (sds_recover w W _).mpr (shift_move w.reg w.unc W.reg W.unc hσ fun N => (ren_eq w.reg w.unc W.reg W.unc hσ _ _).mpr (hnm _)) D x hx
    have := H W _ _ (go (σ := fun i => Sum.inlₗ i) Sum.Lex.inl_strictMono) (go (σ := fun i => Sum.inrₗ i) Sum.Lex.inr_strictMono)
    obtain ⟨M, hM⟩ := no_seed w.reg w.unc (σ := fun i => (Sum.inlₗ i : w.I ⊕ₗ w.I)) (τ := fun i => Sum.inrₗ i) Sum.Lex.inl_strictMono Sum.Lex.inr_strictMono
      (fun i => Sum.Lex.inl_lt_inr i i) this
    exact ⟨M, (hnm _).symm.trans hM⟩
  · rintro ⟨M, rfl⟩
    obtain ⟨D, a, o, H⟩ := sds_const.{u, v} M
    obtain ⟨x, hx⟩ := o w
    exact ⟨D, a, ⟨x, hx, H w x hx⟩, fun w' x y hx hy => (H w' x hx).trans (H w' y hy).symm⟩

/-! ### Copies that are not images -/

/-- The exponents 0, 1, m. -/
def f6 (m a : ℕ) : ℕ := if a = 3 then 0 else if a = 4 then 1 else m

/-- ω, κ, κ^ω, κ^(ω^m) for a seed κ. -/
def ts {I : Type v} (i : I) (m a : ℕ) : Nm I := if a = 2 then fn 0 else (some i, (fn (I := I) (f6 m a)).2)

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

theorem ts_up (i : I) {m : ℕ} (l : 3 ≤ m) : Up (ts i m) 6 := by
  refine ⟨fun a _ => ?_, fun a b ha hb k => ?_⟩
  · unfold ts
    split_ifs
    · exact fn_nf 0
    · exact Prod.ext rfl (show norm (fn (I := I) (f6 m a)).2 = _ from congrArg (fun p : Nm I => p.2) (fn_nf (I := I) (f6 m a)))
  · unfold S5 at ha hb
    unfold ts
    rw [if_neg (show b ≠ 2 by omega), MainMeasPcl.nlt_lex]
    split_ifs with a2
    · exact .inl (WithBot.bot_lt_coe i)
    · refine .inr ⟨rfl, ?_⟩
      change val.{0} (fn (I := I) (f6 m a)).2 < val.{0} (fn (I := I) (f6 m b)).2
      rw [fn_val, fn_val, Nat.cast_lt]
      unfold f6; split_ifs <;> omega

theorem ts_pw (i : I) {m : ℕ} (l : 3 ≤ m) {a b c : ℕ} (ha : S5 6 a) (_ : S5 6 b) (hc : S5 6 c) : Pwn (ts i m a) (ts i m b) (ts i m c) ↔ b = 2 ∧ a = 3 ∧ c = 4 := by
  unfold S5 at ha hc
  by_cases b2 : b = 2
  swap
  · refine iff_of_false ?_ fun e => b2 e.1
    rw [pwn_iff]
    rintro ⟨j, e, -⟩
    unfold ts at e
    rw [if_neg b2] at e
    exact Option.some_ne_none i (congrArg (fun p : Nm I => p.1) e)
  subst b2
  by_cases a2 : a = 2
  · subst a2
    refine iff_of_false ?_ (by omega)
    by_cases c2 : c = 2
    · subst c2; exact pwn_irr rfl
    · rw [pwn_iff]
      rintro ⟨j, -, e, -⟩
      unfold ts at e
      rw [if_neg c2] at e
      exact Option.some_ne_none i e
  by_cases c2 : c = 2
  · subst c2; exact iff_of_false (pwn_nil rfl) (by omega)
  have : Pwn (ts i m a) (ts i m 2) (ts i m c) ↔ Pwn (fn (I := I) (f6 m a)) (fn 0) (fn (f6 m c)) := by
    unfold ts
    rw [if_neg a2, if_neg c2, pwn_iff, pwn_iff]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr (iff_of_true rfl rfl) Iff.rfl)
  rw [this, pwn_fn]
  obtain rfl | rfl | rfl : a = 3 ∨ a = 4 ∨ a = 5 := by omega
  all_goals obtain rfl | rfl | rfl : c = 3 ∨ c = 4 ∨ c = 5 := by omega
  all_goals simp [f6]
  all_goals omega

/-- The facts do not depend on the seed or on m. -/
theorem ts_alike {I : Type v} {J : Type v} [LinearOrder I] [LinearOrder J] (i : I) (j : J) {m n : ℕ} (l : 3 ≤ m) (l' : 3 ≤ n) : Alike8 (ts i m) (ts j n) (S5 6) := by
  have go {K : Type _} [LinearOrder K] (k : K) (m a : ℕ) : nf (ts k m a) = fn 0 ↔ a = 2 := by
    unfold ts
    split_ifs with c
    · exact iff_of_true (fn_nf 0) c
    · exact iff_of_false (fun e => Option.some_ne_none k (congrArg (fun p : Nm K => p.1) e)) c
  have go1 {K : Type _} (k : K) (m a b : ℕ) : (ts k m a).1 = (ts k m b).1 ↔ (a = 2 ↔ b = 2) := by
    unfold ts
    by_cases c : a = 2 <;> by_cases d : b = 2 <;> simp [c, d, fn]
  exact ⟨⟨⟨fun a b ha hb => ((ts_up i l).iff a b ha hb).trans ((ts_up j l').iff a b ha hb).symm, fun a b c ha hb hc => (ts_pw i l ha hb hc).trans (ts_pw j l' ha hb hc).symm⟩,
    fun a _ => (go i m a).trans (go j n a).symm⟩, fun a b _ _ => (go1 i m a b).trans (go1 j n a b).symm⟩

end

theorem tw_rels (w w' : Iterate.{u, v}) {n : ℕ} {t : ℕ → Nm w.I} {t' : ℕ → Nm w'.I} (H : Alike8 t t' (S5 n)) (k : ℕ) (a b c : Fin n) :
    rels w.reg w.unc k (tw w.reg w.unc n t a) (tw w.reg w.unc n t b) (tw w.reg w.unc n t c) ↔
      rels w'.reg w'.unc k (tw w'.reg w'.unc n t' a) (tw w'.reg w'.unc n t' b) (tw w'.reg w'.unc n t' c) := by
  unfold tw
  rw [rels_tss, rels_tss]; exact tss_sub H k (w5_wi a.2) (w5_wi b.2) (w5_wi c.2)

/-- What a letter tells about its name. -/
theorem let_rd {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] {a b : Nm J} (e : ptx r h [[a]] = ptx r h [[b]]) :
    a.1 = b.1 ∧ val.{0} a.2 = val b.2 := by
  rw [ptx_nf r h a, ptx_nf r h b] at e
  have e := (let_eq r h (nf_idem a) (nf_idem b)).mp e
  refine ⟨show (nf a).1 = (nf b).1 by rw [e], ?_⟩
  have : val.{0} (nf a).2 = val (nf b).2 := by rw [e]
  exact (val_norm a.2).symm.trans (this.trans (val_norm b.2))

/-- **There is a pattern with a seed and a power whose copies are not the images of one copy**, in whatever world, under the embeddings of the level: the pattern of
{0, 1, ω, κ, κ^ω, κ^(ω^3)}. With κ^(ω^4) in place of κ^(ω^3) it is another copy; an embedding adds one ordinal on the left of the exponents 0, 1, 3. -/
theorem sds_not_rigid : ∃ D : SPat, (∃ x m y, Tru D.1 (6, x, m, y)) ∧ 0 < nS D.1 ∧ ¬ ∃ (W : Iterate.{u, v}) (c : Fin D.1.1 → (times W.reg W.unc).Iter W.I), sds.Copy D W c ∧
    ∀ (w : Iterate.{u, v}) (y : Fin D.1.1 → (times w.reg w.unc).Iter w.I), sds.Copy D w y → ∃ g, sds.Emb W w g ∧ y = g ∘ c := by
  let w : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, ULift.{v} (Fin 1)⟩
  let i : w.I := ULift.up 0
  have U := ts_up i (m := 3) le_rfl
  obtain ⟨D, e, hx, -⟩ := sds_types w 6 _ (tw_mono w.reg w.unc U) (tw_cf w.reg w.unc U (by norm_num) rfl)
  have hy : sds.Copy D w (tw w.reg w.unc 6 (ts i 4) ∘ Fin.cast e) :=
    (same_rels (fun k _ => tw_rels w w (ts_alike i i le_rfl (by norm_num)) k) D (Fin.cast e)).mp hx
  let s (a : Fin 6) : Fin D.1.1 := Fin.cast e.symm a
  have rd (m : ℕ) (a : Fin 6) (l : 2 ≤ a.1) : tw w.reg w.unc 6 (ts i m) (Fin.cast e (s a)) = ptx w.reg w.unc [[ts i m a]] := tw_let w.reg w.unc l
  refine ⟨D, ⟨3, 2, 4, ?_⟩, ?_, ?_⟩
  · have e' : D.1.1 = 6 := e
    have hc : In D.1.1 (6, 3, 2, 4) := ⟨by rw [e']; norm_num, by rw [e']; norm_num, by rw [e']; norm_num⟩
    refine (copS_tru w.reg w.unc D.2.full hx _ (by norm_num) hc).mpr ?_
    rw [px_eq _ _ _ hc.1, px_eq _ _ _ hc.2.1, px_eq _ _ _ hc.2.2]
    exact ⟨(some i, []), 0, rfl, rfl, rfl⟩
  · by_contra c
    let W : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, PEmpty.{v+1}⟩
    obtain ⟨z, hz⟩ := (sds_occurs D W).mpr (.inr (by omega))
    have T := fun k hk a b c => copies_rels D (w := w) (w' := W) hx hz k hk (s a) (s b) (s c)
    have li (a : Fin 6) (l : 2 ≤ a.1) : ∃ t : Nm W.I, nf t = t ∧ z (s a) = ptx W.reg W.unc [[t]] := by
      refine (letter_iff W.reg W.unc _).mp ⟨(T 3 (by norm_num) a a a).mp ?_, (T 4 (by norm_num) a a a).mp ?_⟩
      · change IndA w.reg w.unc (tw w.reg w.unc 6 (ts i 3) (Fin.cast e (s a)))
        rw [rd 3 a l]; exact indA_one _ _ _
      · change IndM w.reg w.unc (tw w.reg w.unc 6 (ts i 3) (Fin.cast e (s a)))
        rw [rd 3 a l]; exact indM_let _ _ _
    obtain ⟨⟨_ | j, l⟩, -, e2⟩ := li 2 le_rfl
    swap
    · exact j.elim
    obtain ⟨⟨_ | j, l'⟩, -, e3⟩ := li 3 (by decide)
    swap
    · exact j.elim
    have q : Sm W.reg W.unc (z (s 2)) (z (s 3)) := by rw [e2, e3, sm_let]
    have q : Sm w.reg w.unc (tw w.reg w.unc 6 (ts i 3) (Fin.cast e (s 2))) (tw w.reg w.unc 6 (ts i 3) (Fin.cast e (s 3))) := (T 7 (by norm_num) 2 3 3).mpr q
    rw [rd 3 2 le_rfl, rd 3 3 (by decide), sm_let] at q
    exact Option.some_ne_none i q.symm
  · rintro ⟨W, c, -, A⟩
    -- the letters of c, from one of the two copies
    have key {m : ℕ} (H : ∃ g, sds.Emb W w g ∧ tw w.reg w.unc 6 (ts i m) ∘ Fin.cast e = g ∘ c) {x y : Nm W.I} (ex : c (s 3) = ptx W.reg W.unc [[x]])
        (ey : c (s 5) = ptx W.reg W.unc [[y]]) : val.{0} y.2 = m := by
      obtain ⟨g, ⟨e1, u1, m1, G⟩, k⟩ := H
      have k3 : ptx w.reg w.unc [[ts i m 3]] = ptx w.reg w.unc [[kp e1 u1 x]] := (rd m 3 (by decide)).symm.trans ((congrFun k (s 3)).trans ((congrArg g ex).trans (G _)))
      have k5 : ptx w.reg w.unc [[ts i m 5]] = ptx w.reg w.unc [[kp e1 u1 y]] := (rd m 5 (by decide)).symm.trans ((congrFun k (s 5)).trans ((congrArg g ey).trans (G _)))
      obtain ⟨a1, a2⟩ := let_rd _ _ k3
      obtain ⟨b1, b2⟩ := let_rd _ _ k5
      obtain ⟨_ | j, l⟩ := x
      · exact absurd a1 (Option.some_ne_none i)
      obtain ⟨_ | j', l'⟩ := y
      · exact absurd b1 (Option.some_ne_none i)
      have jj : j' = j := m1.injective ((Option.some_injective _ b1).symm.trans (Option.some_injective _ a1))
      subst jj
      have a2 : (0 : Ordinal.{0}) = val (u1 j' ++ l) := a2
      have b2 : val.{0} (fn (I := w.I) m).2 = val (u1 j' ++ l') := b2
      rw [val_append] at a2 b2
      have z : val.{0} (u1 j') = 0 := le_antisymm (le_self_add.trans a2.ge) (zero_le (a := _))
      rw [z, zero_add, fn_val] at b2
      exact b2.symm
    have H3 := A w _ hx
    have H4 := A w _ hy
    have li (a : Fin 6) (l : 2 ≤ a.1) : ∃ t : Nm W.I, nf t = t ∧ c (s a) = ptx W.reg W.unc [[t]] := by
      obtain ⟨g, Mv, k⟩ := H3
      have k : tw w.reg w.unc 6 (ts i 3) (Fin.cast e (s a)) = g (c (s a)) := congrFun k (s a)
      rw [rd 3 a l] at k
      refine (letter_iff W.reg W.unc _).mp ⟨(move_relf W.reg W.unc w.reg w.unc Mv 3 (c (s a)) (c (s a)) (c (s a))).mp ?_,
        (move_relf W.reg W.unc w.reg w.unc Mv 4 (c (s a)) (c (s a)) (c (s a))).mp ?_⟩
      · change IndA w.reg w.unc _; rw [← k]; exact indA_one _ _ _
      · change IndM w.reg w.unc _; rw [← k]; exact indM_let _ _ _
    obtain ⟨x, -, ex⟩ := li 3 (by decide)
    obtain ⟨y, -, ey⟩ := li 5 (by decide)
    have := (key H3 ex ey).symm.trans (key H4 ex ey)
    exact absurd (Nat.cast_injective this) (by norm_num)

/-! ### The results together -/

/-- **The level of finite closed sets with free letters and "same seed"**: it passes the test, for all worlds; condition F; every finite set lies in a copy; the pattern of
the least closed set is a primitive recursive function of names; a pattern occurs iff the world has as many seeds as it needs, and every number is needed by some pattern;
the maps that carry copies to copies are those that keep the true facts of +, · and powers by marks. No large cardinal is used. -/
theorem sds_all : (sds.{u, v}).Passes ∧ (sds.{u, v}).Common ∧ (sds.{u, v}).Few ∧ (sds.{u, v}).Lies ∧ Primrec (patS : List (Tx ℕ) → Dat) ∧
    (∀ (D : SPat) (w : Iterate.{u, v}), sds.Occurs D w ↔ Infinite w.I ∨ nS D.1 ≤ Nat.card w.I) ∧ (∀ n, ∃ D : SPat, nS D.1 = n) ∧
    (∀ (w w' : Iterate.{u, v}) (g), sds.Carries w w' g ↔ Three w.reg w.unc w'.reg w'.unc g) ∧
    ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (V : List (Tx ℕ)), CPs (patS V) ∧ IsS r h (patS V) (ptS r h (hulf V)) ∧
      ∀ S', Cf r h S' → ptS r h V ⊆ S' → ptS r h (hulf V) ⊆ S' :=
  ⟨sds_passes, sds_common, sds_few, sds_lies, patS_primrec, sds_occurs, fun n => (sds_count.{u, v} n).imp fun _ h => h.1,
    fun w w' g => (sds_recover w w' g).trans (move_iff w.reg w.unc w'.reg w'.unc g).symm, fun r h V => ⟨(patS_cp r h V).1, (patS_cp r h V).2, fun _ C => hulf_least r h V C⟩⟩

end LogicUnity.CrossRepo.MainBench

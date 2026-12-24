import LogicUnity.CrossRepo.RoadCrossRootMainBenchFrlDef

/-!
# What the patterns with free letters say, and what they do not

* `frl_const`, `frl_const_iff`: **the constants of the level are exactly the points without seeds**, as for `pcl`.
* `frl_not_rigid`: **there is a pattern with a power whose copies are not the images of one copy**, neither under renamings of the seeds nor under the larger class of
  embeddings of this level. It is the pattern of {0, 1, ω, κ, κ^ω}: the place of κ also takes the values ω^(ω^2) and ω^(ω^3) (`frl_seed_copy`).
* `frl_emb_more`: there are embeddings that are not renamings. So the same patterns with the renamings as embeddings fail the part "recover" (`frl_shift_fails`).
* `frl_all`: the results together.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu ptS ptS_finite Cl hull hull_cl sub_hull ind_name mul_name)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Constants -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

theorem add_fun {p q t t' : (times r h).Iter J} (H : Add r h p q t) (H' : Add r h p q t') : t = t' := by
  obtain ⟨A, rfl⟩ := ptx_onto r h p
  obtain ⟨B, rfl⟩ := ptx_onto r h q
  exact (add_eq r h H).trans (add_eq r h H').symm

theorem mul_fun {p q t t' : (times r h).Iter J} (i : IndA r h p) (i' : IndA r h q) (H : Mul r h p q t) (H' : Mul r h p q t') : t = t' := by
  obtain ⟨A, -, rfl⟩ := ind_name r h i
  obtain ⟨B, -, rfl⟩ := ind_name r h i'
  exact (mul_eq r h H).trans (mul_eq r h H').symm

theorem pwt_fun {p q t t' : (times r h).Iter J} (H : PwT r h p q t) (H' : PwT r h p q t') : t = t' := by
  obtain ⟨x, j, rfl, rfl, rfl⟩ := H
  obtain ⟨x', j', e1, e2, rfl⟩ := H'
  have k1 := (let_eq r h (nf_idem x) (nf_idem x')).mp ((ptx_nf r h x).symm.trans (e1.trans (ptx_nf r h x')))
  have k2 := fn_inj ((let_eq r h (fn_nf j) (fn_nf j')).mp e2)
  have m (y : Nm J) : MainMeasExp.mj j (nf y) = MainMeasExp.mj j y := by
    refine (MainMeasExp.mj_iff (t := y) (t' := MainMeasExp.mj j (nf y)) (nf_idem _)).mpr ⟨rfl, ?_⟩
    refine Eq.trans ?_ ((MainMeasExp.mj_iff (t := nf y) (t' := MainMeasExp.mj j (nf y)) (nf_idem _)).mp rfl).2
    congr 1
    exact (MainMeasCalc.val_norm y.2).symm
  rw [← k2, ← m x, ← m x', k1]

end

theorem cx_pe {J : Type w} (M : N0) (e : PEmpty.{v+1} → J) (u : PEmpty.{v+1} → List ℕ) : gx (kp e u) (cx M PEmpty.{v+1}) = cx M J := by
  unfold gx cx rnx
  rw [List.map_map]
  refine List.map_congr_left fun L _ => ?_
  rw [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t
  exacts [rfl, i.elim]

/-- **Every point without a seed is a constant of the level**: one pattern has a place with this value in all copies in all worlds. -/
theorem frl_const (M : N0) : ∃ (D : FPat) (a : Fin D.1.1), ∀ (w : Iterate.{u, v}) (x), frl.Copy D w x → x a = ptx w.reg w.unc (cx M w.I) := by
  let W : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, PEmpty.{v+1}⟩
  let V : List (Tx W.I) := [cx M W.I, [[fn 0]]]
  have C : Cl W.reg W.unc (ptS W.reg W.unc (hull V)) := hull_cl W.reg W.unc V
  have s := sub_hull W.reg W.unc V
  have C' := C.cf (s ⟨[[fn 0]], by simp [V], rfl⟩)
  obtain ⟨D, P, x, hx, ex⟩ := exists_patF W.reg W.unc (ptS_finite W.reg W.unc _) C'
  obtain ⟨a, ea⟩ : ptx W.reg W.unc (cx M W.I) ∈ range x := by rw [ex]; exact s ⟨cx M W.I, by simp [V], rfl⟩
  refine ⟨⟨D, P⟩, a, fun w y hy => ?_⟩
  rw [← ex] at C
  have mx := (copF_closed W.reg W.unc P.full P.2 hx).1
  obtain ⟨g, hg⟩ := move_exists W.reg W.unc w.reg w.unc (e := (PEmpty.elim : PEmpty.{v+1} → w.I)) (fun i => i.elim) fun _ => []
  have Mv : Move W.reg W.unc w.reg w.unc g := ⟨_, _, fun i => i.elim, hg⟩
  -- the facts at places go to y and to g ∘ x
  have ty (k : ℕ) (hk : k < 7) (b c d : Fin D.1) (H : relf W.reg W.unc k (x b) (x c) (x d)) : relf w.reg w.unc k (y b) (y c) (y d) :=
    (copies_relf ⟨D, P⟩ (w := W) (w' := w) hx hy k hk b c d).mp H
  have tg (k : ℕ) (b c d : Fin D.1) (H : relf W.reg W.unc k (x b) (x c) (x d)) : relf w.reg w.unc k (g (x b)) (g (x c)) (g (x d)) :=
    (move_relf W.reg W.unc w.reg w.unc Mv k _ _ _).mpr H
  have key : ∀ (n : ℕ) (hn : n < D.1), y ⟨n, hn⟩ = g (x ⟨n, hn⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    have low {q} (hq : q ∈ range x) (l : q < x ⟨n, hn⟩) : ∃ b : Fin D.1, x b = q ∧ y b = g (x b) := by
      obtain ⟨b, rfl⟩ := hq
      exact ⟨b, rfl, ih b (mx.lt_iff_lt.mp l) b.2⟩
    rcases C.rd (p := x ⟨n, hn⟩) ⟨_, rfl⟩ with e | e | ⟨i, i', cl⟩ | ⟨p, hp, q, hq, l1, l2, -, k⟩ | ⟨p, hp, q, hq, l1, l2, i, il, k⟩ | ⟨p, hp, q, hq, l1, l2, k⟩
    · have f : relf W.reg W.unc 1 (x ⟨n, hn⟩) (x ⟨n, hn⟩) (x ⟨n, hn⟩) := by
        change Add W.reg W.unc _ _ _
        rw [e]; exact (addx_iff W.reg W.unc _ _ _).mpr rfl
      exact (add_self w.reg w.unc (ty 1 (by norm_num) _ _ _ f)).trans (add_self w.reg w.unc (tg 1 _ _ _ f)).symm
    · have f : relf W.reg W.unc 2 (x ⟨n, hn⟩) (x ⟨n, hn⟩) (x ⟨n, hn⟩) := by
        change Mul W.reg W.unc _ _ _
        rw [e]; exact (mul_name W.reg W.unc [] [] _).mpr rfl
      have f' : relf W.reg W.unc 3 (x ⟨n, hn⟩) (x ⟨n, hn⟩) (x ⟨n, hn⟩) := by
        change IndA W.reg W.unc _
        rw [e]; exact indA_one W.reg W.unc _
      exact (one_word w.reg w.unc (ty 3 (by norm_num) _ _ _ f') (ty 2 (by norm_num) _ _ _ f)).trans
        (one_word w.reg w.unc (tg 3 _ _ _ f') (tg 2 _ _ _ f)).symm
    · have f : relf W.reg W.unc 5 (x ⟨n, hn⟩) (x ⟨n, hn⟩) (x ⟨n, hn⟩) := by
        change x ⟨n, hn⟩ = ptx W.reg W.unc [[fn 0]]
        obtain ⟨t, nt, e⟩ := (letter_iff W.reg W.unc _).mp ⟨i, i'⟩
        rw [e] at cl ⊢
        have k := (let_cl W.reg W.unc nt).mp cl
        obtain ⟨_ | j, l⟩ := t
        · obtain rfl : l = [] := k
          rfl
        · exact j.elim
      exact (show y ⟨n, hn⟩ = ptx w.reg w.unc [[fn 0]] from ty 5 (by norm_num) _ _ _ f).trans (show g (x ⟨n, hn⟩) = ptx w.reg w.unc [[fn 0]] from tg 5 _ _ _ f).symm
    · obtain ⟨b, rfl, eb⟩ := low hp l1
      obtain ⟨c, rfl, ec⟩ := low hq l2
      have h1 : Add w.reg w.unc (y b) (y c) (y ⟨n, hn⟩) := ty 1 (by norm_num) b c ⟨n, hn⟩ k
      rw [eb, ec] at h1
      exact add_fun w.reg w.unc h1 (tg 1 b c ⟨n, hn⟩ k)
    · obtain ⟨b, rfl, eb⟩ := low hp l1
      obtain ⟨c, rfl, ec⟩ := low hq l2
      have h1 : Mul w.reg w.unc (y b) (y c) (y ⟨n, hn⟩) := ty 2 (by norm_num) b c ⟨n, hn⟩ k
      rw [eb, ec] at h1
      exact mul_fun w.reg w.unc (tg 3 b b b i) (tg 3 c c c il.1) h1 (tg 2 b c ⟨n, hn⟩ k)
    · obtain ⟨b, rfl, eb⟩ := low hp l1
      obtain ⟨c, rfl, ec⟩ := low hq l2
      have h1 : PwT w.reg w.unc (y b) (y c) (y ⟨n, hn⟩) := ty 6 (by norm_num) b c ⟨n, hn⟩ k
      rw [eb, ec] at h1
      exact pwt_fun w.reg w.unc h1 (tg 6 b c ⟨n, hn⟩ k)
  refine (key a a.2).trans ((congrArg g ea).trans ((hg _).trans ?_))
  exact congrArg _ (cx_pe M _ _)

/-- **The constants are exactly the points without a seed.** -/
theorem frl_const_iff (w : Iterate.{u, v}) (p : frl.Pt w) : (∃ (D : FPat) (a : Fin D.1.1), (∃ x, frl.Copy D w x ∧ x a = p) ∧
    ∀ (w' : Iterate.{u, v}) (x y), frl.Copy D w' x → frl.Copy D w' y → x a = y a) ↔ ∃ M : N0, p = ptx w.reg w.unc (cx M w.I) := by
  constructor
  · rintro ⟨D, a, ⟨x, hx, rfl⟩, H⟩
    obtain ⟨M, hM⟩ := frl_seedless.{u, v} D a
    exact ⟨M, (H w _ _ hx (frl_least D w).1).trans (hM w)⟩
  · rintro ⟨M, rfl⟩
    obtain ⟨D, a, H⟩ := frl_const.{u, v} M
    obtain ⟨x, hx⟩ := frl_occurs D w
    exact ⟨D, a, ⟨x, hx, H w x hx⟩, fun w' x y hx hy => (H w' x hx).trans (H w' y hy).symm⟩

/-! ### Copies that are not images -/

theorem tw_relf (w w' : Iterate.{u, v}) {n : ℕ} {t : ℕ → Nm w.I} {t' : ℕ → Nm w'.I} (H : Alike t t' (S5 n)) (k : ℕ) (a b c : Fin n) :
    relf w.reg w.unc k (tw w.reg w.unc n t a) (tw w.reg w.unc n t b) (tw w.reg w.unc n t c) ↔
      relf w'.reg w'.unc k (tw w'.reg w'.unc n t' a) (tw w'.reg w'.unc n t' b) (tw w'.reg w'.unc n t' c) := by
  unfold tw
  rw [relf_tsf, relf_tsf]; exact tsf_sub H k (w5_wi a.2) (w5_wi b.2) (w5_wi c.2)

/-- ω, ω^(ω^m), ω^(ω^(m+1)). -/
def tm (I : Type v) (m a : ℕ) : Nm I := fn (if a = 2 then 0 else m + (a - 3))

/-- ω, κ, κ^ω. -/
def tk {I : Type v} (i : I) (a : ℕ) : Nm I := if a = 2 then fn 0 else if a = 3 then (some i, []) else (some i, [0])

theorem tm_up (I : Type v) [LinearOrder I] {m : ℕ} (l : 2 ≤ m) : Up (tm I m) 5 := up_fn (f := fun a => if a = 2 then 0 else m + (a - 3)) fun a b ha hb k => by
  unfold S5 at ha hb; split_ifs <;> omega

/-- The powers among these letters. -/
theorem tm_pw {I : Type v} [LinearOrder I] {m : ℕ} (l : 2 ≤ m) {a b c : ℕ} (ha : S5 5 a) (_ : S5 5 b) (hc : S5 5 c) :
    Pwn (tm I m a) (tm I m b) (tm I m c) ↔ b = 2 ∧ a = 3 ∧ c = 4 := by
  unfold tm
  rw [pwn_fn]
  unfold S5 at ha hc
  have b1 : (if b = 2 then 0 else m + (b - 3)) = 0 ↔ b = 2 := by split_ifs <;> omega
  rw [b1]
  refine and_congr_right fun _ => ?_
  by_cases a2 : a = 2 <;> by_cases c2 : c = 2 <;> simp only [a2, c2, if_true, if_false] <;> omega

theorem tk_up {I : Type v} [LinearOrder I] (i : I) : Up (tk i) 5 := by
  refine ⟨fun a _ => by unfold tk; split_ifs <;> rfl, fun a b ha hb k => ?_⟩
  unfold S5 at ha hb
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by omega
  · rfl
  · rfl
  · rw [MainMeasExp.nlt_iff]; exact .inr ⟨rfl, by simp only [tk]; norm_num [MainMeasCalc.val, MainCoitPart.W_pos]⟩

theorem tk_pw {I : Type v} [LinearOrder I] (i : I) {a b c : ℕ} (ha : S5 5 a) (hb : S5 5 b) (hc : S5 5 c) : Pwn (tk i a) (tk i b) (tk i c) ↔ b = 2 ∧ a = 3 ∧ c = 4 := by
  unfold S5 at ha hb hc
  have sm {x y : Nm I} {j : I} {l : List ℕ} : ¬ Pwn x ((some j, l) : Nm I) y := by
    rw [pwn_iff]; rintro ⟨j', e, -⟩
    exact Option.some_ne_none _ (congrArg Prod.fst e)
  by_cases b2 : b = 2
  swap
  · refine iff_of_false ?_ fun e => b2 e.1
    unfold tk; rw [if_neg b2]; split_ifs <;> exact sm
  subst b2
  by_cases c4 : c = 4
  swap
  · refine iff_of_false (pwn_nil ?_) fun e => c4 e.2.2
    unfold tk; split_ifs <;> first | rfl | omega
  subst c4
  obtain rfl | rfl | rfl : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  · refine iff_of_false ?_ (by omega)
    rw [pwn_iff]; rintro ⟨j, -, e, -⟩
    exact Option.some_ne_none i e
  · refine iff_of_true ((pwn_iff _ _ _).mpr ⟨0, rfl, rfl, rfl⟩) (by omega)
  · exact iff_of_false (pwn_irr rfl) (by omega)

theorem al_of {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J] {t : ℕ → Nm I} {t' : ℕ → Nm J} (U : Up t 5) (U' : Up t' 5) (e : t 2 = fn 0) (e' : t' 2 = fn 0)
    (H : ∀ a b c, S5 5 a → S5 5 b → S5 5 c → (Pwn (t a) (t b) (t c) ↔ Pwn (t' a) (t' b) (t' c))) : Alike t t' (S5 5) := by
  have two : S5 5 2 := ⟨le_rfl, by norm_num⟩
  have go {K : Type _} [LinearOrder K] {t : ℕ → Nm K} (U : Up t 5) (e : t 2 = fn 0) (a : ℕ) (ha : S5 5 a) : nf (t a) = fn 0 ↔ a = 2 := by
    rw [U.nf a ha]
    refine ⟨fun k => ?_, fun k => k ▸ e⟩
    by_contra c
    have := U.lt 2 a two ha (by unfold S5 at ha; omega)
    rw [e, k, nlt_irrefl] at this; exact Bool.false_ne_true this
  have go' (a : ℕ) (ha : S5 5 a) : nf (t' a) = fn 0 ↔ a = 2 := by
    rw [U'.nf a ha]
    refine ⟨fun k => ?_, fun k => k ▸ e'⟩
    by_contra c
    have := U'.lt 2 a two ha (by unfold S5 at ha; omega)
    rw [e', k, nlt_irrefl] at this; exact Bool.false_ne_true this
  exact ⟨⟨fun a b ha hb => (U.iff a b ha hb).trans (U'.iff a b ha hb).symm, H⟩, fun a ha => (go U e a ha).trans (go' a ha).symm⟩

/-- **The pattern of {0, 1, ω, κ, κ^ω}**: five points; in every world the points 0, 1, ω, ω^(ω^m), ω^(ω^(m+1)) with m ≥ 2 are a copy, and for every seed the points
0, 1, ω, κ, κ^ω are one. -/
theorem frl_seed_copy : ∃ (D : FPat) (e : D.1.1 = 5), ∀ w : Iterate.{u, v},
    (∀ m, 2 ≤ m → frl.Copy D w (tw w.reg w.unc 5 (tm w.I m) ∘ Fin.cast e)) ∧ ∀ i : w.I, frl.Copy D w (tw w.reg w.unc 5 (tk i) ∘ Fin.cast e) := by
  obtain ⟨w0⟩ := iterate_nonempty.{u, v}
  have U := tm_up w0.I (m := 2) le_rfl
  obtain ⟨D, e, hx, -⟩ := frl_types w0 5 _ (tw_mono w0.reg w0.unc U) (tw_cf w0.reg w0.unc U (by norm_num) rfl)
  refine ⟨D, e, fun w => ⟨fun m l => ?_, fun i => ?_⟩⟩
  · exact (same_relf (fun k _ => tw_relf w0 w (al_of U (tm_up w.I l) rfl rfl fun a b c ha hb hc => (tm_pw le_rfl ha hb hc).trans (tm_pw l ha hb hc).symm) k) D
      (Fin.cast e)).mp hx
  · exact (same_relf (fun k _ => tw_relf w0 w (al_of U (tk_up i) rfl rfl fun a b c ha hb hc => (tm_pw le_rfl ha hb hc).trans (tk_pw i ha hb hc).symm) k) D
      (Fin.cast e)).mp hx

/-- **The copies of this pattern are not the images of one copy**, in whatever world, under the embeddings of the level; so not under renamings either. The pattern has a
power. -/
theorem frl_not_rigid : ∃ D : FPat, (∃ x m y, Tru D.1 (6, x, m, y)) ∧ ¬ ∃ (W : Iterate.{u, v}) (c : Fin D.1.1 → (times W.reg W.unc).Iter W.I), frl.Copy D W c ∧
    ∀ (w : Iterate.{u, v}) (y : Fin D.1.1 → (times w.reg w.unc).Iter w.I), frl.Copy D w y → ∃ g, frl.Emb W w g ∧ y = g ∘ c := by
  obtain ⟨D, e, H⟩ := frl_seed_copy.{u, v}
  refine ⟨D, ⟨3, 2, 4, ?_⟩, ?_⟩
  · obtain ⟨w⟩ := iterate_nonempty.{u, v}
    have hc : In D.1.1 (6, 3, 2, 4) := ⟨by rw [e]; norm_num, by rw [e]; norm_num, by rw [e]; norm_num⟩
    refine (copF_tru w.reg w.unc D.2.full ((H w).1 2 le_rfl) _ (by norm_num) hc).mpr ?_
    rw [px_eq _ _ _ hc.1, px_eq _ _ _ hc.2.1, px_eq _ _ _ hc.2.2]
    exact ⟨fn 2, 0, rfl, rfl, by rw [mj_zero]; rfl⟩
  · rintro ⟨W, c, -, A⟩
    let a : Fin D.1.1 := ⟨3, by rw [e]; norm_num⟩
    obtain ⟨g, ⟨e1, u1, m1, G1⟩, k1⟩ := A W _ ((H W).1 2 le_rfl)
    obtain ⟨g', ⟨e2, u2, m2, G2⟩, k2⟩ := A W _ ((H W).1 3 (by norm_num))
    have k1 : ptx W.reg W.unc [[fn 2]] = g (c a) := congrFun k1 a
    have k2 : ptx W.reg W.unc [[fn 3]] = g' (c a) := congrFun k2 a
    have Mv : Move W.reg W.unc W.reg W.unc g := ⟨e1, u1, m1, G1⟩
    obtain ⟨τ, nτ, eτ⟩ := (letter_iff W.reg W.unc (c a)).mp
      ⟨(move_relf W.reg W.unc W.reg W.unc Mv 3 (c a) (c a) (c a)).mp (by change IndA W.reg W.unc _; rw [← k1]; exact indA_one W.reg W.unc _),
        (move_relf W.reg W.unc W.reg W.unc Mv 4 (c a) (c a) (c a)).mp (by change IndM W.reg W.unc _; rw [← k1]; exact indM_let W.reg W.unc _)⟩
    have rd {e : W.I → W.I} {u : W.I → List ℕ} {g : (times W.reg W.unc).Iter W.I → (times W.reg W.unc).Iter W.I}
        (G : ∀ N, g (ptx W.reg W.unc N) = ptx W.reg W.unc (gx (kp e u) N)) {m : ℕ} (k : ptx W.reg W.unc [[fn m]] = g (c a)) : τ = fn m := by
      rw [eτ, G] at k
      have k : ptx W.reg W.unc [[fn m]] = ptx W.reg W.unc [[kp e u τ]] := k
      rw [ptx_nf W.reg W.unc (kp e u τ), let_eq W.reg W.unc (fn_nf m) (nf_idem _)] at k
      exact nτ.symm.trans ((kp_mark (h := e) (u := u) τ m).mp k.symm)
    exact absurd (fn_inj ((rd G1 k1).symm.trans (rd G2 k2))) (by norm_num)

/-! ### More embeddings than renamings -/

/-- **There are embeddings of this level that are not renamings.** -/
theorem frl_emb_more (w : Iterate.{u, v}) [ne : Nonempty w.I] : ∃ g, frl.Emb w w g ∧ ¬ prd.Emb w w g := by
  obtain ⟨i⟩ := ne
  exact move_not_shift w.reg w.unc i

/-- **With the renamings as embeddings these patterns fail the part "recover"**, in every world with a seed. -/
theorem frl_shift_fails (w : Iterate.{u, v}) [Nonempty w.I] : ¬ ∀ g, frl.Carries w w g ↔ prd.Emb w w g := fun H => by
  obtain ⟨g, a, b⟩ := frl_emb_more w
  exact b ((H g).mp ((frl_recover w w g).mpr a))

/-! ### The results together -/

/-- **The level of finite closed sets with free letters**: it passes the test, for all worlds; condition F; every finite set lies in a copy; the pattern of the least
closed set is a primitive recursive function of names; the maps that carry copies to copies are those that keep the true facts of +, · and powers by marks. No large
cardinal is used. -/
theorem frl_all : (frl.{u, v}).Passes ∧ (frl.{u, v}).Common ∧ (frl.{u, v}).Few ∧ (frl.{u, v}).Lies ∧ Primrec (patF : List (Tx ℕ) → Dat) ∧
    (∀ (w w' : Iterate.{u, v}) (g), frl.Carries w w' g ↔ Three w.reg w.unc w'.reg w'.unc g) ∧
    ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (V : List (Tx ℕ)), CPf (patF V) ∧ IsF' r h (patF V) (ptS r h (hulf V)) ∧
      ∀ S', Cf r h S' → ptS r h V ⊆ S' → ptS r h (hulf V) ⊆ S' :=
  ⟨frl_passes, frl_common, frl_few, frl_lies, patF_primrec, fun w w' g => (frl_recover w w' g).trans (move_iff w.reg w.unc w'.reg w'.unc g).symm,
    fun r h V => ⟨(patF_cp r h V).1, (patF_cp r h V).2, fun _ C => hulf_least r h V C⟩⟩

end LogicUnity.CrossRepo.MainBench

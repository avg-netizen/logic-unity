import RoadWeakBaseCovUpEndNm

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: Lemma 6 in the kinds 0 and 1

After `cover-order/PROOF.md`, section 4, Lemma 6, for the names of `RoadWeakBaseCovUpBoxDef`. In every model of RCA₀.
* `Low S W s`: Lemma 6 for the term s at W and at the names in its places.
* `New S u b b'`: what a new box b' for the old box b satisfies: with as many free places its member is smaller, or it has fewer free places; its parts are below u; its places hold good names. **`nx_new`**: the boxes that replace the first box with t are such boxes, if t is not k_b x with "kind 2 and a free place".
* `Dn S u l R R'`: how the sums change: A_l gets smaller, those above stay, those below keep their members below u. **`down_sum`**.
* **`V_down`**: so V(W/t) < V(W), and W/t is good, if W is of the kinds 0 or 1, or l = 3. **`down01`**: Lemma 6 for these W and t = g x, h x y, f x y z, k_b x, if it holds for the parts of t.

Not here: kind 2 with l < 3; the quotients by c and n; the induction on t; the first step.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b b' c d l p q r s t u w x y z j L R W W' : 𝔐.N} (S : LS 𝔐)
open RCA0 Ktc Kcn Ksw WoK
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le fr mu at' cT_at cT_lt Bd bd_nil bd_ins sig_bd insL insL_lt bd_insL ins_ne ins_nil ins_cmp ins_lt sig_exO sig_allO sig_out one_le_ins)
open NxE.Clo (lP L0)
open Cue (mem_lt less same)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### One place -/

theorem ad_zero (s : 𝔐.N) : Wob.ad V 0 s = s := if_pos rfl
theorem ad_ne (h : a ≠ 0) (s : 𝔐.N) : Wob.ad V a s = Wob.ins (at' (V (pd a))) s := if_neg h
theorem ad_cmp (a s t : 𝔐.N) : cC (Wob.ad V a s) (Wob.ad V a t) = cC s t := by unfold Wob.ad; split_ifs; exacts [rfl, ins_cmp _ _ _]
theorem ad_bd : Bd (Wob.ad V a s) u ↔ (a ≠ 0 → cE (V (pd a)) u = .lt) ∧ Bd s u := by
  by_cases a0 : a = 0
  · rw [a0, ad_zero]; simp
  · rw [ad_ne a0, bd_ins, cT_lt]; simp [a0]
theorem ad_lt (h : a ≠ 0) (k : cE (V p) (V (pd a)) = .lt) (s : 𝔐.N) : cC (Wob.ad V (p + 1) s) (Wob.ad V a s) = .lt := by
  rw [ad_ne h, ad_ne (succ_ne_zero _), pd_succ]; exact ins_lt (cT_lt.mpr k) s
/-- Lemma 6 for the term s, at W and at good names. -/
def Low (W s : 𝔐.N) : Prop := s ≠ 0 ∧ ∀ a, Pn S a → Q S s (pl W a) ≠ 0 → cE (V (qq S s (pl W a))) (V (pl W a)) = .lt ∧ Nm S (qq S s (pl W a))
/-- The new place. -/
theorem plc (h : Low S W s) (pa : Pn S a) (m : Q S s (pl W a) ≠ 0) (ba : a ≠ 0 → cE (V (pd a)) (V W) = .lt) :
    ∃ p, pd (Q S s (pl W a)) = p + 1 ∧ Nm S p ∧ cE (V p) (V W) = .lt ∧ (a ≠ 0 → cE (V p) (V (pd a)) = .lt) := by
  obtain ⟨l, n⟩ := h.2 a pa m
  refine ⟨_, pd_Q S h.1 m, n, ?_, fun a0 => by rwa [pl_ne a0] at l ⊢⟩
  by_cases a0 : a = 0
  · rw [a0, pl_zero] at l ⊢; exact l
  · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (ba a0)

/-! ### New boxes -/

/-- What a new box b' for the old box b satisfies, with a bound u. -/
def New (u b b' : 𝔐.N) : Prop := (fb b' = fb b ∧ cE (mB V b') (mB V b) = .lt ∨ fb b' < fb b) ∧ Bd (mS V b') u ∧ Hb S b'
theorem mS_ne (j : lb b ≠ 1) : mS V b = Wob.ad V (t1 b) (Wob.ad V (t2 b) (Wob.ad V (t3 b) 0)) := by rw [mS, if_neg j, mu]
theorem mS_k (j : lb b = 1) : mS V b = Wob.ad V (t1 b) (Wob.ins (at' (v (t2 b))) (Wob.ins (at' (nu (t3 b))) 0)) := by rw [mS, if_pos j]
theorem fb_ne (j : lb b ≠ 1) : fb b = fr b := if_neg j
open Classical in
theorem fb_k (j : lb b = 1) : fb b = if t1 b = 0 then 1 else 0 := if_pos j
section
variable {S} (hb : Hb S b) (bd : Bd (mS V b) u) (np : Nm S p) (l1 : cE (V p) u = .lt)
include hb bd np l1
theorem nw1 (j : lb b ≠ 1) (l2 : t1 b ≠ 0 → cE (V p) (V (pd (t1 b))) = .lt) : New S u b (node (lb b) (p + 1) (t2 b) (t3 b)) := by
  have j' : lb (node (lb b) (p + 1) (t2 b) (t3 b)) ≠ 1 := by rwa [lb_node]
  rw [mS_ne j] at bd
  simp only [ad_bd] at bd
  rw [New, fb_ne j, fb_ne j', mB, mB, cE_gE, mS_ne j, mS_ne j']
  simp only [Hb, t1_node, t2_node, t3_node, lb_node]
  refine ⟨?_, ad_bd.mpr ⟨fun _ => by rwa [pd_succ], ad_bd.mpr ⟨bd.2.1, ad_bd.mpr ⟨bd.2.2.1, bd_nil _⟩⟩⟩, (pn_succ S).mpr np, hb.2⟩
  by_cases a0 : t1 b = 0
  · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
  · left; exact ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ad_lt a0 (l2 a0) _⟩
theorem nw2 (j : lb b ≠ 1) (l2 : t2 b ≠ 0 → cE (V p) (V (pd (t2 b))) = .lt) : New S u b (node (lb b) (t1 b) (p + 1) (t3 b)) := by
  have j' : lb (node (lb b) (t1 b) (p + 1) (t3 b)) ≠ 1 := by rwa [lb_node]
  rw [mS_ne j] at bd
  simp only [ad_bd] at bd
  rw [New, fb_ne j, fb_ne j', mB, mB, cE_gE, mS_ne j, mS_ne j']
  simp only [Hb, t1_node, t2_node, t3_node, lb_node]
  refine ⟨?_, ad_bd.mpr ⟨bd.1, ad_bd.mpr ⟨fun _ => by rwa [pd_succ], ad_bd.mpr ⟨bd.2.2.1, bd_nil _⟩⟩⟩, hb.1, fun _ => (pn_succ S).mpr np, hb.2.2.1, fun h => absurd h j⟩
  by_cases a0 : t2 b = 0
  · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
  · left; exact ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], by rw [ad_cmp]; exact ad_lt a0 (l2 a0) _⟩
theorem nw3 (j : lb b ≠ 1) (l2 : t3 b ≠ 0 → cE (V p) (V (pd (t3 b))) = .lt) : New S u b (node (lb b) (t1 b) (t2 b) (p + 1)) := by
  have j' : lb (node (lb b) (t1 b) (t2 b) (p + 1)) ≠ 1 := by rwa [lb_node]
  rw [mS_ne j] at bd
  simp only [ad_bd] at bd
  rw [New, fb_ne j, fb_ne j', mB, mB, cE_gE, mS_ne j, mS_ne j']
  simp only [Hb, t1_node, t2_node, t3_node, lb_node]
  refine ⟨?_, ad_bd.mpr ⟨bd.1, ad_bd.mpr ⟨bd.2.1, ad_bd.mpr ⟨fun _ => by rwa [pd_succ], bd_nil _⟩⟩⟩, hb.1, hb.2.1, fun _ => (pn_succ S).mpr np, fun h => absurd h j⟩
  by_cases a0 : t3 b = 0
  · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
  · left; exact ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], by rw [ad_cmp, ad_cmp]; exact ad_lt a0 (l2 a0) _⟩
/-- k[p; L, d] with p replaced. -/
theorem nwp (j : lb b = 1) (l2 : t1 b ≠ 0 → cE (V p) (V (pd (t1 b))) = .lt) : New S u b (kb (p + 1) (t2 b) (t3 b)) := by
  have j' : lb (kb (p + 1) (t2 b) (t3 b)) = 1 := by rw [kb, lb_node]
  rw [mS_k j, ad_bd] at bd
  rw [New, fb_k j, fb_k j', mB, mB, cE_gE, mS_k j, mS_k j']
  simp only [Hb, j', kb, t1_node, t2_node, t3_node]
  refine ⟨?_, ad_bd.mpr ⟨fun _ => by rwa [pd_succ], bd.2⟩, (pn_succ S).mpr np, fun h => absurd (lb_node _ _ _ _) h, fun h => absurd (lb_node _ _ _ _) h, fun _ => hb.2.2.2 j⟩
  by_cases a0 : t1 b = 0
  · right; rw [if_neg (succ_ne_zero _), if_pos a0]; omega
  · left; exact ⟨by rw [if_neg (succ_ne_zero _), if_neg a0], ad_lt a0 (l2 a0) _⟩
end
/-- k[p; L, d] with L or d replaced. -/
theorem nwL {L' d' : 𝔐.N} (hb : Hb S b) (bd : Bd (mS V b) u) (j : lb b = 1) (ok : S.ok L') (l : cE (v L') (v (t2 b)) = .lt ∧ d' = t3 b ∨ L' = t2 b ∧ cE (nu d') (nu (t3 b)) = .lt) : New S u b (kb (t1 b) L' d') := by
  have j' : lb (kb (t1 b) L' d') = 1 := by rw [kb, lb_node]
  rw [mS_k j, ad_bd, bd_ins, bd_ins, cT_lt, cT_lt] at bd
  rw [New, fb_k j, fb_k j', mB, mB, cE_gE, mS_k j, mS_k j']
  simp only [Hb, j', kb, t1_node, t2_node, t3_node]
  refine ⟨.inl ⟨trivial, ?_⟩, ad_bd.mpr ⟨bd.1, bd_ins.mpr ⟨cT_lt.mpr ?_, bd_ins.mpr ⟨cT_lt.mpr ?_, bd_nil _⟩⟩⟩, hb.1, fun h => absurd (lb_node _ _ _ _) h, fun h => absurd (lb_node _ _ _ _) h, fun _ => ok⟩
  · rw [ad_cmp]
    rcases l with ⟨l, rfl⟩ | ⟨rfl, l⟩
    · exact ins_lt (cT_lt.mpr l) _
    · rw [ins_cmp]; exact ins_lt (cT_lt.mpr l) _
  · rcases l with ⟨l, rfl⟩ | ⟨rfl, l⟩
    · exact cE_lt_trans l bd.2.1
    · exact bd.2.1
  · rcases l with ⟨l, rfl⟩ | ⟨rfl, l⟩
    · exact bd.2.2.1
    · exact cE_lt_trans l bd.2.2.1

/-- **The boxes that replace the first box with t.** -/
theorem nx_new (hb : Hb S b) (bd : Bd (mS V b) (V W)) (g : ht S (Q S) t W b) (c : ¬ (lb t = 1 ∧ K2 W ∧ t1 b = 0)) (h : lb t = 1 → Low S W (lP t) ∧ NxE.Clo.Lb (t2 t)) (h' : lb t ≠ 1 → Low S W (t1 t) ∧ Low S W (t2 t) ∧ Low S W (t3 t)) (r : 𝔐.N) :
    ∃ B : List 𝔐.N, nx S (Q S) t W b r = B.foldr cons r ∧ ∀ x ∈ B, New S (V W) b x := by
  obtain ⟨e, ⟨j, m, mL, dL⟩ | ⟨j, m1, m2, m3⟩⟩ := g
  · obtain ⟨lo, hL⟩ := h j
    have jb : lb b = 1 := e.trans j
    have ok := hb.2.2.2 jb
    have bd' := bd
    rw [mS_k jb, ad_bd] at bd'
    obtain ⟨p, e1, n, l1, l2⟩ := plc S lo hb.1 m bd'.1
    rw [nx, if_pos j, if_neg fun h => c ⟨j, h⟩, e1]
    refine ⟨[kb (t1 b) (S.quo (t2 t) (t2 b)) (t3 b), kb (t1 b) (t2 b) (dp (t2 t) + 1), kb (p + 1) (t2 b) (t3 b)], rfl, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact nwL S hb bd jb (S.ok_quo _ _ hL ok mL) (.inl ⟨S.val_lt _ _ hL ok mL, rfl⟩)
    · exact nwL S hb bd jb ok (.inr ⟨rfl, nu_lt dL⟩)
    · exact nwp hb bd n l1 jb l2
  · obtain ⟨lo1, lo2, lo3⟩ := h' j
    have jb : lb b ≠ 1 := fun k => j (e.symm.trans k)
    have bd' := bd
    rw [mS_ne jb] at bd'
    simp only [ad_bd] at bd'
    obtain ⟨p1, e1, n1, k1, l1⟩ := plc S lo1 hb.1 m1 bd'.1
    obtain ⟨p2, e2, n2, k2, l2⟩ := plc S lo2 (hb.2.1 jb) m2 bd'.2.1
    obtain ⟨p3, e3, n3, k3, l3⟩ := plc S lo3 (hb.2.2.1 jb) m3 bd'.2.2.1
    have w1 := nw1 hb bd n1 k1 jb l1
    have w2 := nw2 hb bd n2 k2 jb l2
    have w3 := nw3 hb bd n3 k3 jb l3
    rw [nx, if_neg j, u1, u2, u3, e1, e2, e3]
    split_ifs
    · exact ⟨[_], rfl, by simpa using w3⟩
    · exact ⟨[_, _], rfl, by simpa using ⟨w1, w2⟩⟩
    · exact ⟨[_, _, _], rfl, by simpa using ⟨w1, w2, w3⟩⟩
/-- The sums of a list with new boxes in front. -/
theorem A_new (B : List 𝔐.N) (r : 𝔐.N) {k : ℕ} (l : k < 4) : ∃ X, A k (B.foldr cons r) = insL X (A k r) ∧ ∀ x ∈ X, ∃ b ∈ B, fb b = k ∧ x = at' (mB V b) := by
  induction B with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons b B ih =>
    obtain ⟨X, e, h⟩ := ih
    rw [List.foldr_cons, A_cons l, e]; split_ifs with f
    · refine ⟨at' (mB V b) :: X, rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp, f, rfl⟩
      · obtain ⟨b', m, q⟩ := h x hx; exact ⟨b', by simp [m], q⟩
    · exact ⟨X, rfl, fun x hx => by obtain ⟨b', m, q⟩ := h x hx; exact ⟨b', by simp [m], q⟩⟩
theorem he_new {B : List 𝔐.N} (h : ∀ x ∈ B, Hb S x) (k : He S r) : He S (B.foldr cons r) := by
  induction B with
  | nil => exact k
  | cons b B ih => exact (he_cons S).mpr ⟨h b (by simp), ih fun x hx => h x (by simp [hx])⟩

/-! ### The sums -/

/-- What changes from R to R', with a bound u: A_l gets smaller, those above stay, and those below keep their atoms below u. -/
def Dn (u : 𝔐.N) (l : ℕ) (R R' : 𝔐.N) : Prop := (∀ k, k < 4 → l < k → A k R' = A k R) ∧ cC (A l R') (A l R) = .lt ∧ (∀ k, k < 4 → k < l → Bd (A k R') u) ∧ He S R'
theorem sig_dn {n : ℕ} {f g h : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) (hh : Fn h) : Sig0 𝔐 fun v => ∃ l, l < 4 ∧ Dn S (f v) l (g v) (h v) := by
  unfold Dn
  refine sig_exO (P := fun l v => (∀ k, k < 4 → l < k → A k (h v) = A k (g v)) ∧ cC (A l (h v)) (A l (g v)) = .lt ∧ (∀ k, k < 4 → k < l → Bd (A k (h v)) (f v)) ∧ He S (h v)) (fun l => ?_) 4
  refine .and (sig_allO (fun k => (sig_out _).imp (((fn_A k).app1 hh).eqF ((fn_A k).app1 hg))) 4) (.and ((ofn_cC.app2 ((fn_A l).app1 hh) ((fn_A l).app1 hg)).sig .lt) (.and (sig_allO (fun k => (sig_out _).imp (sig_bd.ap2 ((fn_A k).app1 hh) hf)) 4) ((sig_he S).ap1 hh)))

/-- **The sums of W/t**, along the tails R of W. -/
theorem down_sum {F : 𝔐.N → 𝔐.N} (T : Tail S F t W) (c : lb t = 1 → ¬ K2 W) (h1 : lb t = 1 → Low S W (lP t) ∧ NxE.Clo.Lb (t2 t)) (h2 : lb t ≠ 1 → Low S W (t1 t) ∧ Low S W (t2 t) ∧ Low S W (t3 t))
    (l : R ≤ W) (h : F R ≠ 0) (he : He S R) (bd : ∀ k, k < 3 → Bd (A k R) (V W)) : ∃ i, i < 4 ∧ Dn S (V W) i R (pd (F R)) := by
  revert l h he bd
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → He S R → (∀ k, k < 3 → Bd (A k R) (V W)) → ∃ i, i < 4 ∧ Dn S (V W) i R (pd (F R)))
    (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (.imp (sig_he S) (.imp (sig_allO (fun k => sig_bd.ap2 (fn_A k) (.const _)) 3) (sig_dn S (.const _) (.var 0) (Fn.pd T.fn)))))) (fun R ih l h he bd => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  obtain ⟨hb, he'⟩ := (he_ne S R0).mp he
  have bd' (k : ℕ) (l : k < 3) : Bd (A k (tl R)) (V W) := by
    have := bd k l
    rw [A_ne R0 (by omega)] at this
    split_ifs at this
    · exact (bd_ins.mp this).2
    · exact this
  by_cases g : ht S (Q S) t W (hd R)
  · have bm : Bd (mS V (hd R)) (V W) := by
      have f := fb_lt (hd R)
      by_cases f3 : fb (hd R) = 3
      · have j : lb (hd R) ≠ 1 := fun j => by rw [fb_k j] at f3; split_ifs at f3 <;> omega
        have : t1 (hd R) = 0 ∧ t2 (hd R) = 0 ∧ t3 (hd R) = 0 := by
          rw [fb_ne j] at f3; unfold fr at f3; split_ifs at f3 with a b c <;> first | exact ⟨a, b, c⟩ | omega
        rw [mS_ne j, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]; exact bd_nil _
      · have := bd (fb (hd R)) (by omega)
        rw [A_ne R0 f, if_pos rfl] at this
        exact bd_V.mp (cT_lt.mp (bd_ins.mp this).1)
    obtain ⟨B, e, hB⟩ := nx_new S hb bm g (fun ⟨h, k, _⟩ => c h k) h1 h2 (tl R)
    rw [T.hit R l R0 g, pd_succ, e]
    refine ⟨fb (hd R), fb_lt _, fun k k4 kl => ?_, ?_, fun k k4 kl => ?_, he_new S (fun x hx => (hB x hx).2.2) he'⟩
    · obtain ⟨X, e, hX⟩ := A_new B (tl R) k4
      have : X = [] := by
        rcases X with _ | ⟨x, X⟩
        · rfl
        · obtain ⟨b', m, f, -⟩ := hX x (by simp); have := (hB b' m).1; omega
      rw [e, this, A_ne R0 k4, if_neg (by omega)]; rfl
    · obtain ⟨X, e, hX⟩ := A_new B (tl R) (fb_lt (hd R))
      rw [e, A_ne R0 (fb_lt _), if_pos rfl]
      refine insL_lt X _ _ fun x hx => ?_
      obtain ⟨b', m, f, rfl⟩ := hX x hx
      exact cT_lt.mpr ((hB b' m).1.resolve_right (by omega)).2
    · obtain ⟨X, e, hX⟩ := A_new B (tl R) k4
      rw [e]
      refine bd_insL X (fun x hx => ?_) (bd' k (by have := fb_lt (hd R); omega))
      obtain ⟨b', m, -, rfl⟩ := hX x hx
      exact cT_lt.mpr (bd_V.mpr (hB b' m).2.1)
  · obtain ⟨a, e⟩ := T.miss R l R0 g h
    obtain ⟨m, m4, k1, k2, k3, k4⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) a he' bd'
    rw [e, pd_succ]
    refine ⟨m, m4, fun k k4 kl => ?_, ?_, fun k k4 kl => ?_, (he_cons S).mpr ⟨hb, k4⟩⟩
    · rw [A_cons k4, A_ne R0 k4, k1 k k4 kl]
    · rw [A_cons m4, A_ne R0 m4]; split_ifs
      · rw [ins_cmp]; exact k2
      · exact k2
    · rw [A_cons k4]; split_ifs with f
      · have := bd k (by omega)
        rw [A_ne R0 k4, if_pos f] at this
        exact bd_ins.mpr ⟨(bd_ins.mp this).1, k3 k k4 kl⟩
      · exact k3 k k4 kl

/-! ### From the sums to the values -/

theorem fb3 (h : fb b = 3) : mB V b = gE 0 := by
  have j : lb b ≠ 1 := fun j => by rw [fb_k j] at h; split_ifs at h <;> omega
  have : t1 b = 0 ∧ t2 b = 0 ∧ t3 b = 0 := by rw [fb_ne j] at h; unfold fr at h; split_ifs at h with a b c <;> first | exact ⟨a, b, c⟩ | omega
  rw [mB, mS_ne j, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]
/-- A₃ is empty or at least one atom. -/
theorem A3_ge (W : 𝔐.N) : A 3 W = 0 ∨ cC (cons (at' (gE 0)) 0) (A 3 W) ≠ .gt := by
  refine strong1 (R := fun W => A 3 W = 0 ∨ cC (cons (at' (gE 0)) 0) (A 3 W) ≠ .gt) (.or (Fn.eqF (fn_A 3) (.const _)) ((ofn_cC.app2 (.const _) (fn_A 3)).sig .gt).not) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h]; exact .inl A_nil.2.2.2
  · rw [A_ne h (by omega)]; split_ifs with f
    · right; rw [fb3 f]; exact one_le_ins _ _
    · exact ih _ (tl_lt h)
/-- **From the sums to the values**, in the kinds 0 and 1, and in kind 2 if f[∗,∗,∗] is replaced. -/
theorem V_down {i : ℕ} (i4 : i < 4) (n : Nm S W) (c : A 3 W = 0 ∨ A 2 W = 0 ∨ i = 3) (h : Dn S (V W) i W W') : cE (V W') (V W) = .lt ∧ Nm S W' := by
  obtain ⟨up, lt, dn, he⟩ := h
  obtain ⟨-, iv⟩ := n
  have pos {s : 𝔐.N} (h : cC s 0 = .lt) : False := by
    by_cases k : s = 0
    · rw [k, cC_refl] at h; cases h
    · rw [cC_nil _ k] at h; cases h
  by_cases a3 : A 3 W = 0
  · have l3 : i ≠ 3 := by rintro rfl; rw [a3] at lt; exact pos lt
    have a3' : A 3 W' = 0 := by rw [up 3 (by omega) (by omega), a3]
    refine ⟨?_, he, fun h => absurd a3' h⟩
    have e : V W = Cue.V0 (A 2 W) (A 1 W) (A 0 W) := VF0 a3
    rw [show V W' = Cue.V0 (A 2 W') (A 1 W') (A 0 W') from VF0 a3', e]
    rw [e] at dn
    have h0 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · exact Cue.V0_lt (.inr ⟨by rw [up 2 (by omega) (by omega), cC_refl], .inr ⟨by rw [up 1 (by omega) (by omega), cC_refl], lt⟩⟩)
    · exact Cue.V0_lt (.inr ⟨by rw [up 2 (by omega) (by omega), cC_refl], .inl ⟨lt, dn 0 (by omega) (by omega)⟩⟩)
    · exact Cue.V0_lt (.inl ⟨lt, dn 1 (by omega) (by omega), dn 0 (by omega) (by omega)⟩)
  obtain ⟨e3, -⟩ := iv a3
  by_cases l3 : i = 3
  · subst l3
    have a3' : A 3 W' = 0 := by
      refine (A3_ge W').resolve_right fun k => ?_
      rw [e3] at lt
      exact k (by rw [cC_swap, lt]; rfl)
    refine ⟨?_, he, fun h => absurd a3' h⟩
    rw [VF0 a3']
    exact less (V_ne W) (V_pos a3) (bd_V.mpr (dn 2 (by omega) (by omega))) (bd_V.mpr (dn 1 (by omega) (by omega))) (dn 0 (by omega) (by omega))
  have a2 : A 2 W = 0 := by tauto
  have u3 := up 3 (by omega) (by omega)
  have a3' : A 3 W' ≠ 0 := by rw [u3]; exact a3
  have l2 : i ≠ 2 := by rintro rfl; rw [a2] at lt; exact pos lt
  have a2' : A 2 W' = 0 := by rw [up 2 (by omega) (by omega), a2]
  refine ⟨?_, he, fun _ => ⟨by rw [u3, e3], fun h => absurd a2' h⟩⟩
  have e : V W = Cue.V1 (A 1 W) (A 0 W) := VF1 a3 a2
  rw [show V W' = Cue.V1 (A 1 W') (A 0 W') from VF1 a3' a2', e]
  rw [e] at dn
  have h0 : i = 0 ∨ i = 1 := by omega
  rcases h0 with rfl | rfl
  · exact Cue.V1_lt (.inr ⟨by rw [up 1 (by omega) (by omega), cC_refl], lt⟩)
  · exact Cue.V1_lt (.inl ⟨lt, dn 0 (by omega) (by omega)⟩)

/-- A box in W with i free places makes A_i not empty. -/
theorem A_mb {k : ℕ} (k4 : k < 4) (f : fb b = k) (W : 𝔐.N) : Mb b W → A k W ≠ 0 := by
  refine strong1 (R := fun W => Mb b W → A k W ≠ 0) (.imp (sig_mb.ap2 (.const _) (.var 0)) (Fn.eqF (fn_A k) (.const _)).not) (fun W ih m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact (mb_nil m).elim
  rw [A_ne W0 k4]; split_ifs with g
  · exact ins_ne _ _
  · refine ih _ (tl_lt W0) (((mb_ne W0).mp m).resolve_left fun e => g (e ▸ f))
theorem fb_bf : fb (bf : 𝔐.N) = 3 := by
  have : lb (bf : 𝔐.N) ≠ 1 := by rw [bf, lb_node]; exact fun h => one_ne (by have := congrArg pd h; rwa [pd_succ, pd_one] at this)
  rw [fb_ne this]; simp [fr, bf]
/-- **Lemma 6 for names of the kinds 0 and 1**, for t not c and not n, if it holds for the parts of t. -/
theorem down01 (t0 : t ≠ 0) (tc : t ≠ cc) (tn : t ≠ atom 0) (n : Nm S W) (c : A 3 W = 0 ∨ A 2 W = 0) (m : Q S t W ≠ 0)
    (h1 : lb t = 1 → Low S W (lP t) ∧ NxE.Clo.Lb (t2 t)) (h2 : lb t ≠ 1 → Low S W (t1 t) ∧ Low S W (t2 t) ∧ Low S W (t3 t)) : cE (V (qq S t W)) (V W) = .lt ∧ Nm S (qq S t W) := by
  obtain ⟨F, T⟩ := tail_ex S t0 tc tn W
  obtain ⟨i, i4, h⟩ := down_sum S T (fun _ k => c.elim (A_mb (by omega) fb_bf W k.1) (A_mb (by omega) fb_bh W k.2.1)) h1 h2 le_rfl (T.mem.mp m) n.1 fun k l => bd_A S n l
  rw [T.quo]
  exact V_down S i4 n (c.imp id .inl) h

end LogicUnity.CrossRepo.WeakBase.Cup.Box
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.down01

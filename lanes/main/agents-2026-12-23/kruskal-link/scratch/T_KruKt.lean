import RoadWeakBaseKruTree
import LogicUnity.CrossRepo.RoadWeakBaseFinLin

/-!
# WEAK BASE: Kruskal's theorem for branching degree at most three, KT(Σ), and the canonical codes

In every model of RCA₀, nonstandard numbers included; `Kru.KTl 𝔐 e n` as in `RoadWeakBaseKruTree` (e = 0: the embedding as printed in arXiv 2511.11196v2, e ≠ 0: the one of the remark in the paper proof).

* `pigeon`, `fin_wqo`: (i) a sequence with values below c repeats a value; so the numbers below c, only equal ones comparable (`anti c`), are wqo.
* `kem_code`: on closed terms of Σ, read as trees with labels below P + Q, both embeddings are the embedding `Emb`. **`kt_of_ktl`**: (ii) KT_ℓ(3) ⇒ KT(P, Q) for all numbers P, Q of the model.
* **`one_of_kt`**: (iii) KT(Σ) ⇒ trees with one label and branching degree at most 3 have good pairs, for both embeddings.
* **`wo_of_ktl`**: KT_ℓ(3) ⇒ the canonical codes are a well-order; `wo_of_fin`: finitely many labels are enough, eight of them, only equal ones comparable.
Nothing is said about the strength of KT_ℓ(3) or of KT(Σ).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Kru

/-- A function of the model as a set of the model. -/
theorem fn_isFun {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) : ∃ H : Set 𝔐.N, ∃ h : IsFun H, ∀ x, h.val x = g x := by
  have h : IsFun (relSet fun x y : 𝔐.N => y = g x) := ⟨relSet_mem (by rdd [hg.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  exact ⟨_, h, fun x => mem_relSet (R := fun x y => y = g x).mp (h.pair_val x)⟩

/-! ### (i) Finitely many labels -/

open Classical in
/-- **The pigeonhole principle for coded sequences**: c + 1 numbers below c are not all different. -/
theorem pigeon (c : 𝔐.N) : ∀ s, (∀ i, i < c + 1 → ent s i < c) → ∃ j, j < c + 1 ∧ ∃ i, i < j ∧ ent s i = ent s j := by
  refine pi_induction (P := fun c => ∀ s, (∀ i, i < c + 1 → ent s i < c) → ∃ j, j < c + 1 ∧ ∃ i, i < j ∧ ent s i = ent s j)
    (Pi1.mk (R := fun v s => (∀ i, i < v 0 + 1 → ent s i < v 0) → ∃ j, j < v 0 + 1 ∧ ∃ i, i < j ∧ ent s i = ent s j) (by rdd)) (fun s h => absurd (h 0 (lt_succ_self _)) (not_lt_zero _)) (fun c ih s h => ?_) c
  have up {k : 𝔐.N} (hk : k < c + 1) : k < c + 1 + 1 := hk.trans (lt_succ_self _)
  -- the entry c is replaced by the last entry
  by_cases last : ent s (c + 1) = c
  · by_cases o : ∃ i, i < c + 1 ∧ ent s i = c
    · obtain ⟨i, hi, e⟩ := o; exact ⟨c + 1, lt_succ_self _, i, hi, e.trans last.symm⟩
    · obtain ⟨j, hj, i, hi, e⟩ := ih s fun i hi => lt_of_le_of_ne ((lt_succ_le _ _).mp (h i (up hi))) fun e => o ⟨i, hi, e⟩
      exact ⟨j, up hj, i, hi, e⟩
  · obtain ⟨g, -, -, hg⟩ := exists_mkS (g := fun i => if ent s i = c then ent s (c + 1) else ent s i) (by rdd) (c + 1)
    have ne : ent s (c + 1) < c := lt_of_le_of_ne ((lt_succ_le _ _).mp (h _ (lt_succ_self _))) last
    obtain ⟨j, hj, i, hi, e⟩ := ih g fun i hi => by
      rw [hg i hi]; split_ifs with k
      · exact ne
      · exact lt_of_le_of_ne ((lt_succ_le _ _).mp (h i (up hi))) k
    rw [hg i (hi.trans hj), hg j hj] at e
    split_ifs at e with k l l
    · exact ⟨j, up hj, i, hi, k.trans l.symm⟩
    · exact ⟨c + 1, lt_succ_self _, j, hj, e.symm⟩
    · exact ⟨c + 1, lt_succ_self _, i, hi.trans hj, e⟩
    · exact ⟨j, up hj, i, hi, e⟩

/-- The numbers below c; only equal ones are comparable. -/
def anti (c : 𝔐.N) : QO 𝔐 where
  D := {x | x < c}
  L := relSet fun x y => x = y
  memD := set0 (by rdd)
  memL := relSet_mem (by rdd)
  refl _ _ := mem_relSet.mpr rfl
  trans _ _ _ _ _ _ h k := mem_relSet.mpr ((mem_relSet.mp h).trans (mem_relSet.mp k))
theorem less_anti {c x y : 𝔐.N} : Less (anti c).L x y ↔ x = y := mem_relSet
theorem mem_anti {c x : 𝔐.N} : x ∈ (anti c).D ↔ x < c := Iff.rfl

/-- **(i) A finite antichain is wqo.** -/
theorem fin_wqo (c : 𝔐.N) : Wqo (anti c) := by
  intro F f dom
  obtain ⟨s, -, -, hs⟩ := exists_seq (R := fun i y => pair i y ∈ F) (by have := f.mem; rdd) (c + 1) fun i _ => ⟨_, f.pair_val i⟩
  have e (i) (hi : i < c + 1) : ent s i = f.val i := (f.val_eq.mpr (hs i hi)).symm
  obtain ⟨j, hj, i, hi, k⟩ := pigeon c s fun i hi => by rw [e i hi]; exact dom i
  exact ⟨i, j, hi, less_anti.mpr (by rw [← e i (hi.trans hj), ← e j hj, k])⟩

/-- The case of c labels, only equal ones comparable. -/
def Kfin (𝔐 : Model.{u}) [RCA0 𝔐] (e n c : 𝔐.N) : Prop := GoodPairs {t : 𝔐.N | Kt (anti c).D n t} (Kem (anti c) e)
theorem KTl.fin {e n : 𝔐.N} (h : KTl 𝔐 e n) (c : 𝔐.N) : Kfin 𝔐 e n c := h (anti c) (fin_wqo c)

/-- The number three. -/
def three : 𝔐.N := 1 + 1 + 1
theorem leng_three (x y z : 𝔐.N) : leng (cons x (cons y (cons z 0))) = three := by simp [three]

/-! ### (ii) Closed terms of Σ as trees -/

open Classical in
theorem code_ex (P : 𝔐.N) : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    ∀ t, F t = if t = atom (tl t) then cons (tl t) 0 else if t = 0 then 0 else cons (P + lb t) (cons (F (t1 t)) (cons (F (t2 t)) (cons (F (t3 t)) 0))) := by
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun t s => if t = atom (tl t) then cons (tl t) 0 else if t = 0 then 0 else cons (P + lb t) (cons (ent s (t1 t)) (cons (ent s (t2 t)) (cons (ent s (t3 t)) 0)))) (by tdd)
  refine ⟨F, hF, fun t => ?_⟩
  conv_lhs => rw [e]
  split_ifs with h k
  · rfl
  · rfl
  · rw [(mkS_spec hF t).2.2 _ (t1_lt k), (mkS_spec hF t).2.2 _ (t2_lt k), (mkS_spec hF t).2.2 _ (t3_lt k)]
/-- A closed term as a tree: the constant i has the label i, the symbol j the label P + j. -/
noncomputable def code (P t : 𝔐.N) : 𝔐.N := (code_ex P).choose t
section
variable {P Q : 𝔐.N}
theorem fn_code : Fn fun v : Fin 1 → 𝔐.N => code P (v 0) := (code_ex P).choose_spec.1
@[simp] theorem code_atom (i : 𝔐.N) : code P (atom i) = cons i 0 := by rw [code, (code_ex P).choose_spec.2, if_pos (by rw [tl_atom]), tl_atom]
@[simp] theorem code_node (j x y z : 𝔐.N) : code P (node j x y z) = cons (P + j) (cons (code P x) (cons (code P y) (cons (code P z) 0))) := by
  rw [code, (code_ex P).choose_spec.2, if_neg (node_ne_atom _ _ _ _ _), if_neg (node_ne _ _ _ _), lb_node, t1_node, t2_node, t3_node]; rfl

theorem kt_code : ∀ t, Tr P Q t → Kt (anti (P + Q)).D three (code P t) := by
  refine tr_ind (Sig0.pi1 ((sig_kt (anti (P + Q)).memD).ap1 fn_code)) (fun i hi => ?_) fun j x y z hj _ _ _ hx hy hz => ?_
  · rw [code_atom, kt_cons, leng_nil]
    exact ⟨mem_anti.mpr (hi.trans_le le_self_add), _root_.zero_le, fo_nil (anti _).memD⟩
  · rw [code_node, kt_cons, leng_three]
    simp only [fo_cons (anti _).memD]
    exact ⟨mem_anti.mpr (add_lt_add_right hj P), le_rfl, hx, hy, hz, fo_nil (anti _).memD⟩

/-- **On closed terms both embeddings are the embedding `Emb` of KT(Σ).** -/
theorem kem_code (e s t : 𝔐.N) : Tr P Q s → Tr P Q t → (Kem (anti (P + Q)) e (code P s) (code P t) ↔ Emb s t) := by
  refine sum2 (R := fun s t => Tr P Q s → Tr P Q t → (Kem (anti (P + Q)) e (code P s) (code P t) ↔ Emb s t)) (by rdd [sig_kem.ap2, sig_emb.ap2, sig_tr.ap1, fn_code.app1]) (fun s t ih hs ht => ?_) s t
  have ih (s' t') (l : s' ≤ s) (m : t' < t) := ih s' t' (add_lt_add_of_le_of_lt l m)
  rcases tr_cases ht with ⟨j, hj, rfl⟩ | ⟨j, x, y, z, hj, hx, hy, hz, rfl⟩
  · rw [emb_atom, code_atom]
    rcases tr_cases hs with ⟨i, hi, rfl⟩ | ⟨i, a, b, c, hi, ha, hb, hc, rfl⟩
    · rw [code_atom, kem_cons, less_anti, atom_inj]; simp
    · rw [code_node, kem_cons]; simp
  · have n := node_ne j x y z
    have lx := (t1_node j x y z).symm.trans_lt (t1_lt n)
    have ly := (t2_node j x y z).symm.trans_lt (t2_lt n)
    have lz := (t3_node j x y z).symm.trans_lt (t3_lt n)
    rw [emb_node, ← ih s x le_rfl lx hs hx, ← ih s y le_rfl ly hs hy, ← ih s z le_rfl lz hs hz, code_node]
    rcases tr_cases hs with ⟨i, hi, rfl⟩ | ⟨i, a, b, c, hi, ha, hb, hc, rfl⟩
    · have ne : i ≠ P + j := (hi.trans_le le_self_add).ne
      rw [code_atom, kem_cons, less_anti]; simp [ne]; tauto
    · have m := node_ne i a b c
      have la := ((t1_node i a b c).symm.trans_lt (t1_lt m)).le
      have lb' := ((t2_node i a b c).symm.trans_lt (t2_lt m)).le
      have lc := ((t3_node i a b c).symm.trans_lt (t3_lt m)).le
      have q : (∃ x' y' z', node i a b c = node j x' y' z' ∧ Emb x' x ∧ Emb y' y ∧ Emb z' z) ↔ P + i = P + j ∧ Kem (anti (P + Q)) e (code P a) (code P x) ∧ Kem (anti (P + Q)) e (code P b) (code P y) ∧ Kem (anti (P + Q)) e (code P c) (code P z) := by
        rw [ih a x la lx ha hx, ih b y lb' ly hb hy, ih c z lc lz hc hz]
        constructor
        · rintro ⟨x', y', z', h, k⟩; obtain ⟨rfl, rfl, rfl, rfl⟩ := node_inj.mp h; exact ⟨rfl, k⟩
        · rintro ⟨h, k⟩; obtain rfl := RCA0.cancel _ _ _ h; exact ⟨_, _, _, rfl, k⟩
      rw [q, code_node, kem_cons, less_anti]
      simp only [fe_cons, fe_zero, cons_ne, false_or, or_false, fe_nil, and_true, and_false, false_imp_iff, true_and]
      tauto

/-- **(ii) Kruskal's theorem for finitely many labels, only equal ones comparable, and branching degree at most three ⇒ KT for P constants and Q ternary symbols.** -/
theorem kt_of_fin {e : 𝔐.N} (h : Kfin 𝔐 e three (P + Q)) : KT 𝔐 P Q := by
  obtain ⟨H, g, v⟩ := fn_isFun (fn_code (𝔐 := 𝔐) (P := P))
  intro F f dom
  obtain ⟨i, j, l, k⟩ := h.pullback g (D := {t : 𝔐.N | Tr P Q t}) (fun t ht => by rw [v]; exact kt_code t ht) F f dom
  exact ⟨i, j, l, (kem_code e _ _ (dom i) (dom j)).mp (by rwa [v, v] at k)⟩
theorem kt_of_ktl {e : 𝔐.N} (h : KTl 𝔐 e three) : KT 𝔐 P Q := kt_of_fin (h.fin _)
end

/-! ### (iii) One label -/

open Classical in
theorem enc_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    ∀ t, F t = if tl t = 0 then atom 0 else if tl (tl t) = 0 then node 0 (F (hd (tl t))) (atom 1) (atom 1) else if tl (tl (tl t)) = 0 then node 1 (F (hd (tl t))) (F (hd (tl (tl t)))) (atom 1)
      else node (1 + 1) (F (hd (tl t))) (F (hd (tl (tl t)))) (F (hd (tl (tl (tl t))))) := by
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun t s => if tl t = 0 then atom 0 else if tl (tl t) = 0 then node 0 (ent s (hd (tl t))) (atom 1) (atom 1) else if tl (tl (tl t)) = 0 then
    node 1 (ent s (hd (tl t))) (ent s (hd (tl (tl t)))) (atom 1) else node (1 + 1) (ent s (hd (tl t))) (ent s (hd (tl (tl t)))) (ent s (hd (tl (tl (tl t)))))) (by tdd)
  refine ⟨F, hF, fun t => ?_⟩
  conv_lhs => rw [e]
  by_cases h : tl t = 0
  · rw [if_pos h, if_pos h]
  have h1 : hd (tl t) < t := (hd_lt h).trans_le (tl_le t)
  have h2 : hd (tl (tl t)) < t := ((hd_le _).trans_lt (tl_lt h)).trans_le (tl_le t)
  have h3 : hd (tl (tl (tl t))) < t := (((hd_le _).trans (tl_le _)).trans_lt (tl_lt h)).trans_le (tl_le t)
  rw [(mkS_spec hF t).2.2 _ h1, (mkS_spec hF t).2.2 _ h2, (mkS_spec hF t).2.2 _ h3]
/-- A tree with at most three subtrees at each node as a closed term of Σ; its labels are forgotten, and empty places are filled with the constant 1. -/
noncomputable def enc (t : 𝔐.N) : 𝔐.N := enc_ex.choose t
theorem fn_enc : Fn fun v : Fin 1 → 𝔐.N => enc (v 0) := enc_ex.choose_spec.1
section
variable (q a b c : 𝔐.N)
@[simp] theorem enc0 : enc (cons q 0) = atom 0 := by rw [enc, enc_ex.choose_spec.2]; simp
@[simp] theorem enc1 : enc (cons q (cons a 0)) = node 0 (enc a) (atom 1) (atom 1) := by rw [enc, enc_ex.choose_spec.2]; simp; rfl
@[simp] theorem enc2 : enc (cons q (cons a (cons b 0))) = node 1 (enc a) (enc b) (atom 1) := by rw [enc, enc_ex.choose_spec.2]; simp; rfl
@[simp] theorem enc3 : enc (cons q (cons a (cons b (cons c 0)))) = node (1 + 1) (enc a) (enc b) (enc c) := by rw [enc, enc_ex.choose_spec.2]; simp; rfl
end

/-- The four forms of a tree with branching degree at most three. -/
theorem kt_cases {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets) {t : 𝔐.N} (h : Kt D three t) : ∃ q, q ∈ D ∧ (t = cons q 0 ∨ (∃ a, t = cons q (cons a 0) ∧ Kt D three a) ∨ (∃ a b, t = cons q (cons a (cons b 0)) ∧ Kt D three a ∧ Kt D three b) ∨
    ∃ a b c, t = cons q (cons a (cons b (cons c 0))) ∧ Kt D three a ∧ Kt D three b ∧ Kt D three c) := by
  have split {n x : 𝔐.N} (l : leng x ≤ n + 1) (h : Fo D three x) : x = 0 ∨ ∃ a y, x = cons a y ∧ Kt D three a ∧ Fo D three y ∧ leng y ≤ n := by
    rcases (fo_iff' hD).mp h with e | ⟨e, -⟩
    · exact .inl e
    · rw [e] at h l; rw [e]
      obtain ⟨a, b⟩ := (fo_cons hD).mp h
      rw [leng_cons] at l
      exact .inr ⟨_, _, rfl, a, b, (add_le_add_iff_right 1).mp l⟩
  obtain ⟨e, l, b, c⟩ := h
  refine ⟨hd t, l, ?_⟩
  clear l
  generalize hd t = q, tl t = x at e b c
  subst e
  rcases split b c with rfl | ⟨a, y, rfl, ha, c, b⟩
  · exact .inl rfl
  rcases split (n := 1) b c with rfl | ⟨a', y, rfl, ha', c, b⟩
  · exact .inr (.inl ⟨a, rfl, ha⟩)
  rcases split (n := 0) (by rwa [zero_add]) c with rfl | ⟨a'', y, rfl, ha'', c, b⟩
  · exact .inr (.inr (.inl ⟨a, a', rfl, ha, ha'⟩))
  obtain rfl : y = 0 := leng_eq_zero.mp (le_antisymm b _root_.zero_le)
  exact .inr (.inr (.inr ⟨a, a', a'', rfl, ha, ha', ha''⟩))

theorem one_ne_zero' : (1 : 𝔐.N) ≠ 0 := fun h => succ_ne_zero (0 : 𝔐.N) (by rw [zero_add]; exact h)
theorem two_ne_zero' : (1 + 1 : 𝔐.N) ≠ 0 := succ_ne_zero _
theorem two_ne_one' : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne_zero' (succ_inj _ _ (h.trans (zero_add _).symm))

section
variable {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets)
include hD
theorem enc_ne {t : 𝔐.N} (h : Kt D three t) : enc t ≠ atom 1 := by
  obtain ⟨q, -, rfl | ⟨a, rfl, -⟩ | ⟨a, b, rfl, -⟩ | ⟨a, b, c, rfl, -⟩⟩ := kt_cases hD h
  · rw [enc0, Ne, atom_inj]; exact one_ne_zero'.symm
  all_goals simp
theorem enc_tr : ∀ t, Kt D three t → Tr sig4 sig4 (enc t) := by
  refine strong1 (R := fun t => Kt D three t → Tr sig4 sig4 (enc t)) (by rdd [(sig_kt hD).ap1, sig_tr.ap1, fn_enc.app1]) fun t ih h => ?_
  obtain ⟨s0, s1, s2, -⟩ := lt_sig4 (𝔐 := 𝔐)
  have low {q x : 𝔐.N} : hd x < cons q x ∨ x = 0 := by
    by_cases k : x = 0
    · exact .inr k
    · exact .inl ((hd_lt k).trans_le (by conv_lhs => rw [← tl_cons q x]
                                         exact tl_le _))
  have l1 (q a x : 𝔐.N) : a < cons q (cons a x) := by simpa using low (q := q) (x := cons a x)
  have lt (q x : 𝔐.N) : x < cons q x := by simpa using tl_lt (cons_ne q x)
  obtain ⟨q, -, rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩⟩ := kt_cases hD h
  · rw [enc0, tr_atom]; exact s0
  · rw [enc1, tr_node, tr_atom]; exact ⟨s0, ih a (l1 _ _ _) ha, s1, s1⟩
  · rw [enc2, tr_node, tr_atom]; exact ⟨s1, ih a (l1 _ _ _) ha, ih b ((l1 _ _ _).trans (lt _ _)) hb, s1⟩
  · rw [enc3, tr_node]; exact ⟨s2, ih a (l1 _ _ _) ha, ih b ((l1 _ _ _).trans (lt _ _)) hb, ih c (((l1 _ _ _).trans (lt _ _)).trans (lt _ _)) hc⟩
end

/-- **An embedding of the closed terms gives an embedding of the trees, in the printed sense**, if all labels are comparable. -/
theorem emb_enc {Q : QO 𝔐} (T : ∀ p q, p ∈ Q.D → q ∈ Q.D → Less Q.L p q) (s t : 𝔐.N) : Kt Q.D three s → Kt Q.D three t → Emb (enc s) (enc t) → Kem Q 0 s t := by
  have hD := Q.memD
  refine strong2 (R := fun t s => Kt Q.D three s → Kt Q.D three t → Emb (enc s) (enc t) → Kem Q 0 s t) (by rdd [(sig_kt hD).ap1, sig_kem.ap2, sig_emb.ap2, fn_enc.app1]) (fun t ih s hs ht h => ?_) t s
  have l1 (q a x : 𝔐.N) : a < cons q (cons a x) := by
    have := (hd_lt (cons_ne a x)).trans_le ((tl_le (cons q (cons a x))).trans' (by rw [tl_cons]))
    rwa [hd_cons] at this
  have lt (q x : 𝔐.N) : x < cons q x := by simpa using tl_lt (cons_ne q x)
  have na := enc_ne hD hs
  obtain ⟨q, hq, rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩⟩ := kt_cases hD ht
  · obtain ⟨p, hp, rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩⟩ := kt_cases hD hs <;> simp [emb_atom] at h
    exact kem_cons.mpr (.inr ⟨T _ _ hp hq, fun _ => .inl rfl, fe_nil⟩)
  all_goals
    simp only [enc1, enc2, enc3, emb_node, emb_atom, na, false_or] at h
  · have I := ih x (l1 _ _ _)
    rcases h with h | h
    · have := I s hs hx h
      obtain ⟨p, u, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
      exact kem_cons.mpr (.inl (fe_cons.mpr (.inr ⟨this, fe_nil⟩)))
    · obtain ⟨p, hp, rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩⟩ := kt_cases hD hs <;>
        simp [node_inj, one_ne_zero', two_ne_zero'] at h
      exact kem_cons.mpr (.inr ⟨T _ _ hp hq, fun h => absurd h (cons_ne _ _), fe_cons.mpr (.inr ⟨I a ha hx h, fe_nil⟩)⟩)
  · have I := ih x (l1 _ _ _)
    have J := ih y ((l1 _ _ _).trans (lt _ _))
    rcases h with h | h | h
    · have := I s hs hx h
      obtain ⟨p, u, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
      exact kem_cons.mpr (.inl (fe_cons.mpr (.inr ⟨this, fe_nil⟩)))
    · have := J s hs hy h
      obtain ⟨p, u, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
      exact kem_cons.mpr (.inl (fe_cons.mpr (.inl (fe_cons.mpr (.inr ⟨this, fe_nil⟩)))))
    · obtain ⟨p, hp, rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩⟩ := kt_cases hD hs <;>
        simp [node_inj, one_ne_zero', one_ne_zero'.symm, two_ne_one'] at h
      exact kem_cons.mpr (.inr ⟨T _ _ hp hq, fun h => absurd h (cons_ne _ _), fe_cons.mpr (.inr ⟨I a ha hx h.1, fe_cons.mpr (.inr ⟨J b hb hy h.2, fe_nil⟩)⟩)⟩)
  · have I := ih x (l1 _ _ _)
    have J := ih y ((l1 _ _ _).trans (lt _ _))
    have K := ih z (((l1 _ _ _).trans (lt _ _)).trans (lt _ _))
    rcases h with h | h | h | h
    · have := I s hs hx h
      obtain ⟨p, u, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
      exact kem_cons.mpr (.inl (fe_cons.mpr (.inr ⟨this, fe_nil⟩)))
    · have := J s hs hy h
      obtain ⟨p, u, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
      exact kem_cons.mpr (.inl (fe_cons.mpr (.inl (fe_cons.mpr (.inr ⟨this, fe_nil⟩)))))
    · have := K s hs hz h
      obtain ⟨p, u, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
      exact kem_cons.mpr (.inl (fe_cons.mpr (.inl (fe_cons.mpr (.inl (fe_cons.mpr (.inr ⟨this, fe_nil⟩)))))))
    · obtain ⟨p, hp, rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩⟩ := kt_cases hD hs <;>
        simp [node_inj, two_ne_zero'.symm, two_ne_one'.symm] at h
      exact kem_cons.mpr (.inr ⟨T _ _ hp hq, fun h => absurd h (cons_ne _ _), fe_cons.mpr (.inr ⟨I a ha hx h.1, fe_cons.mpr (.inr ⟨J b hb hy h.2.1, fe_cons.mpr (.inr ⟨K c hc hz h.2.2, fe_nil⟩)⟩)⟩)⟩)

/-- **(iii) KT(Σ) ⇒ good pairs for trees with one label and branching degree at most three**, for the printed embedding (e = 0) and the one of the remark. In the paper: KT(3). -/
theorem one_of_kt (w : KT 𝔐 sig4 sig4) (e : 𝔐.N) : Kfin 𝔐 e three 1 := by
  obtain ⟨H, g, v⟩ := fn_isFun (fn_enc (𝔐 := 𝔐))
  have T (p q : 𝔐.N) (hp : p ∈ (anti (1 : 𝔐.N)).D) (hq : q ∈ (anti (1 : 𝔐.N)).D) : Less (anti (1 : 𝔐.N)).L p q := by
    have z {x : 𝔐.N} (h : x < 1) : x = 0 := le_antisymm ((lt_succ_le _ _).mp (by rwa [zero_add])) _root_.zero_le
    exact less_anti.mpr ((z hp).trans (z hq).symm)
  intro F f dom
  obtain ⟨i, j, l, k⟩ := w.pullback g (D := {t : 𝔐.N | Kt (anti (1 : 𝔐.N)).D three t}) (fun t ht => by rw [v]; exact enc_tr (anti 1).memD t ht) F f dom
  exact ⟨i, j, l, kem_mono (emb_enc T _ _ (dom i) (dom j) (by rwa [v, v] at k))⟩

/-! ### The link with the canonical codes -/

/-- **Kruskal's theorem for eight labels, only equal ones comparable, and branching degree at most three ⇒ the canonical codes are a well-order**, in every model of RCA₀. -/
theorem wo_of_fin {e : 𝔐.N} (h : Kfin 𝔐 e three (sig4 + sig4)) : WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := kt_wo (kt_of_fin h)
/-- **KT_ℓ(3) of arXiv 2511.11196v2 ⇒ the canonical codes are a well-order**, in every model of RCA₀. (e = 0: the printed embedding.) -/
theorem wo_of_ktl {e : 𝔐.N} (h : KTl 𝔐 e three) : WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := kt_wo (kt_of_ktl h)

end Kru
end LogicUnity.CrossRepo.WeakBase

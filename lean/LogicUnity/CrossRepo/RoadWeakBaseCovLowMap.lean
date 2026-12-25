import LogicUnity.CrossRepo.RoadWeakBaseCovLowExp
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysEnd

/-!
# WEAK BASE, a well-order below the covering, part 5: the map from M_ℓ to the terms, and covcSent ⟹ mlSent over RCA₀

* **`Exk s t`**: the embedding of terms with exchange in h, where the labels of the κ_b are compared as trees, **without exchange**, and nothing is looked for inside a label (`exk_nn`, `exk_n1`). `Zk_refk`: Lemma 9 for this finer relation; the proof is that of `Zk_refl`, which states less than it proves. `covc_good_fkk`: covering gives good pairs for it.
* `Qk u`, `Lk s`: the term of an expression of M_ℓ and of a sum: as `Swo.QM` at the stages 0 and 1; ⟨2;0,q;s⟩ ↦ g(f(g c, g c, s)) if q ≡ ℓ, and κ_b(f(g c, g c, s)) with b = `lab q` if q < ℓ.
* **`Qk_refl`** (Lemma 10 of the paper proof): if Qk u is embedded in Qk v, then u ≤ v, for u, v in M_ℓ.
* **`covc_ml`: RCA₀ derives covcSent ⟹ mlSent**: if each sequence of canonical codes has a good pair under covering, then no sequence in M_ℓ descends.

No order type is stated here. The parts that are the same as for M are made by script from `RoadWeakBaseSwapOrdNot`.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j j' k x y z x' y' z' a b r s t u v w n m p q c d : 𝔐.N}
open RCA0 Ktc Skl WoK
open Ksw (Exm)
open Swo (seed_le cE_le lt_le raise_le zz)
open Cml (Ml Mls ml_iff mls_iff mls_go sig_ml sig_mls ell ml_seed mls_nil ml_mv)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The embedding with exchange in h, and labels compared as trees -/

open Classical in
theorem exk_ex : ∃ E : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧
    ∀ s t, E s t ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (lb t ≠ 1 ∧ E s (t1 t) ∨ E s (t2 t) ∨ E s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((((lb t ≠ 1 ∧ E (t1 s) (t1 t)) ∨ (lb t = 1 ∧ Emb (t1 s) (t1 t))) ∧ E (t2 s) (t2 t) ∧ E (t3 s) (t3 t)) ∨ (lb t = 0 ∧ E (t1 s) (t2 t) ∧ E (t2 s) (t1 t) ∧ E (t3 s) (t3 t)))))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun s t w => if (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (¬ lb t = 1 ∧ ent w (pair s (t1 t)) = 1 ∨ ent w (pair s (t2 t)) = 1 ∨ ent w (pair s (t3 t)) = 1 ∨
        (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((((¬ lb t = 1 ∧ ent w (pair (t1 s) (t1 t)) = 1) ∨ (lb t = 1 ∧ Emb (t1 s) (t1 t))) ∧ ent w (pair (t2 s) (t2 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1) ∨
          (lb t = 0 ∧ ent w (pair (t1 s) (t2 t)) = 1 ∧ ent w (pair (t2 s) (t1 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1))))) then 1 else 0) (by tdd [sig_emb.ap2])
  refine ⟨fun s t => F s t = 1, by rdd [hF.app2], fun s t => ?_⟩
  obtain ⟨w, hw, val⟩ := e s t
  beta_reduce
  have key : F s t = 1 ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (¬ lb t = 1 ∧ ent w (pair s (t1 t)) = 1 ∨ ent w (pair s (t2 t)) = 1 ∨ ent w (pair s (t3 t)) = 1 ∨
        (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((((¬ lb t = 1 ∧ ent w (pair (t1 s) (t1 t)) = 1) ∨ (lb t = 1 ∧ Emb (t1 s) (t1 t))) ∧ ent w (pair (t2 s) (t2 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1) ∨
          (lb t = 0 ∧ ent w (pair (t1 s) (t2 t)) = 1 ∧ ent w (pair (t2 s) (t1 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1))))) := by
    conv_lhs => rw [hw]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h => one_ne h.symm) h
  rw [key]
  refine or_congr_right (and_congr_right fun h => ?_)
  have h0 : t ≠ 0 := by rw [h]; exact node_ne _ _ _ _
  rw [val _ _ (add_lt_add_right (t1_lt h0) s), val _ _ (add_lt_add_right (t2_lt h0) s), val _ _ (add_lt_add_right (t3_lt h0) s)]
  refine or_congr_right (or_congr_right (or_congr_right (and_congr_right fun k => ?_)))
  have k0 : s ≠ 0 := by rw [k]; exact node_ne _ _ _ _
  rw [val _ _ (add_lt_add (t1_lt k0) (t1_lt h0)), val _ _ (add_lt_add (t2_lt k0) (t2_lt h0)), val _ _ (add_lt_add (t3_lt k0) (t3_lt h0)), val _ _ (add_lt_add (t1_lt k0) (t2_lt h0)), val _ _ (add_lt_add (t2_lt k0) (t1_lt h0))]

/-- **The embedding with exchange in h; at b₁ the first places are compared by `Emb`, and nothing goes into the first place.** -/
def Exk (s t : 𝔐.N) : Prop := exk_ex.choose s t
theorem sig_exk : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Exk (v 0) (v 1) := exk_ex.choose_spec.1
theorem exk_iff : Exk s t ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (lb t ≠ 1 ∧ Exk s (t1 t) ∨ Exk s (t2 t) ∨ Exk s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((((lb t ≠ 1 ∧ Exk (t1 s) (t1 t)) ∨ (lb t = 1 ∧ Emb (t1 s) (t1 t))) ∧ Exk (t2 s) (t2 t) ∧ Exk (t3 s) (t3 t)) ∨ (lb t = 0 ∧ Exk (t1 s) (t2 t) ∧ Exk (t2 s) (t1 t) ∧ Exk (t3 s) (t3 t)))))) :=
  exk_ex.choose_spec.2 s t
theorem exk_atom : Exk s (atom i) ↔ s = atom i := by rw [exk_iff]; simp
/-- The clause for two nodes, the second not b₁. -/
theorem exk_nn (o : j' ≠ 1 := by first | exact one_ne.symm | exact two_ne.2 | exact three_ne.2.1) : Exk (node j x y z) (node j' x' y' z') ↔ (Exk (node j x y z) x' ∨ Exk (node j x y z) y' ∨ Exk (node j x y z) z') ∨
    (j = j' ∧ Exk x x' ∧ Exk y y' ∧ Exk z z') ∨ (j = 0 ∧ j' = 0 ∧ Exk x y' ∧ Exk y x' ∧ Exk z z') := by
  rw [exk_iff]
  simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and, node_inj, and_true, ne_eq, o, not_false_eq_true, or_false]
  constructor
  · rintro (h | h | h | ⟨rfl, h | ⟨h0, h⟩⟩)
    exacts [.inl (.inl h), .inl (.inr (.inl h)), .inl (.inr (.inr h)), .inr (.inl ⟨rfl, h⟩), .inr (.inr ⟨h0, h0, h⟩)]
  · rintro ((h | h | h) | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩)
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr ⟨rfl, .inl h⟩)), .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩))]
/-- The clause for b₁ on the right. -/
theorem exk_n1 : Exk (node j x y z) (node 1 x' y' z') ↔ (Exk (node j x y z) y' ∨ Exk (node j x y z) z') ∨ (j = 1 ∧ Emb x x' ∧ Exk y y' ∧ Exk z z') := by
  have h1 : (1 : 𝔐.N) ≠ 0 := one_ne
  rw [exk_iff]
  simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and, node_inj, and_true, ne_eq, not_true_eq_false, h1, or_false, or_assoc]
theorem exk_in (h : Exk s x' ∨ Exk s y' ∨ Exk s z') (o : j' ≠ 1 := by first | exact one_ne.symm | exact two_ne.2 | exact three_ne.2.1) : Exk s (node j' x' y' z') := by
  rw [exk_iff]; simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and, ne_eq, o, not_false_eq_true]; tauto
theorem exk_ik (h : Exk s y') : Exk s (node 1 x' y' z') := by
  rw [exk_iff]; simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and]; tauto
theorem cc_fkk (h : Fk t) : Exk cc t := by
  refine strong1 (R := fun t => Fk t → Exk cc t) (by unfold cc; tdd [sig_fk.ap1, sig_exk.ap2]) (fun t ih h => ?_) t h
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, -, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · exact exk_atom.mpr rfl
  · exact exk_in (.inr (.inr (ih _ (lt_node _ _ _ _).2.2 a)))
  · exact exk_in (.inl (ih _ (lt_node _ _ _ _).1 a))
  · exact exk_ik (ih _ (lt_node _ _ _ _).2.1 a)
  · exact exk_in (.inl (ih _ (lt_node _ _ _ _).1 a))

/-! ### Lemma 9 for this relation -/

theorem Zk_botk (v p u : 𝔐.N) : Fk v → Fk u → (Emb (Zk (fst p) u) (Zk (snd p) v) → Exk u v) ∧ ((u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) → Emb (t3 (Zk (fst p) u)) (Zk (snd p) v) → Exk u v) := by
  refine strong3 (R := fun v p u => Fk v → Fk u → (Emb (Zk (fst p) u) (Zk (snd p) v) → Exk u v) ∧ ((u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) → Emb (t3 (Zk (fst p) u)) (Zk (snd p) v) → Exk u v))
    (by tdd [sig_fk.ap1, sig_emb.ap2, sig_exk.ap2, fn_Zk.app2]) (fun v IH p u hv hu => ?_) v p u
  generalize fst p = n, snd p = m
  have ih {v' : 𝔐.N} (l : v' < v) (k : Fk v') {u' : 𝔐.N} (hu' : Fk u') (n m : 𝔐.N) (h : Emb (Zk n u') (Zk m v')) : Exk u' v' := by
    have := (IH v' l (pair n m) u' k hu').1; rw [fst_pair, snd_pair] at this; exact this h
  have ih2 {v' : 𝔐.N} (l : v' < v) (k : Fk v') (n m : 𝔐.N) (s : u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) (h : Emb (t3 (Zk n u)) (Zk m v')) : Exk u v' := by
    have := (IH v' l (pair n m) u k hu).2 s; rw [fst_pair, snd_pair] at this; exact this h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  have cc' : Exk (cc : 𝔐.N) cc := exk_atom.mpr rfl
  -- the sum of h(x,y) and of κ_b(x)
  have sum : (u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) → Emb (t3 (Zk n u)) (Zk m v) → Exk u v := by
    intro s h
    have ih2' {v' : 𝔐.N} (l : v' < v) (k : Fk v') (m : 𝔐.N) (h : Emb (t3 (Zk n u)) (Zk m v')) : Exk u v' := ih2 l k n m s h
    -- the root of the sum, and that c goes into it
    have shape : (∃ x y p q, u = hh x y ∧ Fk x ∧ Fk y ∧ (p = x ∧ q = y ∨ p = y ∧ q = x) ∧ t3 (Zk n u) = node 0 (Zk n p) (Zk n q) (atom 0)) ∨
        ∃ b x, u = kk b x ∧ Fb b ∧ Fk x ∧ t3 (Zk n u) = node 1 (node 0 (Zk n x) tw (atom 0)) b (atom 0) := by
      rcases fk_iff.mp hu with e | ⟨x, e, -⟩ | ⟨x, y, e, a, b⟩ | ⟨b, x, e, hb, a⟩ | ⟨x, y, z, e, -⟩
      · rw [e] at s; exact s.elim (fun s => absurd s (atom_ne_node _ _ _ _ _)) fun s => absurd s (atom_ne_node _ _ _ _ _)
      · rw [e] at s; exact s.elim (fun s => absurd (node_inj.mp s).1.symm n3) fun s => absurd (node_inj.mp s).1.symm n5
      · obtain ⟨p, q, pq, eZ⟩ := Zk_hh n x y
        exact .inl ⟨x, y, p, q, e, a, b, pq, by rw [e, eZ, t3_node]⟩
      · exact .inr ⟨b, x, e, hb, a, by rw [e, Zk_kk hb, t3_node]⟩
      · rw [e] at s; exact s.elim (fun s => absurd (node_inj.mp s).1.symm n2) fun s => absurd (node_inj.mp s).1.symm n4
    have hc : Emb cc (t3 (Zk n u)) := by
      rcases shape with ⟨x, y, p, q, -, a, b, pq, e⟩ | ⟨b, x, -, -, a, e⟩ <;> rw [e]
      · refine emb_in (.inl ?_); rcases pq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [cc_Zk a n, cc_Zk b n]
      · exact emb_in (.inl (emb_in (.inl (cc_Zk a n))))
    have root : ∃ j x y, (j = 0 ∨ j = 1) ∧ t3 (Zk n u) = node j x y (atom 0) := by
      rcases shape with ⟨x, y, p, q, -, -, -, -, e⟩ | ⟨b, x, -, -, -, e⟩
      exacts [⟨_, _, _, .inl rfl, e⟩, ⟨_, _, _, .inr rfl, e⟩]
    have r2 : ∀ {x y z : 𝔐.N}, Emb (t3 (Zk n u)) (node (1 + 1) x y z) → Emb (t3 (Zk n u)) x ∨ Emb (t3 (Zk n u)) y ∨ Emb (t3 (Zk n u)) z := fun h => by
      obtain ⟨j, x, y, hj, e⟩ := root
      rw [e] at h ⊢
      rcases emb_nn.mp h with h | ⟨h, -⟩
      · exact h
      · rcases hj with rfl | rfl; exacts [absurd h n2, absurd h n4]
    have at0 {i : 𝔐.N} : ¬ Emb (t3 (Zk n u)) (atom i) := by obtain ⟨j, x, y, -, e⟩ := root; rw [e]; exact not_atom
    rcases fk_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨b', x', rfl, hb', a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Zk_cc] at h
      rcases r2 h with h | h | h <;> exact absurd h at0
    · rw [Zk_gg a'] at h
      obtain ⟨j, x, y, hj, e⟩ := root
      have h2 := ih2' (lt_node _ _ _ _).2.2 a' (m + 1)
      rw [e] at h h2
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · exact exk_in (.inr (.inr (h2 h)))
      · rcases hj with rfl | rfl; exacts [absurd h n3, absurd h n5]
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Zk_hh m x' y'
      rw [eZ'] at h
      rcases r2 h with h | h | h
      · exact absurd h at0
      · exact absurd h at0
      have thr1 (h : Emb (t3 (Zk n u)) (Zk m p') ∨ Emb (t3 (Zk n u)) (Zk m q')) : Exk u (hh x' y') := by
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with h | h
        exacts [exk_in (.inl (ih2' la a' _ h)), exk_in (.inr (.inl (ih2' lb b' _ h))), exk_in (.inr (.inl (ih2' lb b' _ h))), exk_in (.inl (ih2' la a' _ h))]
      rcases shape with ⟨x, y, p, q, e, a, b, pq, eS⟩ | ⟨b, x, e, hb, a, eS⟩
      · rw [eS] at h thr1
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
        · exact thr1 (.inl h)
        · exact thr1 (.inr h)
        · exact absurd h not_atom
        · rw [e]
          rcases pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (exk_nn).mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h1, ih lb b' b _ _ h2, cc'⟩))
          · exact (exk_nn).mpr (.inr (.inr ⟨rfl, rfl, ih lb b' a _ _ h1, ih la a' b _ _ h2, cc'⟩))
          · exact (exk_nn).mpr (.inr (.inr ⟨rfl, rfl, ih lb b' a _ _ h2, ih la a' b _ _ h1, cc'⟩))
          · exact (exk_nn).mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h2, ih lb b' b _ _ h1, cc'⟩))
      · rw [eS] at h thr1
        rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        exacts [thr1 (.inl h), thr1 (.inr h), absurd h not_atom, absurd h.symm n1]
    · -- into κ_b'(x')
      have l' : x' < kk b' x' := (lt_node _ _ _ _).2.1
      rw [Zk_kk hb'] at h
      rcases r2 h with h | h | h
      · exact absurd h at0
      · exact absurd h at0
      have go (h : Emb (t3 (Zk n u)) (Zk m x')) : Exk u (kk b' x') := exk_ik (ih2' l' a' _ h)
      have nb : ¬ Emb (t3 (Zk n u)) b' := no_emb hc (cc_lb hb'.1.1)
      have nt : ¬ Emb (t3 (Zk n u)) tw := no_emb hc cc_tw
      rcases shape with ⟨x, y, p, q, e, a, b, pq, eS⟩ | ⟨b, x, e, hb, a, eS⟩
      · rw [eS] at h go nb nt
        rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
          · exact go h
          · exact absurd h nt
          · exact absurd h not_atom
          · refine absurd h (no_emb ?_ cc_tw)
            rcases pq with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [cc_Zk b n, cc_Zk a n]
        · exact absurd h nb
        · exact absurd h not_atom
        · exact absurd h n1
      · rw [eS] at h go nb nt
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
          exacts [go h, absurd h nt, absurd h not_atom, absurd h.symm n1]
        · exact absurd h nb
        · exact absurd h not_atom
        · have hx : Emb (Zk n x) (Zk m x') := by
            rcases emb_nn.mp h1 with (h | h | h) | ⟨-, h, -⟩
            · exact (emb_sub h).1
            · exact absurd (emb_sub h).1 (no_emb (cc_Zk a n) cc_tw)
            · exact absurd h not_atom
            · exact h
          rw [e]; exact exk_n1.mpr (.inr ⟨rfl, h2, ih l' a' a _ _ hx, cc'⟩)
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Zk_ff] at h
      rcases r2 h with h | h | h
      · exact exk_in (.inl (ih2' la a' _ h))
      · exact exk_in (.inr (.inl (ih2' lb b' _ h)))
      have go := ih2' lc c' m
      rcases shape with ⟨x, y, p, q, e, a, b, pq, eS⟩ | ⟨b, x, e, hb, a, eS⟩
      · rw [eS] at h go
        rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        exacts [exk_in (.inr (.inr (go h))), absurd h not_atom, absurd h not_atom, absurd h n1]
      · rw [eS] at h go
        rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
        · exact exk_in (.inr (.inr (go h)))
        · exact absurd h not_atom
        · exact absurd h not_atom
        · obtain ⟨P, d, rfl, -⟩ := (lb_cases hb.1.1).resolve_left (fb_ne hb)
          exact absurd h not_atom
  refine ⟨fun h => ?_, sum⟩
  have na := Zk_atom hu n
  have low {j x y : 𝔐.N} := Zk_low (n := n) (j := j) (x := x) (y := y) hu
  have nc {y : 𝔐.N} := no_emb (y := y) (cc_Zk hu n)
  -- the tree of u in the last part of the tree of κ_b'(x')
  have inK {b' x' : 𝔐.N} (hb' : Fb b') (h : Emb (Zk n u) (node 1 (node 0 (Zk m x') tw (atom 0)) b' (atom 0))) : Emb (Zk n u) (Zk m x') :=
    (low (.inl rfl) ((low (.inr rfl) h).resolve_right (nc (cc_lb hb'.1.1)))).resolve_right (nc cc_tw)
  rcases fk_iff.mp hu with e | ⟨x, e, a⟩ | ⟨x, y, e, a, b⟩ | ⟨b, x, e, hb, a⟩ | ⟨x, y, z, e, a, b, c⟩
  · rw [e]; exact cc_fkk hv
  · -- g(x)
    have eZ : Zk n u = node (1 + 1 + 1) (atom 0) (atom 0) (Zk (n + 1) x) := by rw [e, Zk_gg a]
    rcases fk_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨b', x', rfl, hb', a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Zk_cc, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.symm n6]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      rw [Zk_gg a', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exk_in (.inr (.inr (ih l a' hu _ _ h)))
      · rw [e]; exact (exk_nn).mpr (.inr (.inl ⟨rfl, exk_atom.mpr rfl, exk_atom.mpr rfl, ih l a' a _ _ h⟩))
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Zk_hh m x' y'
      rw [eZ', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases low (.inl rfl) h with h | h
        exacts [exk_in (.inl (ih la a' hu _ _ h)), exk_in (.inr (.inl (ih lb b' hu _ _ h))), exk_in (.inr (.inl (ih lb b' hu _ _ h))), exk_in (.inl (ih la a' hu _ _ h))]
      · exact absurd h.symm n6
    · rw [Zk_kk hb', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exk_ik (ih (lt_node _ _ _ _).2.1 a' hu _ _ (inK hb' h))
      · exact absurd h.symm n6
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Zk_ff, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · rw [← eZ] at h; exact exk_in (.inl (ih la a' hu _ _ h))
      · rw [← eZ] at h; exact exk_in (.inr (.inl (ih lb b' hu _ _ h)))
      · rw [← eZ] at h; exact exk_in (.inr (.inr (ih lc c' hu _ _ (Zk_pow hu h))))
      · exact absurd h.symm n6
  · -- h(x,y): through the sum
    obtain ⟨p, q, -, eZ⟩ := Zk_hh n x y
    refine sum (.inl (by rw [e]; simp [hh])) ?_
    rw [e, eZ] at h
    rw [e, eZ, t3_node]
    exact (emb_sub h).2.2
  · -- κ_b(x): through the sum
    refine sum (.inr (by rw [e]; simp [kk])) ?_
    rw [e, Zk_kk hb] at h
    rw [e, Zk_kk hb, t3_node]
    exact (emb_sub h).2.2
  · -- f(x,y,z)
    have eZ : Zk n u = node (1 + 1) (Zk n x) (Zk n y) (node 1 (Zk n z) (atom 1) (atom 0)) := by rw [e, Zk_ff]
    rcases fk_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨b', x', rfl, hb', a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Zk_cc, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h (Zk_atom a _ _)]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      rw [Zk_gg a', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exk_in (.inr (.inr (ih l a' hu _ _ h)))
      · exact absurd h n6
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Zk_hh m x' y'
      rw [eZ', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases low (.inl rfl) h with h | h
        exacts [exk_in (.inl (ih la a' hu _ _ h)), exk_in (.inr (.inl (ih lb b' hu _ _ h))), exk_in (.inr (.inl (ih lb b' hu _ _ h))), exk_in (.inl (ih la a' hu _ _ h))]
      · exact absurd h (Zk_atom a _ _)
    · rw [Zk_kk hb', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exk_ik (ih (lt_node _ _ _ _).2.1 a' hu _ _ (inK hb' h))
      · exact absurd h (Zk_atom a _ _)
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Zk_ff, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, h3⟩
      · rw [← eZ] at h; exact exk_in (.inl (ih la a' hu _ _ h))
      · rw [← eZ] at h; exact exk_in (.inr (.inl (ih lb b' hu _ _ h)))
      · rw [← eZ] at h; exact exk_in (.inr (.inr (ih lc c' hu _ _ (Zk_pow hu h))))
      · rw [e]; exact (exk_nn).mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h1, ih lb b' b _ _ h2, ih lc c' c _ _ (Zk_pow c (emb_sub h3).1)⟩))
/-- **Lemma 9**, with the labels compared as trees. -/
theorem Zk_refk (hu : Fk u) (hv : Fk v) (h : Emb (Zk n u) (Zk m v)) : Exk u v := by
  have := (Zk_botk v (pair n m) u hv hu).1; rw [fst_pair, snd_pair] at this; exact this h
/-- **If each sequence of canonical codes has a good pair under covering, then each sequence of terms over c, g, h, f and the κ_b has a good pair**, in every model of RCA₀. -/
theorem covc_good_fkk (w : GoodPairs {U : 𝔐.N | Cod U} Cov) : GoodPairs {t : 𝔐.N | Fk t} Exk := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun t => prt (Jk 0 t)) (by rdd [fn_prt.app1, fn_Jk.app2])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {t : 𝔐.N | Fk t}) (fun t k => by rw [v]; exact Urd.cod_print (Jk_leg k 0)) F f dom
  rw [v, v] at e
  have hi := Jk_leg (dom i) 0
  have hj := Jk_leg (dom j) 0
  have L {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp e
  rw [Jk_can (dom i), Jk_can (dom j)] at k
  exact ⟨i, j, l, Zk_refk (dom i) (dom j) k⟩

/-! ### The map -/

open Classical in
theorem qk_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then zz else if hd u = 0 then ff (C (t1 u)) (C (t2 u)) (L (t3 u)) else
      if hd u = 1 then hh (C (t2 u)) (ff zz (C (t2 u)) (L (t3 u))) else if cE (t2 u) ell = .lt then kk (lab (t2 u)) (ff zz zz (L (t3 u))) else gg (ff zz zz (L (t3 u)))) ∧
    ∀ s, L s = if s = 0 then cc else ff (C (ato s)) cc (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair
      (if u = 0 then zz else if hd u = 0 then ff (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))) else
        if hd u = 1 then hh (fst (ent s (t2 u))) (ff zz (fst (ent s (t2 u))) (snd (ent s (t3 u)))) else if cE (t2 u) ell = .lt then kk (lab (t2 u)) (ff zz zz (snd (ent s (t3 u)))) else gg (ff zz zz (snd (ent s (t3 u)))))
      (if u = 0 then cc else ff (fst (ent s (ato u))) cc (snd (ent s (tl u))))) (by unfold zz gg hh kk ff cc; odd [OFn.sig, ofn_cE.app2, Fn.ato, fn_lab.app1, fn_ta.app1, fn_Re.app1, fn_tb.app1, fn_fp.app2])
  refine ⟨fun u => fst (F u), fun u => snd (F u), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, fst_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, snd_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (ato_lt u0), val _ (tl_lt u0)]
/-- **The term of an expression.** -/
noncomputable def Qk (u : 𝔐.N) : 𝔐.N := qk_ex.choose u
/-- The term of a sum. -/
noncomputable def Lk (s : 𝔐.N) : 𝔐.N := qk_ex.choose_spec.choose s
theorem fn_Qk : Fn fun v : Fin 1 → 𝔐.N => Qk (v 0) := qk_ex.choose_spec.choose_spec.1
theorem fn_Lk : Fn fun v : Fin 1 → 𝔐.N => Lk (v 0) := qk_ex.choose_spec.choose_spec.2.1
theorem Qk_seed : Qk (0 : 𝔐.N) = zz := by rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem Qk_0 (h : u ≠ 0) (k : hd u = 0) : Qk u = ff (Qk (t1 u)) (Qk (t2 u)) (Lk (t3 u)) := by rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_pos k]; rfl
theorem Qk_1 (h : u ≠ 0) (k : hd u = 1) : Qk u = hh (Qk (t2 u)) (ff zz (Qk (t2 u)) (Lk (t3 u))) := by
  rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_neg (by rw [k]; exact one_ne), if_pos k]; rfl
theorem Qk_2 (h : u ≠ 0) (k : hd u = 1 + 1) : (cE (t2 u) ell = .lt ∧ Qk u = kk (lab (t2 u)) (ff zz zz (Lk (t3 u)))) ∨ (cE (t2 u) ell ≠ .lt ∧ Qk u = gg (ff zz zz (Lk (t3 u)))) := by
  rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_neg (by rw [k]; exact two_ne.1), if_neg (by rw [k]; exact two_ne.2)]
  by_cases c : cE (t2 u) ell = .lt
  · rw [if_pos c]; exact .inl ⟨c, rfl⟩
  · rw [if_neg c]; exact .inr ⟨c, rfl⟩
theorem Lk_nil : Lk (0 : 𝔐.N) = cc := by rw [Lk, qk_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem Lk_ne (h : s ≠ 0) : Lk s = ff (Qk (ato s)) cc (Lk (tl s)) := by rw [Lk, qk_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem Qk_mv0 : Qk (mv 0 p q s) = ff (Qk p) (Qk q) (Lk s) := by rw [Qk_0 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv]

/-! ### Small facts on the embedding -/

theorem nk_cc : ¬ Exk (node j x y z) (cc : 𝔐.N) := fun h => node_ne_atom _ _ _ _ _ (exk_atom.mp h)
theorem kff {x' y' z' : 𝔐.N} (h : Exk (ff x y z) (ff x' y' z')) : (Exk (ff x y z) x' ∨ Exk (ff x y z) y' ∨ Exk (ff x y z) z') ∨ Exk x x' ∧ Exk y y' ∧ Exk z z' := by
  rcases (exk_nn).mp h with h | h | h
  exacts [.inl h, .inr h.2, absurd h.1 two_ne.1]
theorem kgf {x' y' z' : 𝔐.N} (h : Exk (gg x) (ff x' y' z')) : Exk (gg x) x' ∨ Exk (gg x) y' ∨ Exk (gg x) z' := by
  rcases (exk_nn).mp h with h | h | h
  exacts [h, absurd h.1 three_ne.2.2, absurd h.1 three_ne.1]
theorem khf {x' y' z' : 𝔐.N} (h : Exk (hh x y) (ff x' y' z')) : Exk (hh x y) x' ∨ Exk (hh x y) y' ∨ Exk (hh x y) z' := by
  rcases (exk_nn).mp h with h | h | h
  exacts [h, absurd h.1.symm two_ne.1, absurd h.2.1 two_ne.1]
theorem kfh {x' y' : 𝔐.N} (h : Exk (ff x y z) (hh x' y')) : Exk (ff x y z) x' ∨ Exk (ff x y z) y' := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [.inl h, .inr h, absurd h nk_cc, absurd h.1 two_ne.1, absurd h.1 two_ne.1]
theorem kgh {x' y' : 𝔐.N} (h : Exk (gg x) (hh x' y')) : Exk (gg x) x' ∨ Exk (gg x) y' := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [.inl h, .inr h, absurd h nk_cc, absurd h.1 three_ne.1, absurd h.1 three_ne.1]
theorem khh {x' y' : 𝔐.N} (h : Exk (hh x y) (hh x' y')) : (Exk (hh x y) x' ∨ Exk (hh x y) y') ∨ (Exk x x' ∧ Exk y y') ∨ Exk x y' ∧ Exk y x' := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [.inl (.inl h), .inl (.inr h), absurd h nk_cc, .inr (.inl ⟨h.2.1, h.2.2.1⟩), .inr (.inr ⟨h.2.2.1, h.2.2.2.1⟩)]
theorem kfg (h : Exk (ff x y z) (gg s)) : Exk (ff x y z) s := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [absurd h nk_cc, absurd h nk_cc, h, absurd h.1.symm three_ne.2.2, absurd h.1 two_ne.1]
theorem khg (h : Exk (hh x y) (gg s)) : Exk (hh x y) s := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [absurd h nk_cc, absurd h nk_cc, h, absurd h.1.symm three_ne.1, absurd h.2.1 three_ne.1]
theorem kgg (h : Exk (gg x) (gg s)) : Exk (gg x) s ∨ Exk x s := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [absurd h nk_cc, absurd h nk_cc, .inl h, .inr h.2.2.2, absurd h.1 three_ne.1]

theorem kkf (h : Exk (kk x y) (ff x' y' z')) : Exk (kk x y) x' ∨ Exk (kk x y) y' ∨ Exk (kk x y) z' := by
  rcases (exk_nn).mp h with h | h | h
  exacts [h, absurd h.1.symm two_ne.2, absurd h.1 one_ne]
theorem kkh (h : Exk (kk x y) (hh x' y')) : Exk (kk x y) x' ∨ Exk (kk x y) y' := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [.inl h, .inr h, absurd h nk_cc, absurd h.1 one_ne, absurd h.1 one_ne]
theorem kkg (h : Exk (kk x y) (gg s)) : Exk (kk x y) s := by
  rcases (exk_nn).mp h with (h | h | h) | h | h
  exacts [absurd h nk_cc, absurd h nk_cc, h, absurd h.1.symm three_ne.2.1, absurd h.1 one_ne]
theorem kkk (h : Exk (kk x y) (kk x' y')) : Exk (kk x y) y' ∨ Emb x x' ∧ Exk y y' := by
  rcases exk_n1.mp h with (h | h) | h
  exacts [.inl h, absurd h nk_cc, .inr ⟨h.2.1, h.2.2.1⟩]
theorem kfk (h : Exk (ff x y z) (kk x' y')) : Exk (ff x y z) y' := by
  rcases exk_n1.mp h with (h | h) | h
  exacts [h, absurd h nk_cc, absurd h.1 two_ne.2]
theorem khk (h : Exk (hh x y) (kk x' y')) : Exk (hh x y) y' := by
  rcases exk_n1.mp h with (h | h) | h
  exacts [h, absurd h nk_cc, absurd h.1 one_ne.symm]
theorem kgk (h : Exk (gg x) (kk x' y')) : Exk (gg x) y' := by
  rcases exk_n1.mp h with (h | h) | h
  exacts [h, absurd h nk_cc, absurd h.1 three_ne.2.1]

theorem Qk_cc : ¬ Exk (Qk u) (cc : 𝔐.N) := by
  by_cases u0 : u = 0
  · rw [u0, Qk_seed]; exact nk_cc
  by_cases h0 : hd u = 0
  · rw [Qk_0 u0 h0]; exact nk_cc
  by_cases h1 : hd u = 1
  · rw [Qk_1 u0 h1]; exact nk_cc
  · rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_neg u0, if_neg h0, if_neg h1]; split_ifs <;> exact nk_cc
theorem Lk_cc (h : s ≠ 0) : ¬ Exk (Lk s) (cc : 𝔐.N) := by rw [Lk_ne h]; exact nk_cc
theorem Lk_zz (h : s ≠ 0) : ¬ Exk (Lk s) (zz : 𝔐.N) := fun k => by rw [Lk_ne h] at k; exact nk_cc (kfg k)
theorem Qk_zz (h : u ≠ 0) (m : Cml.Shl u) : ¬ Exk (Qk u) (zz : 𝔐.N) := fun k => by
  rcases m with m | ⟨m, -⟩ | ⟨m, -⟩
  · rw [Qk_0 h m] at k; exact nk_cc (kfg k)
  · rw [Qk_1 h m] at k; exact nk_cc (khg k)
  · rcases Qk_2 h m with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at k
    · exact nk_cc (kkg k)
    · rcases kgg k with k | k <;> exact nk_cc k

/-! ### The map reflects the embedding -/

/-- The four statements for a second argument v: expression or sum on the left, expression or sum on the right. -/
def Rq (v u : 𝔐.N) : Prop := (Ml u → Ml v → Exk (Qk u) (Qk v) → cE u v ≠ .gt) ∧ (Ml u → Mls v → Exk (Qk u) (Lk v) → v ≠ 0 ∧ cE u (ato v) ≠ .gt) ∧
  (Mls u → Ml v → Exk (Lk u) (Qk v) → cC u (tm (v + 1) 0 0) ≠ .gt) ∧ (Mls u → Mls v → Exk (Lk u) (Lk v) → cC u v ≠ .gt)
theorem sig_rq : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rq (v 0) (v 1) := by
  unfold Rq tm; odd [ofn_cE.app2, ofn_cC.app2, sig_ml.ap1, sig_mls.ap1, sig_exk.ap2, fn_Qk.app1, fn_Lk.app1, Fn.ato]
section
variable (mp' : Ml p) (mq : Ml q) (ms : Mls s) (ip : ∀ u, Rq p u) (iq : ∀ u, Rq q u) (is : ∀ u, Rq s u)
include mp' mq ms ip iq is
/-- Expression in an expression of stage 0. -/
theorem step0 (hu : Ml u) (h : Exk (Qk u) (ff (Qk p) (Qk q) (Lk s))) : cE u (mv 0 p q s) ≠ .gt := by
  obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne 0 p q s)
  rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
  have comp (h : Exk (Qk u) (Qk p) ∨ Exk (Qk u) (Qk q) ∨ Exk (Qk u) (Lk s)) : cE u (mv 0 p q s) ≠ .gt := by
    rcases h with h | h | h
    · exact cE_le ((ip u).1 hu mp' h) (lt_le p1)
    · exact cE_le ((iq u).1 hu mq h) p2
    · obtain ⟨s0, k⟩ := (is u).2.1 hu ms h
      exact cE_le k (ato_le_of s0 ((mls_iff.mp ms).resolve_left s0).1 p4)
  by_cases u0 : u = 0
  · rw [u0]; exact seed_le _
  obtain ⟨-, sh, a1, a2, a3⟩ := (ml_iff.mp hu).resolve_left u0
  rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩
  · have e := Qk_0 u0 m
    rw [e] at h
    rcases kff h with h | ⟨h1, h2, h3⟩
    · rw [← e] at h; exact comp h
    · exact mv_mono u0 (mv_ne _ _ _ _) (by rw [m]; exact _root_.zero_le) (by rw [t1_mv]; exact (ip _).1 a1 mp' h1) (by rw [t2_mv]; exact (iq _).1 a2 mq h2) (by rw [t3_mv]; exact (is _).2.2.2 a3 ms h3)
  · have e := Qk_1 u0 m
    rw [e] at h; have := khf h; rw [← e] at this; exact comp this
  · rcases Qk_2 u0 m with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at h; have := kkf h; rw [← e] at this; exact comp this
    · rw [e] at h; have := kgf h; rw [← e] at this; exact comp this
/-- Sum in an expression of stage 0. -/
theorem step0' (hu : Mls u) (h : Exk (Lk u) (ff (Qk p) (Qk q) (Lk s))) : cC u (tm (mv 0 p q s + 1) 0 0) ≠ .gt := by
  obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne 0 p q s)
  rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
  by_cases u0 : u = 0
  · rw [u0]; exact cC_zero_le _
  obtain ⟨o, -, -, a1, a2⟩ := (mls_iff.mp hu).resolve_left u0
  have e := Lk_ne u0
  rw [e] at h
  rcases kff h with (h | h | h) | ⟨h, -⟩
  · rw [← e] at h; exact cC_trans ((ip u).2.2.1 hu mp' h) (one_mono (lt_le p1))
  · rw [← e] at h; exact cC_trans ((iq u).2.2.1 hu mq h) (one_mono p2)
  · rw [← e] at h; exact cC_trans ((is u).2.2.2 hu ms h) p4
  · have l := (cE_T3 _ p _).2.2.1 ((ip _).1 a1 mp' h) p1
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ, l]; simp
end

theorem rq_step (ih : ∀ v', v' < v → ∀ u : 𝔐.N, Rq v' u) (u : 𝔐.N) : Rq v u := by
  -- ⟨0; the parts of v⟩ is below v
  have low (v0 : v ≠ 0) : cE (mv 0 (t1 v) (t2 v) (t3 v)) v ≠ .gt :=
    mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv, cE_refl]; simp) (by rw [t2_mv, cE_refl]; simp) (by rw [t3_mv, cC_refl]; simp)
  have S0 (v0 : v ≠ 0) (hv : Ml v) {w : 𝔐.N} (hw : Ml w) (h : Exk (Qk w) (ff (Qk (t1 v)) (Qk (t2 v)) (Lk (t3 v)))) : cE w (mv 0 (t1 v) (t2 v) (t3 v)) ≠ .gt := by
    obtain ⟨-, -, b1, b2, b3⟩ := (ml_iff.mp hv).resolve_left v0
    exact step0 b1 b2 b3 (ih _ (t1_lt v0)) (ih _ (t2_lt v0)) (ih _ (t3_lt v0)) hw h
  have S0' (v0 : v ≠ 0) (hv : Ml v) (hu : Mls u) (h : Exk (Lk u) (ff (Qk (t1 v)) (Qk (t2 v)) (Lk (t3 v)))) : cC u (tm (v + 1) 0 0) ≠ .gt := by
    obtain ⟨-, -, b1, b2, b3⟩ := (ml_iff.mp hv).resolve_left v0
    exact cC_trans (step0' b1 b2 b3 (ih _ (t1_lt v0)) (ih _ (t2_lt v0)) (ih _ (t3_lt v0)) hu h) (one_mono (low v0))
  refine ⟨fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_⟩
  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0]; exact seed_le _
    obtain ⟨-, sh, a1, a2, a3⟩ := (ml_iff.mp hu).resolve_left u0
    by_cases v0 : v = 0
    · rw [v0, Qk_seed] at h; exact absurd h (Qk_zz u0 sh)
    obtain ⟨-, sh', b1, b2, b3⟩ := (ml_iff.mp hv).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [Qk_0 v0 m'] at h; exact cE_le (S0 v0 hv hu h) (low v0)
    · have S := S0 v0 hv (w := u) hu
      rw [Qk_1 v0 m'] at h; rw [e1, Qk_seed] at S
      have comp (h : Exk (Qk u) (Qk (t2 v)) ∨ Exk (Qk u) (ff zz (Qk (t2 v)) (Lk (t3 v)))) : cE u v ≠ .gt := by
        rcases h with h | h
        · exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
        · refine cE_le (S h) ?_
          have := low v0; rwa [e1] at this
      rcases sh with m | ⟨m, d1⟩ | ⟨m, -⟩
      · have e := Qk_0 u0 m; rw [e] at h; have := kfh h; rw [← e] at this; exact comp this
      · have e := Qk_1 u0 m
        rw [e] at h
        have mu : Ml (mv 0 0 (t2 u) (t3 u)) := ml_mv.mpr ⟨.inl rfl, ml_seed, a2, a3⟩
        have eu : Qk (mv 0 0 (t2 u) (t3 u)) = ff zz (Qk (t2 u)) (Lk (t3 u)) := by rw [Qk_mv0, Qk_seed]
        rcases khh h with h | ⟨h1, h2⟩ | ⟨-, h2⟩
        · rw [← e] at h; exact comp h
        · have q1 := (ih _ (t2_lt v0) _).1 a2 b2 h1
          have fin (k : cC (t3 u) (t3 v) ≠ .gt) : cE u v ≠ .gt := mv_mono u0 v0 (by rw [m, m']) (by rw [d1]; exact seed_le _) q1 k
          rcases kff h2 with (h | h | h) | ⟨-, -, h⟩
          · exact absurd (kfg h) nk_cc
          · rw [← eu] at h; exact raise_le u0 v0 m m' d1 e1 ((ih _ (t2_lt v0) _).1 mu b2 h)
          · rw [← eu] at h
            obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) _).2.1 mu b3 h
            have a4 := (parts (mv_ne 0 0 (t2 u) (t3 u))).2.2.2
            rw [t3_mv] at a4
            exact fin (cC_trans a4 (cC_trans (one_mono k) (one_le_sum s0 ((mls_iff.mp b3).resolve_left s0).1)))
          · exact fin ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h)
        · rw [← eu] at h2; exact raise_le u0 v0 m m' d1 e1 ((ih _ (t2_lt v0) _).1 mu b2 h2)
      · rcases Qk_2 u0 m with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e] at h; have := kkh h; rw [← e] at this; exact comp this
        · rw [e] at h; have := kgh h; rw [← e] at this; exact comp this
    · -- the new case: v is at stage 2, with any q at most ℓ
      have S {w : 𝔐.N} (hw : Ml w) (h : Exk (Qk w) (ff zz zz (Lk (t3 v)))) : cE w (mv 0 0 0 (t3 v)) ≠ .gt :=
        step0 ml_seed ml_seed b3 (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (t3_lt v0)) hw (by rw [Qk_seed]; exact h)
      have l : cE (mv 0 0 0 (t3 v)) v ≠ .gt := mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv]; exact seed_le _) (by rw [t3_mv, cC_refl]; simp)
      have into (h : Exk (Qk u) (ff zz zz (Lk (t3 v)))) : cE u v ≠ .gt := cE_le (S hu h) l
      rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
      · have e := Qk_0 u0 m
        rcases Qk_2 v0 m' with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e, e'] at h
        · have := kfk h; rw [← e] at this; exact into this
        · have := kfg h; rw [← e] at this; exact into this
      · have e := Qk_1 u0 m
        rcases Qk_2 v0 m' with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e, e'] at h
        · have := khk h; rw [← e] at this; exact into this
        · have := khg h; rw [← e] at this; exact into this
      · have fin (c : cE (t2 u) (t2 v) ≠ .gt) (h : Exk (ff zz zz (Lk (t3 u))) (ff zz zz (Lk (t3 v)))) : cE u v ≠ .gt := by
          have k := S (w := mv 0 0 0 (t3 u)) (ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, a3⟩) (by rw [Qk_mv0, Qk_seed]; exact h)
          have g : cE (mv 0 0 0 (t3 u)) (mv 0 0 0 (t3 v)) = cC (t3 u) (t3 v) := cE_gE _ _
          rw [g] at k
          exact mv_mono u0 v0 (by rw [m, m']) (by rw [d1]; exact seed_le _) c k
        rcases Qk_2 u0 m with ⟨c, e⟩ | ⟨-, e⟩ <;> rcases Qk_2 v0 m' with ⟨c', e'⟩ | ⟨c', e'⟩ <;> rw [e, e'] at h
        · rcases kkk h with h | ⟨h1, h2⟩
          · rw [← e] at h; exact into h
          · exact fin (lab_refl ⟨a2, c⟩ ⟨b2, c'⟩ h1) h2
        · have := kkg h; rw [← e] at this; exact into this
        · have := kgk h; rw [← e] at this; exact into this
        · rcases kgg h with h | h
          · rw [← e] at h; exact into h
          · exact fin (cE_le d2 (by rw [cE_swap]; revert c'; cases cE (t2 v) ell <;> simp)) h
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, Lk_nil] at h; exact absurd h Qk_cc
    refine ⟨v0, ?_⟩
    obtain ⟨o, -, g1, b1, b2⟩ := (mls_iff.mp hv).resolve_left v0
    rw [Lk_ne v0] at h
    have K : Exk (Qk u) (Qk (ato v)) ∨ Exk (Qk u) (Lk (tl v)) := by
      have drop (h : Exk (Qk u) (Qk (ato v)) ∨ Exk (Qk u) cc ∨ Exk (Qk u) (Lk (tl v))) : Exk (Qk u) (Qk (ato v)) ∨ Exk (Qk u) (Lk (tl v)) := h.imp_right fun h => h.resolve_left Qk_cc
      by_cases u0 : u = 0
      · rw [u0, Qk_seed] at h drop ⊢; exact drop (kgf h)
      obtain ⟨-, m | ⟨m, -⟩ | ⟨m, -⟩, -⟩ := (ml_iff.mp hu).resolve_left u0
      · rw [Qk_0 u0 m] at h drop ⊢
        rcases kff h with h | ⟨-, h, -⟩
        exacts [drop h, absurd h Qk_cc]
      · rw [Qk_1 u0 m] at h drop ⊢; exact drop (khf h)
      · rcases Qk_2 u0 m with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h drop ⊢
        exacts [drop (kkf h), drop (kgf h)]
    rcases K with k | k
    · exact (ih _ (ato_lt v0) u).1 hu b1 k
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) u).2.1 hu b2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((mls_iff.mp b2).resolve_left c0).1 o] at this
      exact cE_le k this
  · -- sum in expression
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Qk_seed] at h; exact absurd h (Lk_zz u0)
    obtain ⟨-, sh', b1, b2, b3⟩ := (ml_iff.mp hv).resolve_left v0
    have S := S0' v0 hv hu
    have e := Lk_ne u0
    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [Qk_0 v0 m'] at h; exact S h
    · rw [Qk_1 v0 m', e] at h; rw [e1, Qk_seed] at S
      have := kfh h; rw [← e] at this
      rcases this with h | h
      · exact cC_trans ((ih _ (t2_lt v0) u).2.2.1 hu b2 h) (one_mono (parts v0).2.1)
      · exact S h
    · have l : cE (mv 0 0 0 (t3 v)) v ≠ .gt := mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv]; exact seed_le _) (by rw [t3_mv, cC_refl]; simp)
      have into (h : Exk (Lk u) (ff zz zz (Lk (t3 v)))) : cC u (tm (v + 1) 0 0) ≠ .gt :=
        cC_trans (step0' ml_seed ml_seed b3 (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (t3_lt v0)) hu (by rw [Qk_seed]; exact h)) (one_mono l)
      rcases Qk_2 v0 m' with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e, e'] at h
      · have := kfk h; rw [← e] at this; exact into this
      · have := kfg h; rw [← e] at this; exact into this
  · -- sum in sum
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Lk_nil] at h; exact absurd h (Lk_cc u0)
    obtain ⟨o, d, -, a1, a2⟩ := (mls_iff.mp hu).resolve_left u0
    obtain ⟨o', d', -, b1, b2⟩ := (mls_iff.mp hv).resolve_left v0
    have x : xp u = 0 := by rw [d, xp_tm]
    have x' : xp v = 0 := by rw [d', xp_tm]
    have e := Lk_ne u0
    rw [e, Lk_ne v0] at h
    rcases kff h with (h | h | h) | ⟨h1, -, h3⟩
    · rw [← e] at h; exact cC_trans ((ih _ (ato_lt v0) u).2.2.1 hu b1 h) (one_le_sum v0 o')
    · exact absurd h nk_cc
    · rw [← e] at h; exact cC_trans ((ih _ (tl_lt v0) u).2.2.2 hu b2 h) (by rw [tl_lt_self (mls_go hv) v0]; simp)
    · rw [cC_ne u0 v0, ST_eq, cA_ne o o', x, x', cN_refl]
      exact sel_ne (sel_ne ((ih _ (ato_lt v0) _).1 a1 b1 h1) fun _ => by simp) fun _ => (ih _ (tl_lt v0) _).2.2.2 a2 b2 h3
theorem rq_all (v u : 𝔐.N) : Rq v u := strong2 (R := fun v u => Rq v u) sig_rq (fun _ ih u => rq_step ih u) v u
/-- **If the term of u is embedded in the term of v, with exchange allowed in h, then u ≤ v.** -/
theorem Qk_refl (hu : Ml u) (hv : Ml v) (h : Exk (Qk u) (Qk v)) : cE u v ≠ .gt := (rq_all v u).1 hu hv h

/-! ### The values are terms over c, g, h, f and the κ_b -/

theorem fk_zz : Fk (zz : 𝔐.N) := fk_iff.mpr (.inr (.inl ⟨_, rfl, fk_iff.mpr (.inl rfl)⟩))
theorem fk_ff (h : Fk x) (k : Fk y) (l : Fk z) : Fk (ff x y z) := fk_iff.mpr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl, h, k, l⟩))))
theorem fk_Qk' (u : 𝔐.N) : Fk (Qk u) ∧ Fk (Lk u) := by
  refine strong1 (R := fun u => Fk (Qk u) ∧ Fk (Lk u)) (by rdd [sig_fk.ap1, fn_Qk.app1, fn_Lk.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, Qk_seed, Lk_nil]; exact ⟨fk_zz, fk_iff.mpr (.inl rfl)⟩
  have a1 := (ih _ (t1_lt u0)).1; have a2 := (ih _ (t2_lt u0)).1; have a3 := (ih _ (t3_lt u0)).2
  refine ⟨?_, by rw [Lk_ne u0]; exact fk_ff (ih _ (ato_lt u0)).1 (fk_iff.mpr (.inl rfl)) (ih _ (tl_lt u0)).2⟩
  have w := fk_ff fk_zz fk_zz a3
  rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1]
  split_ifs
  · exact fk_ff a1 a2 a3
  · exact fk_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, a2, fk_ff fk_zz a2 a3⟩)))
  · exact fk_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, rfl, fb_lab _, w⟩))))
  · exact fk_iff.mpr (.inr (.inl ⟨_, rfl, w⟩))

/-- **If each sequence of canonical codes has a good pair under covering, then no sequence in M_ℓ descends**, in every model of RCA₀. -/
theorem ml_of_covc (w : GoodPairs {U : 𝔐.N | Cod U} Cov) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  Cml.ml_of_good fn_Qk (fun u _ => (fk_Qk' u).1) (fun _ _ hu hv h => Qk_refl hu hv h) (covc_good_fkk w)

end LogicUnity.CrossRepo.WeakBase.NxE.Clo
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.ml_of_covc

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn
set_option autoImplicit false
/-- **RCA₀ derives: the covering of the canonical codes implies that no sequence in M_ℓ descends.** -/
theorem covc_ml : Prv RCA (covcSent ⟹ mlSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  exact sat_imp.mpr fun c => (tru_mlSent 𝔐).mpr (NxE.Clo.ml_of_covc ((tru_covcSent 𝔐).mp c))
/-- The same from `ntSent`: Kruskal's theorem for the terms over c, g, h, k, f in which the second place of k contains neither g nor f. -/
theorem nt_ml : Prv RCA (ntSent ⟹ mlSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  have h := prv_iff.{0}.mp nt_covc_prv 𝔐 M
  have k := prv_iff.{0}.mp covc_ml 𝔐 M
  exact sat_imp.mpr fun c => sat_imp.mp k (sat_imp.mp h c)
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.covc_ml
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_ml

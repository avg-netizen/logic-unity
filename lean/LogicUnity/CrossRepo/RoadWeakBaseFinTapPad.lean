import LogicUnity.CrossRepo.RoadWeakBaseFinTapMap

/-!
# WEAK BASE, the finite form of covering for recognized tapes: any terms in `Nt` with at most 2^(k^(i+1)) rows

* **`pad_slow`**: `Fnl.Flm` gives for each k a number n such that each function of the model with n values in `Nt`, the tape of the value number i with at most 2^(k^(i+1)) rows, has a value that is embedded in a later one. The proof is that of `fou_of_flm`; made from it by a script (`finite-tapes-h/scratch/slow.py`).
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh ff Nt nt_ff nt_hh G_leg Y_refl)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.WoK (gi)

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {t : 𝔐.N}
theorem pad_nt (h : Nt t) (P Q R : 𝔐.N) : Nt (pad t P Q R) := nt_ff.mpr ⟨h, Uni.fo_nt (gi_fo _), nt_hh.mpr ⟨Uni.fo_nt (gi_fo _), Uni.fo_nt (gi_fo _)⟩⟩
/-- **Slowing down, for tapes.** -/
theorem pad_slow (w : Fnl.Flm 𝔐) (k : 𝔐.N) : ∃ n0 : 𝔐.N, ∀ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) → (∀ i, i < n0 → Nt (T i) ∧ leng (RR 0 (Ktc.G (T i))) ≤ Fnl.hh k i) →
    ∃ i j, i < j ∧ j < n0 ∧ Emb (T i) (T j) := by
  obtain ⟨K1, I, P, Q, hI, hP, hQ, cl⟩ := Gts.Fns.clock (k + (1 + 1))
  obtain ⟨S, R, hS, hR, bt⟩ := Ftm.beat (11 : 𝔐.N)
  obtain ⟨n, hn⟩ := w (12 * K1 + 368)
  refine ⟨12 * K1 + 368 + n, fun T hT0 hs => ?_⟩
  by_contra bad
  push Not at bad
  have IK i : I i ≤ K1 + i := (le_add_self.trans (Fnl.lin_le k (I i))).trans ((Fnl.hh_mono le_rfl _).trans ((le_self_add.trans le_self_add).trans (cl i).1))
  have St t : S t ≤ t := (le_wit (S t * 11) (by ring) : S t ≤ S t * (11 + 1)).trans (bt t).1
  have lt {t : 𝔐.N} (l : t < n) : I (S t) < 12 * K1 + 368 + n :=
    (IK _).trans_lt (add_lt_add_of_le_of_lt (le_wit (11 * K1 + 368) (by ring)) ((St t).trans_lt l))
  -- the padded terms
  let u (t : 𝔐.N) : 𝔐.N := pad (T (I (S t))) (P (S t)) (Q (S t)) (R t)
  have hu : Fn fun v : Fin 1 → 𝔐.N => u (v 0) := by simp only [u]; rdd [fn_pad.app4, hT0.app1, hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1]
  have fo {t : 𝔐.N} (l : t < n) : Nt (u t) := pad_nt (hs _ (lt l)).1 _ _ _
  have hT : Fn fun v : Fin 1 → 𝔐.N => app stm (RR 0 (Ktc.G (u (v 0)))) := by rdd [fn_app.app2, fn_RR.app2, Ktc.fn_G.app1, hu.app1]
  have L {t : 𝔐.N} (k : Nt t) : Ls (app stm (RR 0 (Ktc.G t))) := Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (G_leg k) 0).1.1
  have Rw {t : 𝔐.N} (k : Nt t) := Urd.prs_rows (G_leg k)
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun t => app stm (RR 0 (Ktc.G (u t)))) hT n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n fun t => app stm (RR 0 (Ktc.G (u t)))) fun t l => by
    rw [val t l]
    refine ⟨L (fo l), (Rw (fo l)).1, ?_⟩
    obtain ⟨f1, f2⟩ := hs _ (lt l)
    have r1 : leng (RR 0 (Ktc.G (T (I (S t))))) ≤ Fnl.hh (k + (1 + 1)) (I (S t)) := f2.trans (Fnl.hh_mono le_self_add _)
    have c1 := (cl (S t)).1
    obtain ⟨b1, b2, -⟩ := bt t
    have st : leng (stm : 𝔐.N) = 3 := by rw [Urd.ls_stm.2, Feq.nu3]
    rw [Skl.leng_app, st]
    simp only [u]
    rw [pad_rows]
    generalize leng (RR 0 (Ktc.G (T (I (S t))))) = r at *
    generalize Fnl.hh (k + (1 + 1)) (I (S t)) = g at *
    calc 3 + (3 * r + 24 * P (S t) + 12 * Q (S t) + 12 * R t + 233) ≤ 3 + (3 * g + 24 * P (S t) + 12 * Q (S t) + 12 * 11 + 233) :=
          add_le_add_right (add_le_add_left (add_le_add (add_le_add_left (add_le_add_left (mul_le _ _ _ _ le_rfl r1) _) _) (mul_le _ _ _ _ le_rfl b2)) _) _
      _ ≤ 12 * (g + (1 + 1) * P (S t) + Q (S t)) + 368 := le_wit (9 * g) (by ring)
      _ ≤ 12 * (K1 + S t) + 368 := add_le_add_left (mul_le _ _ _ _ le_rfl c1) _
      _ = 12 * K1 + 368 + S t * (11 + 1) := by ring
      _ ≤ _ := add_le_add_right b1 _
  rw [val i (l.trans l'), val j l'] at cv
  have hi := fo (l.trans l')
  have hj := fo l'
  have e := Y_refl hi hj ((Rco.cov_rows (G_leg hi) (G_leg hj) (Rw hi).2.symm (Rw hj).2.symm (L hi) (L hj) (Rw hi).1 (Rw hj).1).mp cv)
  -- the numbers go on lexicographically
  have o1 : ∀ t, I (S (t + 1)) = I (S t) + 1 ∨ (I (S (t + 1)) = I (S t) ∧ (P (S (t + 1)) < P (S t) ∨ (P (S (t + 1)) = P (S t) ∧ (Q (S (t + 1)) < Q (S t) ∨ (Q (S (t + 1)) = Q (S t) ∧ R (t + 1) < R t))))) := fun t => by
    rcases (bt t).2.2 with h | ⟨h, h'⟩
    · rw [h]
      rcases (cl (S t)).2 with h | ⟨h, k⟩ | ⟨h, k, m⟩
      exacts [.inl h, .inr ⟨h, .inl k⟩, .inr ⟨h, .inr ⟨k, .inl m⟩⟩]
    · rw [h]; exact .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, h'⟩⟩⟩
  have o : i < j → I (S i) < I (S j) ∨ (I (S j) = I (S i) ∧ (P (S j) < P (S i) ∨ (P (S j) = P (S i) ∧ (Q (S j) < Q (S i) ∨ (Q (S j) = Q (S i) ∧ R j < R i))))) := by
    refine strong1 (R := fun j => i < j → I (S i) < I (S j) ∨ (I (S j) = I (S i) ∧ (P (S j) < P (S i) ∨ (P (S j) = P (S i) ∧ (Q (S j) < Q (S i) ∨ (Q (S j) = Q (S i) ∧ R j < R i))))))
      (by rdd [hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1]) (fun j ih h => ?_) j
    obtain ⟨t, rfl⟩ := (zero_or_succ j).resolve_left (_root_.zero_le.trans_lt h).ne'
    rcases ((lt_succ_le _ _).mp h).lt_or_eq with h' | rfl
    · have a := ih t (lt_succ_self t) h'
      rcases o1 t with q | ⟨q, q'⟩
      · left; rw [q]
        rcases a with a | ⟨a, -⟩
        · exact a.trans (lt_succ_self _)
        · rw [a]; exact lt_succ_self _
      · rw [q]
        rcases a with a | ⟨a, a'⟩
        · exact .inl a
        refine .inr ⟨a, ?_⟩
        rcases q' with q | ⟨q, q'⟩ <;> rcases a' with a | ⟨a, a'⟩
        · exact .inl (q.trans a)
        · exact .inl (q.trans_eq a)
        · rw [q]; exact .inl a
        rw [q]
        refine .inr ⟨a, ?_⟩
        rcases q' with q | ⟨q, q'⟩ <;> rcases a' with a | ⟨a, a'⟩
        · exact .inl (q.trans a)
        · exact .inl (q.trans_eq a)
        · rw [q]; exact .inl a
        · rw [q]; exact .inr ⟨a, q'.trans a'⟩
    · rcases o1 i with q | q
      · rw [q]; exact .inl (lt_succ_self _)
      · exact .inr q
  obtain ⟨e1, e2⟩ := pad_emb e
  rcases o l with h | ⟨h, h'⟩
  · exact bad _ _ h (lt l') e1
  · obtain ⟨p1, p2, p3⟩ := e2 (by rw [h])
    rcases h' with h | ⟨-, h | ⟨-, h⟩⟩
    exacts [absurd p1 (not_le_of_gt h), absurd p2 (not_le_of_gt h), absurd p3 (not_le_of_gt h)]
end

#print axioms pad_slow
end LogicUnity.CrossRepo.WeakBase.FinTap

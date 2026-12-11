import LogicUnity.Lanes.OpusA3.UpperBlock

/-! A protected epsilon gap allows the original block-copy proof to run above the
first Veblen band. A base reach to the far end protects every lower row-one edge.
The interval has no other epsilon, so any remaining fixed source cannot cross a
principal boundary strictly above itself. -/
namespace LogicUnity.Lanes.OpusA3

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

private theorem protected_row_trans (hR : presents allowed true R) (h1 : allowed 1)
    {a b c : Ord} (hab : R 1 a b) (hbc : R 1 b c) : R 1 a c := by
  rw [hR.2 1 one_pos h1] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, fun blocks hlen n p hs v hv =>
    (hab.2 blocks hlen n p hs v hv).trans
      (hbc.2 blocks hlen n p hs v (fun i hi => (hv i hi).trans_le hab.1))⟩

private theorem protected_bmap_row_iff (hR : presents allowed true R) (h1 : allowed 1) {g B a Q D : Ord}
    (hQa : Q < a) (hDQ : D ≤ Q) (hP : IsPrincipal (· + ·) a) (hQ : IsPrincipal (· + ·) Q)
    (hg : 0 < g) (hgQ : g < Q) (haB : a ≤ B) (hspan : R 1 g (B + g))
    (hgap : ∀ x, g < x → x < B → ω ^ x ≠ x) (hDg : D ≤ g)
    (hA : ∀ δ < D, R 1 a (a + δ)) (hB : ∀ δ < D, R 1 Q (Q + δ))
    {x y : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    R 1 x y ↔ R 1 (bmap a Q x) (bmap a Q y) := by
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩ <;>
    rcases bdom_cases hQa hy with ⟨hy, ey⟩ | ⟨ε, hε, rfl, ey⟩ <;> rewrite [ex, ey]
  · exact Iff.rfl
  · have hca : Q + ε ≤ a + ε := add_le_add hQa.le le_rfl
    refine ⟨fun h => row1_mono hR h1 h (hx.le.trans le_self_add) hca, ?_⟩
    intro hr
    by_cases hxg : x ≤ g
    · have hxrg := row1_mono hR h1 hr hxg (hgQ.le.trans le_self_add)
      exact row1_mono hR h1 (protected_row_trans hR h1 hxrg hspan)
        ((hx.trans hQa).le.trans le_self_add) (add_le_add haB (hε.le.trans hDg))
    · have dx : x + x < Q := hQ hx hx
      have hxR := row1_mono hR h1 hr le_self_add (dx.le.trans le_self_add)
      exact (hgap x (lt_of_not_ge hxg) ((hx.trans hQa).trans_le haB)
        (omega0_opow_eq_of_reach_double hR h1 (hg.trans (lt_of_not_ge hxg)) hxR)).elim
  · constructor
    · intro h; exact absurd ((row_le hR one_pos h1 h).trans_lt (hy.trans hQa)) (not_lt.2 le_self_add)
    · intro h; exact absurd ((row_le hR one_pos h1 h).trans_lt hy) (not_lt.2 le_self_add)
  · have hδQ : δ < Q := hδ.trans_le hDQ
    rcases eq_or_ne δ 0 with rfl | hδ0
    · simp only [add_zero]
      exact ⟨fun _ => hB ε hε, fun _ => hA ε hε⟩
    · have hδ0' : 0 < δ := pos_iff_ne_zero.2 hδ0
      rcases lt_trichotomy δ ε with hlt | rfl | hgt
      · constructor
        · intro h
          exact (not_reach_block hR h1 hP hδ0' (hδQ.trans hQa)
            ((add_lt_add_iff_left a).2 hlt) h).elim
        · intro h
          exact (not_reach_block hR h1 hQ hδ0' hδQ ((add_lt_add_iff_left Q).2 hlt) h).elim
      · exact ⟨fun _ => row_refl hR one_pos h1 _, fun _ => row_refl hR one_pos h1 _⟩
      · constructor
        · intro h
          exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left a).2 hgt))
        · intro h
          exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left Q).2 hgt))

/-- Short reach at a principal source in an epsilon-free interval protected
by one long edge out of its lower endpoint. Only rows zero and one may occur. -/
theorem protected_reach_block (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {g B : Ord}
    (hg : 0 < g) (hspan : R 1 g (B + g))
    (hgap : ∀ x, g < x → x < B → ω ^ x ≠ x) (γ : Ord) :
    ∀ β : Ord, γ ≤ g → ω ^ γ ∣ β → β ≠ 0 → g < ω ^ β → ω ^ β ≤ B →
      R 1 (ω ^ β) (ω ^ β + γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ IH =>
  intro β hγg hdiv hβ0 hga haB
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simpa using row_refl hR one_pos h1 (ω ^ β)
  have hγ : 0 < γ := pos_iff_ne_zero.2 hγ0
  have h1γ : ω ∣ ω ^ γ := by simpa using opow_dvd_opow ω (Order.one_le_iff_pos.2 hγ)
  have hωβ : ω ∣ β := h1γ.trans hdiv
  have hβ : IsSuccLimit β := isSuccLimit_iff_of_orderBot.2
    ⟨hβ0, isSuccPrelimit_iff_omega0_dvd.2 hωβ⟩
  have hP := isPrincipal_add_omega0_opow β
  rw [hR.2 1 one_pos h1]
  refine ⟨le_self_add, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans_le le_self_add, hn⟩
    · rintro ⟨t, ht, hn⟩
      have hs' : p.inScope (k + n) := by simpa using hs
      have hwlt : ∀ i < k + n, env k t v i < ω ^ β + γ := by
        intro i hi
        unfold env
        split_ifs with h
        · exact ht _
        · exact (hv _ (by omega)).trans_le le_self_add
      obtain ⟨η, hη, d, hd, hM⟩ := exists_data hβ hγ (env k t v) (k + n)
      obtain ⟨ηg, hηg, hgeta⟩ :=
        (lt_opow_of_isSuccLimit omega0_ne_zero hβ).1 hga
      let η' := max η ηg
      have hη' : η' < β := max_lt hη hηg
      have hηle : η ≤ η' := le_max_left _ _
      have hηgle : ηg ≤ η' := le_max_right _ _
      have hDg : d + 1 ≤ g := (Order.add_one_le_of_lt hd).trans hγg
      have hdiv1 : ω ^ (d + 1) ∣ β :=
        (opow_dvd_opow ω (Order.add_one_le_of_lt hd)).trans hdiv
      obtain ⟨β', hβ'1, hβ'2, hβ'3⟩ := exists_mid (max_lt hη' (hd.trans_le
        ((right_le_opow γ one_lt_omega0).trans (Ordinal.le_of_dvd hβ0 hdiv)))) hdiv1
      have hβ'0 : β' ≠ 0 := fun h0 => not_lt_zero (h0 ▸ hβ'1)
      have hQa : ω ^ β' < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 hβ'2
      have hgQ : g < ω ^ β' := hgeta.trans_le
        (opow_le_opow_right omega0_pos (hηgle.trans ((le_max_left _ _).trans hβ'1.le)))
      have hQ := isPrincipal_add_omega0_opow β'
      have hQ0 : (0 : Ord) < ω ^ β' := opow_pos _ omega0_pos
      have hdβ' : d < β' := (le_max_right _ _).trans_lt hβ'1
      have hDQ : d + 1 ≤ ω ^ β' :=
        Order.add_one_le_of_lt (hdβ'.trans_le (right_le_opow β' one_lt_omega0))
      -- reach of `a` and of `Q` up to `d`
      have hA : ∀ δ < d + 1, R 1 (ω ^ β) (ω ^ β + δ) := by
        intro δ hδ
        have hr := IH d hd β (hd.le.trans hγg) ((opow_dvd_opow ω hd.le).trans hdiv) hβ0 hga haB
        exact row1_mono hR h1 hr le_self_add
          ((add_le_add_iff_left _).2 (Order.lt_add_one_iff.1 hδ))
      have hB : ∀ δ < d + 1, R 1 (ω ^ β') (ω ^ β' + δ) := by
        intro δ hδ
        have hr := IH d hd β' (hd.le.trans hγg) hβ'3 hβ'0 hgQ (hQa.le.trans haB)
        exact row1_mono hR h1 hr le_self_add
          ((add_le_add_iff_left _).2 (Order.lt_add_one_iff.1 hδ))
      have hdom : ∀ i < k + n, BDom (ω ^ β) (ω ^ β') (d + 1) (env k t v i) := by
        intro i hi
        obtain ⟨h1', h2'⟩ := hM i hi (hwlt i hi)
        by_cases hw : env k t v i < ω ^ β
        · exact Or.inl ((h1' hw).trans_le
            (opow_le_opow_right omega0_pos (hηle.trans ((le_max_left _ _).trans hβ'1.le))))
        · have hle := not_lt.1 hw
          exact Or.inr ⟨env k t v i - ω ^ β, Order.lt_add_one_iff.2 (h2' hle),
            (Ordinal.add_sub_cancel_of_le hle).symm⟩
      set w' := env k (fun j => bmap (ω ^ β) (ω ^ β') (t j)) v with hw'def
      have hw' : ∀ i < k + n, w' i = bmap (ω ^ β) (ω ^ β') (env k t v i) := by
        intro i hi
        rw [hw'def]
        unfold env
        split_ifs with h
        · rfl
        · have hvi := hv (i - k) (by omega)
          simp only [bmap, if_neg (not_le.2 hvi)]
      refine ⟨fun j => bmap (ω ^ β) (ω ^ β') (t j), fun j => ?_, fun hp => hn ?_⟩
      · have := bmap_lt hQa hDQ hP (hdom j (by omega))
        simpa [env] using this
      · refine (eval_transfer (w := env k t v) (w' := w') (fun k' i j hi hj => ?_)
          (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i j l hi hj hl => ?_) p hs').2 hp
        · rw [hw' i hi, hw' j hj]
          refine and_congr_right fun hk' => ?_
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hal k' hk') with rfl | rfl
          · rw [hR.1, hR.1]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
          · exact protected_bmap_row_iff hR h1 hQa hDQ hP hQ hg hgQ haB hspan hgap hDg hA hB
              (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_eq_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj, hw' l hl]
          exact bmap_add_iff hQa hDQ hP hQ hQ0 (hdom i hi) (hdom j hj) (hdom l hl)
  | _ :: _ :: _, h => simp at h

end LogicUnity.Lanes.OpusA3

#print axioms LogicUnity.Lanes.OpusA3.protected_reach_block

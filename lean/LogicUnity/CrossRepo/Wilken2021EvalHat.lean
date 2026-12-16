import LogicUnity.CrossRepo.Wilken2021EvalSk
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {t a b : TSOrd}

private theorem innerMult (ha : IsEps a) (hb : IsTheta0 (baseΩ a) b) {i : ℕ}
    (hi : 0 < i) (hl : i < locLen (baseΩ a) b) :
    IsMultPrincipal (loc (baseΩ a) b i) := by
  have L := baseLadder (show IsE1 a from .inr ha)
  have lt := lvl_loc_lt L hb hi hl
  have he := (eps_of_argD_ne_zero L (loc_isTheta0 L hb hi) (ne_of_gt (lt_of_le_of_lt zero_le lt))).1
  have p := isPrincipal_mul_omega0_opow_opow (loc (baseΩ a) b i)
  rw [he,he] at p
  exact ⟨p, one_lt_of_eps he⟩

theorem tsHead_single (ha : IsEps a) (hb : IsMultPrincipal b) (ab : a < b) (hi : b < infOp a) :
    ∃ x r, tsBase a b = x :: r ∧ IsMultPrincipal x ∧ a < x ∧ x ≤ b ∧ tsBase a x = [x] := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have hp : IsAddPrincipal b := by
      refine ⟨isPrincipal_add_of_isPrincipal_mul hb.1 (ne_of_gt ?_), hb.2.ne_bot⟩
      simpa [one_add_one_eq_two] using (Order.succ_le_of_lt (one_lt_of_eps ha)).trans_lt ab
    have he : IsE1 a := .inr ha
    have hθ := evalTheta he hp ab.le hi
    have L := baseLadder he
    have eq {y : TSOrd} (hy : IsMultPrincipal y) (ay : a < y) (hi' : y < infOp a) :
        tsBase a y = tsMult a y := by
      rw [tsBase, max_eq_left (one_lt_of_eps ha).le, tsAt.eq_def, if_neg hi'.ne, if_pos ⟨hy,ay⟩]
    rw [eq hb ab hi, tsMult.eq_def]
    dsimp only
    split
    · next h =>
        have hidx : tsIndex a b < locLen (baseΩ a) b ∧
            b ≤ muBase a (loc (baseΩ a) b (tsIndex a b)) := by
          unfold tsIndex at *
          exact (Nat.findGreatest_spec (P := fun i => i = 0 ∨ i < locLen (baseΩ a) b ∧
            b ≤ muBase a (loc (baseΩ a) b i)) (Nat.zero_le _) (.inl rfl)).resolve_left h.1
        have pos := Nat.pos_of_ne_zero h.1
        have hm := innerMult ha hθ pos hidx.1
        have al := loc_strictMono L hθ pos hidx.1.le
        rw [loc_zero, baseΩ_zero] at al
        obtain ⟨x,r,e,m,l,u,s⟩ := ih _ h.2 hm al (h.2.trans hi)
        rw [← eq hm al (h.2.trans hi),e]
        exact ⟨x,r ++ [b],rfl,m,l,u.trans h.2.le,s⟩
    · next h =>
        refine ⟨b,[],rfl,hb,ab,le_rfl,?_⟩
        rw [eq hb ab hi, tsMult.eq_def]
        exact dif_neg h

theorem lemma_3_32_head (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t)
    (hb : IsMultPrincipal b) (ab : a < b) (bh : b < hatOp t a) :
    ∃ x r, tsBase a b = x :: r ∧ x ≤ muBase t a ∧ mts t a x = [a,x] := by
  obtain ⟨x,r,e,m,l,u,s⟩ := tsHead_single ha hb ab (bh.trans_le (hatOp_spec ht ha lo hi).2)
  exact ⟨x,r,e,hatOp_boundary ht ha lo hi m l s (u.trans_lt bh)⟩

theorem lemma_3_32_single (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t)
    (hb : IsMultPrincipal b) (ab : a < b) (s : tsBase a b = [b]) :
    b < hatOp t a ↔ b ≤ muBase t a := by
  exact ⟨fun h => (hatOp_boundary ht ha lo hi hb ab s h).1,
    fun h => h.trans_lt (hatOp_spec ht ha lo hi).1.2.2.2⟩

#print axioms tsHead_single
#print axioms lemma_3_32_head
#print axioms lemma_3_32_single
end
end LogicUnity.CrossRepo.Wilken2021

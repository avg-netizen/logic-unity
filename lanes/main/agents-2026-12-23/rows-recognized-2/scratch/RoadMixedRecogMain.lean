import RoadMixedRecogRun

/-!
# Recognized Mixed tapes, part 12: F* is read from the rows of the tape

`ok_cr`, `run_lab`: the labels that the reader computes are the described ones. `fin_rw`: stage two gives the forest `ct p j`. **`readS_tp`**: for each legal source p, `readS (tp p)` are the rows of its
forest F*. So F* depends only on the rows (`fr_rows`), and on recognized tapes `readS U = kept U` (`readS_eq`): the relation ⊑* of
`RoadMixedRecogTape` is there a relation of the lists `readS` (`RSCov`, `rscov_iff`). With this, Theorem A (`rs_not_less`), Theorem B (`rscov_wqo`) and the program (`rscovB_iff`) are stated on the rows alone.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA.Raw (Pat Row)
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.MixedRows (read Lab Shp Ent Tr shl ab pk pd pd_len pk_len Ld sg Bd Fit Fe Oks ld_app Oks.app Oks.one ok_mk sg_of bd_of ok_pd pd_get pd_one shp fe nam look lab isKid nxt kid_nxt any_fe ld_getD)
open LogicUnity.CrossRepo.BOPath.Above.Product (stem)

/-! ### The labels -/

section
variable {G : ℕ → Tr}
/-- What is to be shown for a content. -/
def Lk' (G : ℕ → Tr) (A : ℕ → ℕ → List Tr) (na : ℕ) : Prop := ∀ c n, 4 ≤ n → c < n → Bd G c → sg G n = .n → Ld G (n+1) (A c n) → Oks G (n+1) na
section
variable {A B : ℕ → ℕ → List Tr} {na nb : ℕ} (hA : Cn A na) (hB : Cn B nb) (ha : Lk' G A na) (hb : Lk' G B nb)
include hA hB ha hb
omit hB in
theorem ok_pkR {c m j : ℕ} (hm : 4 ≤ m) (hc : Bd G c) (sm : sg G m = .a) (L : Ld G (m+1) (pk A B na c m j)) : Oks G (m+1) (7+6*j+na+nb) := by
  simp only [pk, ld_app, pd_len, Ld, List.length_append, List.length_cons, hA.len] at L
  obtain ⟨⟨L₁, ea, L₂⟩, eb, L₃⟩ := L
  have L₂ : Ld G (m+6+6*j+1) (A (m+4+6*j) (m+6+6*j)) := by convert L₂ using 1; omega
  have L₃ : Ld G (m+7+6*j+na+1) (B (m+2+6*j) (m+7+6*j+na)) := by convert L₃ using 1; omega
  have ea : G (m+6+6*j) = (.nc, m+4+6*j, 0) := by rw [← ea]; congr 1; omega
  have eb : G (m+7+6*j+na) = (.nb, m+2+6*j, 0) := by rw [← eb]; congr 1; omega
  obtain ⟨gc, gb⟩ := pd_get L₁
  have o₁ := ok_pd hc sm j L₁
  have o₂ : MixedRows.Ok G (m+6+6*j) := ok_mk ea (by omega) (sg_of (by omega) gc) (by simp [Fe, shl]) (by simp)
  have o₃ := ha _ _ (by omega) (by omega) (bd_of (by omega) gc (by simp)) (sg_of (by omega) ea) L₂
  have o₄ : MixedRows.Ok G (m+7+6*j+na) := ok_mk eb (by omega) (sg_of (by omega) gb) (by simp [Fe, shl]) (by simp)
  have o₅ := hb _ _ (by omega) (by omega) (bd_of (by omega) gb (by simp)) (sg_of (by omega) eb) L₃
  intro x l l'
  rcases lt_or_ge x (m+6+6*j) with h | h
  · exact o₁ x l (by omega)
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact o₂
  rcases lt_or_ge x (m+7+6*j+na) with h' | h'
  · exact o₃ x h (by omega)
  rcases Nat.eq_or_lt_of_le h' with rfl | h'
  · exact o₄
  · exact o₅ x h' (by omega)
theorem ok_ev {d j : ℕ} {C : Fin d → ℕ → ℕ → List Tr} {s : Fin d → ℕ} (hC : ∀ i, Cn (C i) (s i)) (hc : ∀ i, Lk' G (C i) (s i)) (hd : ∀ i c n, ∃ T, C i c n = (.a, n, c) :: T)
    {c n o : ℕ} (hn : 4 ≤ n) (hcn : c < n) (bc : Bd G c) (sn : sg G n = .n) (ho : n < o) :
    ∀ (w xs : List ℕ), (∀ t, t < xs.length → (xs.take t).sum < xs.sum ∧ (sg G (o + (xs.take t).sum) = .n ∨ sg G (o + (xs.take t).sum) = .a)) → (∀ t (l : t < w.length), w[t] < d + xs.length + t) →
      Ld G (o + xs.sum) (er' A B na (wi j na nb) j d C s c n o xs w) → Oks G (o + xs.sum) (er' A B na (wi j na nb) j d C s c n o xs w).length
  | [], _, _, _, _ => fun a l l' => by simp [er'] at l'; omega
  | i :: w, xs, iv, lg, L => by
    have lg' : ∀ t (l : t < w.length), w[t] < d + (xs ++ [esz (wi j na nb) d s i]).length + t := fun t l => by
      have := lg (t+1) (by simpa using l); simp only [List.getElem_cons_succ] at this; simp; omega
    have pos : 0 < esz (wi j na nb) d s i := by unfold esz; split_ifs <;> omega
    have iv' : (sg G (o + xs.sum) = .n ∨ sg G (o + xs.sum) = .a) → ∀ t, t < (xs ++ [esz (wi j na nb) d s i]).length → ((xs ++ [esz (wi j na nb) d s i]).take t).sum < (xs ++ [esz (wi j na nb) d s i]).sum ∧
        (sg G (o + ((xs ++ [esz (wi j na nb) d s i]).take t).sum) = .n ∨ sg G (o + ((xs ++ [esz (wi j na nb) d s i]).take t).sum) = .a) := by
      intro h t l
      have l : t ≤ xs.length := by simp at l; omega
      rw [List.take_append_of_le_length l, List.sum_append, List.sum_singleton]
      rcases Nat.lt_or_eq_of_le l with l | rfl
      · have := iv t l; exact ⟨by omega, this.2⟩
      · rw [List.take_length]; exact ⟨by omega, h⟩
    rw [er', ld_app] at L
    rw [er', List.length_append]
    by_cases k : i < d
    · simp only [dif_pos k] at L ⊢
      generalize hq : o + xs.sum = q at L iv' ⊢
      have len : ((.k, n, c) :: pk A B na c q j ++ (.n, q, 0) :: C ⟨i, k⟩ q (q + wi j na nb) : List Tr).length = esz (wi j na nb) d s i := by
        rw [esz, dif_pos k]; simp [pk_len hA.len hB.len, (hC ⟨i, k⟩).len, wi]; omega
      rw [len] at L ⊢
      obtain ⟨L₀, L₄⟩ := L
      simp only [List.cons_append, Ld, ld_app, pk_len hA.len hB.len] at L₀
      obtain ⟨e, L₁, e', L₂⟩ := L₀
      have e' : G (q + wi j na nb) = (.n, q, 0) := by rw [← e']; congr 1; simp only [wi]; omega
      have L₂ : Ld G (q + wi j na nb + 1) (C ⟨i, k⟩ q (q + wi j na nb)) := by convert L₂ using 1; simp only [wi]; omega
      have sq : sg G q = .a := sg_of (by omega) e
      have o₀ : MixedRows.Ok G q := by
        refine ⟨by rw [e]; show n < q; omega, by rw [e]; exact sn, by rw [e]; simpa [Fe, shl] using bc, fun _ => ⟨?_, q + wi j na nb + 1, by omega, ?_⟩⟩
        · have L₁ := L₁
          rw [pk, List.append_assoc] at L₁
          rw [pd_one L₁]; rfl
        · obtain ⟨T, h⟩ := hd ⟨i, k⟩ q (q + wi j na nb)
          rw [h] at L₂; rw [L₂.1]
      have o₁ := ok_pkR hA ha hb (by omega) bc sq L₁
      have o₂ : MixedRows.Ok G (q + wi j na nb) := ok_mk e' (by simp only [wi]; omega) (.inr sq) (by simp [Fe, shl]) (by simp)
      have o₃ := hc ⟨i, k⟩ _ _ (by omega) (by simp only [wi]; omega) (bd_of (by omega) e (by simp)) (sg_of (by omega) e') L₂
      have qs : o + (xs ++ [esz (wi j na nb) d s i]).sum = q + esz (wi j na nb) d s i := by simp; omega
      have o₄ := ok_ev hC hc hd hn hcn bc sn ho w (xs ++ [esz (wi j na nb) d s i]) (iv' (.inr sq)) lg' (by rw [qs]; exact L₄)
      rw [qs] at o₄
      refine Oks.app ?_ o₄
      intro x l l'
      rw [esz, dif_pos k] at l'
      rcases Nat.eq_or_lt_of_le l with rfl | h
      · exact o₀
      rcases lt_or_ge x (q + wi j na nb) with h' | h'
      · exact o₁ x h (by simp only [wi] at h'; omega)
      rcases Nat.eq_or_lt_of_le h' with rfl | h
      · exact o₂
      · exact o₃ x h (by omega)
    · simp only [dif_neg k] at L ⊢
      have one : esz (wi j na nb) d s i = 1 := dif_neg k
      have ht : i - d < xs.length := by have := lg 0 (by simp); simp only [List.getElem_cons_zero] at this; omega
      obtain ⟨a, b⟩ := iv _ ht
      obtain ⟨⟨e, _⟩, L₄⟩ := L
      have qs : o + (xs ++ [esz (wi j na nb) d s i]).sum = o + xs.sum + 1 := by rw [one]; simp; omega
      have o₄ := ok_ev hC hc hd hn hcn bc sn ho w (xs ++ [esz (wi j na nb) d s i]) (iv' (.inl (sg_of (by omega) e))) lg' (by rw [qs]; exact L₄)
      rw [qs] at o₄
      exact Oks.app (.one (ok_mk e (by omega) b (by simp [Fe, shl]) (by simp))) o₄
end
theorem cr_head : ∀ (p : Mixed) (j c n : ℕ), ∃ T, cr p j c n = (.a, n, c) :: T
  | .seed, _, _, _ => ⟨_, rfl⟩
  | .raise t, j, c, n => cr_head t (j+1) c n
  | .move a _ _ _ _, j, c, n => by obtain ⟨T, h⟩ := cr_head a j c n; exact ⟨_, by simp only [cr, h]; rfl⟩
theorem ok_cr : ∀ (p : Mixed) (j : ℕ), p.legal → Lk' G (cr p j) (sr p j)
  | .seed, _, _ => by
    intro c n hn hc bc sn L
    simp only [cr, Ld] at L
    obtain ⟨e₁, e₂, e₃, e₄, _⟩ := L
    have o₁ : MixedRows.Ok G (n+1) := ok_mk e₁ (by omega) sn (by simpa [Fe, shl] using bc) (by simp)
    have o₂ : MixedRows.Ok G (n+1+1) := ok_mk e₂ (by omega) trivial (by simpa [Fe, shl] using bc) (by simp)
    have o₃ : MixedRows.Ok G (n+1+1+1) := ok_mk e₃ (by omega) (sg_of (by omega) e₂) (by
      simp only [Fe, shl]; exact .inr ⟨by omega, .inr (by rw [e₂]; simp [shl])⟩) (by simp)
    have o₄ : MixedRows.Ok G (n+1+1+1+1) := ok_mk e₄ (by omega) (sg_of (by omega) e₂) (by simp [Fe, shl]) (by simp)
    exact (((Oks.one o₁).app (.one o₂)).app (.one o₃)).app (.one o₄)
  | .raise t, j, l => ok_cr t (j+1) l
  | .move a b d K w, j, l => by
    intro c n hn hc bc sn L
    obtain ⟨la, lb, lK, lw⟩ := (TapeText.legal_t d a b .seed K w).2.2.mp l
    have ha := ok_cr a j la
    have hb := ok_cr b j lb
    have ca := cn a j
    have cb := cn b j
    have hK := fun i => cn (K i) j
    have E := er_len ca cb hK (j := j) (c := c) (n := n) (o := n+1+sr a j+wi j (sr a j) (sr b j)) w []
    simp only [cr, ld_app, Ld, List.length_append, List.length_cons, ca.len, pk_len ca.len cb.len] at L
    obtain ⟨⟨L₁, e, L₂⟩, L₃⟩ := L
    have o₁ := ha c n hn hc bc sn L₁
    have o₂ : MixedRows.Ok G (n+1+sr a j) := ok_mk e (by omega) sn (by simpa [Fe, shl] using bc) (by simp)
    have o₃ := ok_pkR ca ha hb (by omega) bc (sg_of (by omega) e) L₂
    have o₄ := ok_ev ca cb ha hb hK (fun i => ok_cr (K i) j (lK i)) (fun i => cr_head (K i) j) (j := j) (o := n+1+sr a j+wi j (sr a j) (sr b j)) hn hc bc sn (by omega) w [] (by simp) (by simpa using lw)
      (by convert L₃ using 1; simp only [wi, List.sum_nil]; omega)
    rw [E, List.sum_nil, Nat.add_zero] at o₄
    intro x l l'
    simp only [sr] at l'
    rcases lt_or_ge x (n+1+sr a j) with h | h
    · exact o₁ x l h
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact o₂
    rcases lt_or_ge x (n+1+sr a j+wi j (sr a j) (sr b j)) with h' | h'
    · exact o₃ x h (by simp only [wi] at h'; omega)
    · exact o₄ x h' (by omega)
/-- With the right labels the reader is the machine on the described rows. The part on labels is as in `run_eq` of `RoadMixedRowsLabel`. -/
theorem run_lab {N : ℕ} (hN : ∀ p, N ≤ p → (G p).2.2 = 0) : ∀ (Z : Pat) (W : List Tr) (H : List Shp) (st : List Ent), MixedRows.abs (H.length+4) Z = W.map ab → Ld G (H.length+4) W →
    H.length + 4 + W.length = N → (∀ x, x < H.length + 4 → look H x = sg G x) → Oks G (H.length+4) W.length → runS H st Z = runT (H.length+4) st W
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _, _ => by simp [MixedRows.abs] at h
  | _ :: _, [], _, _, h, _, _, _, _ => by simp [MixedRows.abs] at h
  | r :: Z, (l, x, f) :: W, H, st, h, L, e, hH, O => by
    simp only [MixedRows.abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := h
    obtain ⟨L₁, L₂⟩ := L
    have o := O (H.length+4) le_rfl (by simp)
    have ox := o.lt
    have of := o.fit
    have ok := o.kid
    rw [L₁] at ox of ok
    have nx : nxt Z = true → shl (G (H.length+4+1)).1 = .n := by
      match Z, W, h₄, L₂ with
      | [], _, _, _ => intro c; cases c
      | q :: Z, [], h, _ => simp [MixedRows.abs] at h
      | q :: Z, w :: W, h, L => simp only [MixedRows.abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h; intro c; rw [L.1, ← h.1.1]; simpa [nxt] using c
    have nx' : W ≠ [] → shl (G (H.length+4+1)).1 = .n → nxt Z = true := by
      match Z, W, h₄, L₂ with
      | [], [], _, _ => intro c; exact (c rfl).elim
      | [], _ :: _, h, _ => simp [MixedRows.abs] at h
      | q :: Z, [], h, _ => simp [MixedRows.abs] at h
      | q :: Z, w :: W, h, L => simp only [MixedRows.abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h; intro _ c; rw [L.1, ← h.1.1] at c; simpa [nxt] using c
    have ht : look H x = sg G x := hH x ox
    have hl : lab (shp r) (look H (nam (H.length+4) r)) (isKid (H.length+4) r (look H (nam (H.length+4) r)) Z) = l := by
      rw [h₂, ht, kid_nxt, h₁]
      cases l <;> simp only [Fit] at of
      case n => rcases of with e | e <;> simp [e, shl, lab]
      case nc => simp [of, shl, lab]
      case nb => simp [of, shl, lab]
      case g => simp [of, shl, lab]
      case b => simp [shl, lab]
      case c => simp [shl, lab]
      case a =>
        have : ¬ (nxt Z = true ∧ Z.any (fun q => fe q = H.length+4) = true) := by
          rintro ⟨a, b⟩
          have a := nx a
          obtain ⟨p, c, d, e⟩ := (any_fe h₄ L₂).mp b
          have k := (O p (by omega) (by simp; omega)).fe
          rw [Fe, e] at k
          split at k
          · omega
          · rcases k with k | ⟨_, k | k⟩
            · omega
            · exact k (by rw [L₁])
            · exact k a
        have z : (nxt Z && Z.any (fun q => decide (fe q = H.length+4))) = false := by rw [Bool.eq_false_iff, Ne, Bool.and_eq_true]; exact this
        rw [of]
        simp only [shl, decide_true, Bool.true_and, z]; rfl
      case k =>
        obtain ⟨a, p, b, c⟩ := ok rfl
        have pN : p < N := by by_contra d; rw [hN p (by omega)] at c; omega
        simp only [List.length_cons] at e
        have w : W ≠ [] := by rintro rfl; simp at e; omega
        have a := nx' w a
        have b := (any_fe h₄ L₂).mpr ⟨p, by omega, by omega, c⟩
        rw [of, a, b]; rfl
    rw [runS, runT]
    simp only [hl]
    rw [h₂]
    congr 1
    have hs : sg G (H.length+4) = shl l := sg_of (by omega) L₁
    have := run_lab hN Z W (H ++ [shp r]) (stp (H.length+4) l x (st.dropWhile fun e => decide (x < e.pl))).2
      (by simpa [Nat.add_right_comm] using h₄) (by simpa [Nat.add_right_comm] using L₂) (by simp at e ⊢; omega) (by
        intro y hy
        simp only [List.length_append, List.length_singleton] at hy
        rcases Nat.lt_or_ge y (H.length+4) with c | c
        · rw [← hH y c, look, look]
          split
          · rfl
          · rw [List.getD_append _ _ _ _ (by omega)]
        · obtain rfl : y = H.length+4 := by omega
          rw [hs, look, if_neg (by omega), h₁]; simp) (by
        intro y c d
        simp only [List.length_append, List.length_singleton] at c d
        exact O y (by omega) (by simp; omega))
    rw [this]; simp [Nat.add_right_comm]
end
/-- **Stage one**: from the tape of a legal source the machine reads the forest `rw'`. -/
theorem runS_tp {p : Mixed} (l : p.legal) : runS [] [] ((tp p).drop 3) = fR 0 (pn .n (rw' p 0 4) .nil) := by
  have h : MixedRows.abs 4 ((tp p).drop 3) = ((.n, 3, 0) :: cr p 0 3 4 : List Tr).map ab := rows_cr p 0
  have T : runT 4 [] ((.n, 3, 0) :: cr p 0 3 4) = fR 0 (pn .n (rw' p 0 4) .nil) := by
    obtain ⟨X', _, k⟩ := run_cr p 0 l ⟨4, 0, 0⟩ 3 rfl [] [] [] (by simp)
    simp only [List.nil_append, List.append_nil] at k
    show [(0, Lab.n, 0, 0)] ++ runT 5 [⟨4, 0, 0⟩] (cr p 0 3 4) = _
    rw [k]; simp [runT, fR]
  rw [← T]
  generalize hW : ((.n, 3, 0) :: cr p 0 3 4 : List Tr) = W at h
  have L := ld_getD W (.n, 0, 0) W 0 rfl
  have L' : Ld (fun a => W.getD (a-4) (.n, 0, 0)) 4 ((.n, 3, 0) :: cr p 0 3 4) := by rw [hW]; exact L
  have o₁ : Oks (fun a => W.getD (a-4) (.n, 0, 0)) 4 1 := .one (ok_mk L'.1 (by omega) (.inl (by simp [sg])) (by simp [Fe, shl]) (by simp))
  have o₂ := ok_cr p 0 l 3 4 le_rfl (by omega) (.inl rfl) (sg_of (r := (.n, 3, 0)) le_rfl L'.1) L'.2
  refine run_lab (N := 4 + W.length) ?_ _ W [] [] h L (by simp) (by intro x hx; simp at hx; simp [look, sg, hx]) ?_
  · intro p hp
    simp [List.getD, List.getElem?_eq_none (show W.length ≤ p - 4 by omega)]
  · have : W.length = 1 + sr p 0 := by rw [← hW]; simp [(cn p 0).len]; omega
    rw [this]; exact o₁.app o₂

/-! ### Stage two -/

theorem cut_fR {d : ℕ} (r : RF) : ∀ X : Rs, (∀ x ∈ X, d < x.1) → (X ++ fR d r).takeWhile (fun r => decide (d < r.1)) = X ∧ (X ++ fR d r).dropWhile (fun r => decide (d < r.1)) = fR d r
  | [], _ => by cases r <;> simp [fR]
  | x :: X, h => by
    have := cut_fR r X fun y m => h y (List.mem_cons_of_mem _ m)
    have hx := h x List.mem_cons_self
    simp [hx, this.1, this.2]
theorem fR_mem : ∀ (F : RF) (d : ℕ), ∀ x ∈ fR d F, d ≤ x.1
  | .nil, _, _, h => by simp [fR] at h
  | .cons l a y k r, d, x, h => by
    simp only [fR, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := fR_mem k (d+1) x h; omega
    · exact fR_mem r d x h
theorem toR_fR : ∀ (F : RF) (n d : ℕ), (fR d F).length ≤ n → toR n d (fR d F) = F
  | .nil, n, d, _ => by cases n <;> rfl
  | .cons l a x k r, 0, d, h => by simp [fR] at h
  | .cons l a x k r, n+1, d, h => by
    obtain ⟨u, v⟩ := cut_fR (d := d) r (fR (d+1) k) fun x m => fR_mem k (d+1) x m
    simp only [fR, List.cons_append, List.length_cons, List.length_append] at h
    rw [fR, List.cons_append, toR, u, v, toR_fR k n (d+1) (by omega), toR_fR r n d (by omega)]
theorem fin_app : ∀ F G : RF, fin (F ++ G) = ((fin F).1 ++ (fin G).1, (fin F).2 ++ (fin G).2)
  | .nil, G => rfl
  | .cons l a x k r, G => by
    rw [RF.cons_app, fin, fin, fin_app r G]
    by_cases h : a = 0 <;> simp [h]
theorem asm_nil : asm [] = .nil := rfl
theorem fin_pn (l : Lab) (k r : RF) : fin (pn l k r) = (.cons l false ((fin k).1 ++ asm (fin k).2) (fin r).1, (fin r).2) := by rw [fin]; simp
theorem fin_pad : ∀ j, fin (padR j) = (pad j, [])
  | 0 => by simp [padR, pad, fin, asm_nil]
  | j+1 => by rw [padR, fin_app, fin_pad j]; simp [pad, fin, asm_nil]

section
variable {W j d : ℕ} {C : Fin d → ℕ → RF} {s : Fin d → ℕ} {o : ℕ} {D : Fin d → FF}
/-- The m-th event of the word w after events of the sizes xs. -/
theorem fin_ev (ho : 0 < o) (hC : ∀ i n, fin (C i n) = (D i, [])) : ∀ (w xs : List ℕ), (fin (evR W j d C s o xs w)).1 = .nil ∧ (fin (evR W j d C s o xs w)).2.length = w.length ∧
    ∀ m (h : m < w.length), (fin (evR W j d C s o xs w)).2.getD m (0, 0, .nil) =
      (o + ((xs ++ w.map (esz W d s)).take (xs.length + m)).sum, if w[m] < d then 0 else o + (((xs ++ w.map (esz W d s)).take (xs.length + m)).take (w[m] - d)).sum, fo j d D (.ev m w[m]))
  | [], _ => ⟨rfl, rfl, fun m h => by simp at h⟩
  | i :: w, xs => by
    obtain ⟨a, b, c⟩ := fin_ev ho hC w (xs ++ [esz W d s i])
    have e : fin (evR W j d C s o xs (i :: w)) = (.nil, (o + xs.sum, if i < d then 0 else o + (xs.take (i-d)).sum, fo j d D (.ev 0 i)) :: (fin (evR W j d C s o (xs ++ [esz W d s i]) w)).2) := by
      have z : ¬ o + xs.sum = 0 := by omega
      rw [evR, fo]
      split_ifs with h
      · rw [fin, if_neg z, fin_app, fin_pad, fin_pn, hC, a]; simp [fin, asm_nil, kb]
      · rw [fin, if_neg z, a]; simp [fin, asm_nil]
    rw [e]
    refine ⟨rfl, by simp [b], fun m h => ?_⟩
    rcases m with _ | m
    · simp
    · have := c m (by simpa using h)
      simp only [List.getD_cons_succ, List.getElem_cons_succ, this, List.map_cons, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append, show xs.length + 1 + m = xs.length + (m+1) by omega]
      rfl
/-- The letters come back from the names. -/
theorem lts_ev (ho : 0 < o) (hC : ∀ i n, fin (C i n) = (D i, [])) {w : List ℕ} (lg : ∀ t (h : t < w.length), w[t] < d + t) : lts (fin (evR W j d C s o [] w)).2 = w.map (lt1 d) := by
  obtain ⟨-, len, get⟩ := fin_ev (j := j) (W := W) (s := s) ho hC w []
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at get
  generalize (fin (evR W j d C s o [] w)).2 = E at len get
  have get' : ∀ m (h : m < E.length), E[m] = (o + ((w.map (esz W d s)).take m).sum, if w[m]'(len ▸ h) < d then 0 else o + (((w.map (esz W d s)).take m).take (w[m]'(len ▸ h) - d)).sum, fo j d D (.ev m (w[m]'(len ▸ h)))) := by
    intro m h
    rw [← get m (len ▸ h), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have pos : ∀ x ∈ w.map (esz W d s), 0 < x := by
    intro x h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    unfold esz; split_ifs <;> omega
  have step : ∀ (l : List ℕ) (t : ℕ), (∀ x ∈ l, 0 < x) → t < l.length → (l.take t).sum < (l.take (t+1)).sum := fun l t p h => by
    rw [List.take_add_one, List.getElem?_eq_getElem h, List.sum_append]
    have := p _ (List.getElem_mem h); simp; omega
  have lt : ∀ t t', t < t' → t' ≤ w.length → ((w.map (esz W d s)).take t).sum < ((w.map (esz W d s)).take t').sum := by
    intro t t' h
    induction t', h using Nat.le_induction with
    | base => exact fun h => step _ _ pos (by simpa using h)
    | succ t' _ i => exact fun h => (i (by omega)).trans (step _ _ pos (by simpa using h))
  have nd : (E.map (·.1)).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro x y h
    have hx : x.1 < E.length := by simpa using x.2
    have hy : y.1 < E.length := by simpa using y.2
    simp only [List.get_eq_getElem, List.getElem_map, get' _ hx, get' _ hy] at h
    refine Fin.ext ?_
    rcases lt_trichotomy x.1 y.1 with c | c | c
    · have := lt _ _ c (by omega); omega
    · exact c
    · have := lt _ _ c (by omega); omega
  refine List.ext_getElem (by simp [lts, len]) fun m h h' => ?_
  have hm : m < E.length := by simpa [lts] using h
  have hw : m < w.length := by omega
  simp only [lts, List.getElem_map, get' m hm, lt1]
  by_cases c : w[m] < d
  · simp [c]
  · have l := lg m hw
    simp only [if_neg c]
    rw [if_neg (by omega), List.take_take, Nat.min_eq_left (by omega)]
    have hk : w[m] - d < (E.map (·.1)).length := by simp; omega
    have : (E.map (·.1))[w[m] - d] = o + ((w.map (esz W d s)).take (w[m] - d)).sum := by rw [List.getElem_map, get' _ (by omega)]
    rw [← this, nd.idxOf_getElem]
end
/-- **Stage two** gives the forest of the source. -/
theorem fin_rw : ∀ (p : Mixed) (j n : ℕ), p.legal → fin (rw' p j n) = (ct p j, [])
  | .seed, _, _, _ => by simp [rw', fin, asm_nil, ct, pc, fp]
  | .raise t, j, n, l => fin_rw t (j+1) n l
  | .move a b d K w, j, n, l => by
    obtain ⟨la, lb, lK, lw⟩ := (TapeText.legal_t d a b .seed K w).2.2.mp l
    have hK : ∀ i n, fin (rw' (K i) j n) = (ct (K i) j, []) := fun i n => fin_rw (K i) j n (lK i)
    have ho : 0 < n+1+sr a j+wi j (sr a j) (sr b j) := by omega
    obtain ⟨x, _, z⟩ := fin_ev (W := wi j (sr a j) (sr b j)) (j := j) (s := fun i => sr (K i) j) ho hK w []
    have A := asm_eq (j := j) (K := K) (fun k h => by rw [z k h]) (lts_ev (W := wi j (sr a j) (sr b j)) (j := j) (s := fun i => sr (K i) j) ho hK lw)
    rw [rw', fin_app, fin_rw a j n la, fin_pn, fin_app, fin_pad, fin_pn, fin_pn, fin_rw a j _ la, fin_rw b j _ lb, x]
    simp only [asm_nil, FF.app_nil, List.nil_append, A]
    simp only [fin, ct_move, KA, List.append_nil]
    simp [show ct a j = fp ++ pc a j from rfl]

/-- **F\* is read from the rows**: for each legal source p the reader finds in the tape of p the rows of its forest. -/
theorem readS_tp {p : Mixed} (l : p.legal) : readS (tp p) = fs 0 (fr p) := by
  rw [readS, runS_tp l]
  simp only [toR_fR _ _ _ le_rfl, fin_pn, fin_rw p 0 4 l, asm_nil, FF.app_nil]
  rfl
/-- Legal sources with the same tape have the same forest. -/
theorem fr_rows {p q : Mixed} (l : p.legal) (k : q.legal) (h : tp p = tp q) : fr p = fr q := fs_inj (by rw [← readS_tp l, ← readS_tp k, h])

/-! ### Recognized tapes -/

/-- A recognized tape is the tape of the source that the parser finds. -/
theorem tp_src {U : Pat} (h : Rec U) : tp (src U) = U := by
  obtain ⟨q, k⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨-, b⟩ := Parse.decoded LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_jump.toSegment k
  rw [src, Parse.source, k, ← tp_eps]; exact b
/-- **On recognized tapes the reader and the parser give the same rows.** -/
theorem readS_eq {U : Pat} (h : Rec U) : readS U = kept U := by
  rw [kept, ← readS_tp (src_legal h), tp_src h]
/-- **⊑\*, read from the rows.** -/
def RSCov (U V : Pat) : Prop := ∃ f, IsMapS (readS U) (readS V) f
theorem rscov_iff {U V : Pat} (h : Rec U) (k : Rec V) : RSCov U V ↔ SCov U V := by rw [RSCov, SCov, readS_eq h, readS_eq k]
/-- **Theorem A**, for the relation that is read from the rows. -/
theorem rs_not_less {U V : Pat} (h : Rec U) (k : Rec V) (c : RSCov U V) : ¬ Less V U := not_less h k ((rscov_iff h k).mp c)
/-- **Theorem B**, for the relation that is read from the rows. -/
theorem rscov_wqo : WellQuasiOrdered fun U V : {U : Pat // Rec U} => RSCov U.1 V.1 := fun f => by
  obtain ⟨i, j, l, c⟩ := scov_wqo fun n => (f n).1
  exact ⟨i, j, l, (rscov_iff (f i).2 (f j).2).mpr c⟩
/-- **The program** on the rows of two tapes. -/
def rscovB (U V : Pat) : Bool := covB (readS U) (readS V)
theorem rscovB_iff {U V : Pat} (h : Rec U) (k : Rec V) : rscovB U V = true ↔ RSCov U V := by
  rw [rscov_iff h k, rscovB, readS_eq h, readS_eq k]; exact covB_iff _ _
/-- The two tapes of `same_read` have the same list `read`; the lists `readS` differ, and ⊑* holds in neither direction. -/
theorem W_rs : read (tp (W 0)) = read (tp (W 1)) ∧ ¬ RSCov (tp (W 0)) (tp (W 1)) ∧ ¬ RSCov (tp (W 1)) (tp (W 0)) := by
  have l₀ := W_legal (j := 0) (by omega)
  have l₁ := W_legal (j := 1) (by omega)
  refine ⟨W_read, ?_, ?_⟩
  · rw [RSCov, readS_tp l₀, readS_tp l₁]; exact fun h => W_apart.1 (maps_iff.mp h)
  · rw [RSCov, readS_tp l₀, readS_tp l₁]; exact fun h => W_apart.2 (maps_iff.mp h)
#print axioms readS_eq
#print axioms rs_not_less
#print axioms rscov_wqo
#print axioms rscovB_iff
end LogicUnity.CrossRepo.MixedRecog

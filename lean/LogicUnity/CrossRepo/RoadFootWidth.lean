import LogicUnity.CrossRepo.RoadFootCertificates

/-!
# Foothills B: the width of a certificate cannot be lowered

`width_hierarchy`: for each `w` a computable system, runs of length at most two, with a computable certificate that is a
well-quasi-order of width at most `w + 1`, but without an enumerable certificate of width at most `w`.
-/

namespace LogicUnity.CrossRepo.RoadFootCertificates
open Nat.Partrec

/-- Among any `w + 1` different states two are comparable. -/
def Width (r : ℕ → ℕ → Prop) (w : ℕ) : Prop := ∀ f : Fin (w + 1) → ℕ, Function.Injective f → ∃ i j, i ≠ j ∧ r (f i) (f j)

/-- State `i` of block `e`; a block has `w + 1` states. -/
def sw (w e i : ℕ) : ℕ := (w + 1) * e + i + 1
/-- `u` codes `((i, j), k)` with different `i, j ≤ w`, and program `e` stops on the states `i, j` of block `e` within `k`. -/
def hiw (w e u : ℕ) : Bool :=
  (decide (u.unpair.1.unpair.1 ≠ u.unpair.1.unpair.2) && (decide (u.unpair.1.unpair.1 ≤ w) && decide (u.unpair.1.unpair.2 ≤ w))) &&
    (Code.evaln u.unpair.2 (Denumerable.ofNat Code e)
      (Nat.pair (sw w e u.unpair.1.unpair.1) (sw w e u.unpair.1.unpair.2))).isSome
def fiw (w e t : ℕ) : Bool := decide ((List.range (t + 1)).findIdx (hiw w e) = t)
def sD (w x t : ℕ) : ℕ :=
  if x ≠ 0 ∧ fiw w ((x - 1) / (w + 1)) t = true ∧ t.unpair.1.unpair.1 = (x - 1) % (w + 1)
  then sw w ((x - 1) / (w + 1)) t.unpair.1.unpair.2 else 0
def rD (w x y : ℕ) : Prop := x = 0 ∨ (y ≠ 0 ∧ (x - 1) % (w + 1) = (y - 1) % (w + 1) ∧ x ≤ y)

theorem fiw_iff (w e t : ℕ) : fiw w e t = true ↔ hiw w e t = true ∧ ∀ u < t, hiw w e u = false := by
  simp only [fiw, decide_eq_true_eq]
  rw [List.findIdx_eq (by simp)]
  simp

theorem sw_prim (w : ℕ) : Primrec₂ (sw w) :=
  Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const (w + 1)) .fst) .snd)
theorem hiw_prim (w : ℕ) : Primrec₂ (hiw w) := by
  have a : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have b : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have k : Primrec fun p : ℕ × ℕ => p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
  refine Primrec.and.comp (Primrec.and.comp (Primrec.eq.comp a b).not.decide
    (Primrec.and.comp (Primrec.nat_le.comp a (.const w)).decide (Primrec.nat_le.comp b (.const w)).decide)) (Primrec.option_isSome.comp ?_)
  exact Code.primrec_evaln.comp (((k.pair ((Primrec.ofNat Code).comp .fst))).pair
    (Primrec₂.natPair.comp ((sw_prim w).comp .fst a) ((sw_prim w).comp .fst b)))
theorem fiw_prim (w : ℕ) : Primrec₂ (fiw w) := by
  have h : Primrec fun p : ℕ × ℕ => (List.range (p.2 + 1)).findIdx (hiw w p.1) :=
    Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp .snd))
      ((hiw_prim w).comp (Primrec.fst.comp .fst) .snd)
  exact (Primrec.eq.comp h .snd).decide
theorem sD_prim (w : ℕ) : Primrec₂ (sD w) := by
  have e : Primrec fun p : ℕ × ℕ => (p.1 - 1) / (w + 1) := Primrec.nat_div.comp (Primrec.pred.comp .fst) (.const _)
  have i : Primrec fun p : ℕ × ℕ => (p.1 - 1) % (w + 1) := Primrec.nat_mod.comp (Primrec.pred.comp .fst) (.const _)
  have a : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have b : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  refine Primrec.ite ?_ ((sw_prim w).comp e b) (Primrec.const 0)
  refine PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp .fst (Primrec.const 0))) (PrimrecPred.and ?_ (Primrec.eq.comp a i))
  exact Primrec.eq.comp ((fiw_prim w).comp e .snd) (Primrec.const true)

theorem sw_div {w e i : ℕ} (h : i ≤ w) : (sw w e i - 1) / (w + 1) = e := by
  rw [sw, Nat.add_sub_cancel, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
theorem sw_mod {w e i : ℕ} (h : i ≤ w) : (sw w e i - 1) % (w + 1) = i := by
  rw [sw, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
theorem hiw_ne {w e u} (h : hiw w e u = true) : u.unpair.1.unpair.1 ≠ u.unpair.1.unpair.2 ∧
    u.unpair.1.unpair.1 ≤ w ∧ u.unpair.1.unpair.2 ≤ w ∧ (Code.evaln u.unpair.2 (Denumerable.ofNat Code e)
      (Nat.pair (sw w e u.unpair.1.unpair.1) (sw w e u.unpair.1.unpair.2))).isSome := by
  simp only [hiw, Bool.and_eq_true, decide_eq_true_eq] at h; tauto

theorem sD_cases (w x t : ℕ) : sD w x t = 0 ∨ (x ≠ 0 ∧ fiw w ((x - 1) / (w + 1)) t = true ∧
    t.unpair.1.unpair.1 = (x - 1) % (w + 1) ∧ (sD w x t - 1) / (w + 1) = (x - 1) / (w + 1) ∧
    (sD w x t - 1) % (w + 1) = t.unpair.1.unpair.2 ∧ t.unpair.1.unpair.1 ≠ t.unpair.1.unpair.2) := by
  by_cases h : x ≠ 0 ∧ fiw w ((x - 1) / (w + 1)) t = true ∧ t.unpair.1.unpair.1 = (x - 1) % (w + 1)
  · right
    have e : sD w x t = _ := if_pos h
    have q := hiw_ne ((fiw_iff _ _ _).1 h.2.1).1
    exact ⟨h.1, h.2.1, h.2.2, by rw [e, sw_div q.2.2.1], by rw [e, sw_mod q.2.2.1], q.1⟩
  · exact .inl (if_neg h)

theorem sD_two (w : ℕ) : Two (sD w) := by
  refine fun n => ⟨by simp [sD], fun x m => ?_⟩
  rcases sD_cases w x n with h | ⟨-, a2, a3, a4, a5, a6⟩
  · rw [h]; simp [sD]
  · rcases sD_cases w (sD w x n) m with h | ⟨-, b2, b3, -, -, -⟩
    · exact h
    · exfalso
      rw [a4] at b2
      have hn := (fiw_iff _ _ _).1 a2
      have hm := (fiw_iff _ _ _).1 b2
      have : n = m := by
        rcases lt_trichotomy n m with q | q | q
        · exact absurd hn.1 (by simp [hm.2 _ q])
        · exact q
        · exact absurd hm.1 (by simp [hn.2 _ q])
      subst this
      exact a6 (b3.trans a5)

theorem pigeon (w : ℕ) (g : Fin (w + 2) → ℕ) : ∃ i j, i < j ∧ (g i - 1) % (w + 1) = (g j - 1) % (w + 1) := by
  obtain ⟨i, j, h, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (w + 2) => (⟨(g i - 1) % (w + 1), Nat.mod_lt _ (by omega)⟩ : Fin (w + 1))) (by simp)
  have e := congrArg Fin.val e
  rcases lt_or_gt_of_ne h with q | q
  · exact ⟨i, j, q, e⟩
  · exact ⟨j, i, q, e.symm⟩

theorem rD_width (w : ℕ) : Width (rD w) (w + 1) := by
  intro f _
  obtain ⟨i, j, h, e⟩ := pigeon w f
  by_cases a : f i = 0
  · exact ⟨i, j, h.ne, .inl a⟩
  by_cases b : f j = 0
  · exact ⟨j, i, h.ne', .inl b⟩
  rcases le_total (f i) (f j) with q | q
  · exact ⟨i, j, h.ne, .inr ⟨b, e, q⟩⟩
  · exact ⟨j, i, h.ne', .inr ⟨a, e.symm, q⟩⟩

theorem rD_good (w : ℕ) : Good (rD w) := by
  intro f
  rcases exists_increasing_or_nonincreasing_subseq (· ≤ ·) f with ⟨g, h | h⟩
  · obtain ⟨i, j, hij, e⟩ := pigeon w fun i => f (g i)
    have l : (i : ℕ) < j := hij
    refine ⟨g i, g j, g.strictMono l, ?_⟩
    by_cases a : f (g i) = 0
    · exact .inl a
    · have q := h _ _ l
      exact .inr ⟨by omega, e, q⟩
  · exfalso
    have : WellFounded ((· < ·) : ℕ → ℕ → Prop) := wellFounded_lt
    rw [wellFounded_iff_isEmpty_descending_chain] at this
    exact this.false ⟨f ∘ g, fun n => by simpa using h n (n + 1) (by omega)⟩

/-- **The width of a certificate cannot be lowered effectively.** -/
theorem width_hierarchy (w : ℕ) : ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ Two s ∧
    (∃ r : ℕ → ℕ → Prop, PrimrecRel r ∧ (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ Good r ∧ Width r (w + 1) ∧
      Cert s r) ∧
    ∀ r : ℕ → ℕ → Prop, REPred (fun p : ℕ × ℕ => r p.1 p.2) → Width r w → ¬ Cert s r := by
  refine ⟨sD w, sD_prim w, sD_two w, ⟨rD w, ?_, ?_, ?_, rD_good w, rD_width w, ?_⟩, ?_⟩
  · have m : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => (f p - 1) % (w + 1) :=
      fun h => Primrec.nat_mod.comp (Primrec.pred.comp h) (.const _)
    exact PrimrecPred.or (Primrec.eq.comp .fst (.const 0)) (PrimrecPred.and (Primrec.eq.comp .snd (.const 0)).not
      (PrimrecPred.and (Primrec.eq.comp (m .fst) (m .snd)) (Primrec.nat_le.comp .fst .snd)))
  · intro x; by_cases h : x = 0
    · exact .inl h
    · exact .inr ⟨h, rfl, le_rfl⟩
  · rintro x y z (h | ⟨h1, h2, h3⟩) (k | ⟨k1, k2, k3⟩)
    · exact .inl h
    · exact .inl h
    · exact absurd k h1
    · exact .inr ⟨k1, h2.trans k2, h3.trans k3⟩
  · intro x y h
    obtain ⟨h0, h | ⟨n, h⟩⟩ := reach_two (sD_two w) h
    · rintro (q | ⟨q, -⟩)
      exacts [h0 q, q h]
    · rintro (q | ⟨q1, q2, -⟩)
      · exact h0 q
      · rcases sD_cases w x n with a | ⟨-, -, a3, -, a5, a6⟩
        · exact q1 (h.symm.trans a)
        · rw [h] at a5; exact a6 (a3.trans (q2.trans a5))
  · intro r hr hw hc
    obtain ⟨c, hcode⟩ := Code.exists_code.1 hr
    set e := Encodable.encode c with he
    have hof : Denumerable.ofNat Code e = c := Denumerable.ofNat_encode c
    have dom : ∀ x y, (∃ k, (Code.evaln k c (Nat.pair x y)).isSome) ↔ r x y := by
      intro x y
      have h1 : (Code.eval c (Nat.pair x y)).Dom ↔ r x y := by
        rw [hcode]
        simp [Part.assert]
      rw [← h1, Part.dom_iff_mem]
      simp only [Option.isSome_iff_exists]
      constructor
      · rintro ⟨k, v, hv⟩; exact ⟨v, Code.evaln_sound hv⟩
      · rintro ⟨v, hv⟩; obtain ⟨k, hk⟩ := Code.evaln_complete.1 hv; exact ⟨k, v, hk⟩
    have hex : ∃ u, hiw w e u = true := by
      obtain ⟨i, j, hij, h⟩ := hw (fun i => sw w e i) fun i j h => Fin.ext (by
        simp only [sw] at h; omega)
      obtain ⟨k, hk⟩ := (dom _ _).2 h
      have : (i : ℕ) ≠ j := fun q => hij (Fin.ext q)
      exact ⟨Nat.pair (Nat.pair i j) k, by simp [hiw, this, hof, hk, Nat.lt_succ_iff.1 i.2, Nat.lt_succ_iff.1 j.2]⟩
    classical
    let u := Nat.find hex
    have hu : hiw w e u = true := Nat.find_spec hex
    have hf : fiw w e u = true := (fiw_iff _ _ _).2 ⟨hu, fun v hv => by simpa using Nat.find_min hex hv⟩
    have q := hiw_ne hu
    have hs : sD w (sw w e u.unpair.1.unpair.1) u = sw w e u.unpair.1.unpair.2 := by
      unfold sD
      rw [sw_div q.2.1, sw_mod q.2.1, if_pos ⟨by simp [sw], hf, rfl⟩]
    refine hc _ _ (.single ⟨by simp [sw], u, hs⟩) ((dom _ _).1 ⟨u.unpair.2, ?_⟩)
    have := q.2.2.2
    rwa [hof] at this

end LogicUnity.CrossRepo.RoadFootCertificates

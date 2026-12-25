import LogicUnity.CrossRepo.RoadCompensOne
import LogicUnity.CrossRepo.RnWilken2007Assignment

/-!
# Corollary 5.1 of Wilken's *Assignment* without hypotheses, and the record `Wilken2007SkolemBridge`

* `inCore_iff`: an ordinal lies in a finite set with no smaller copy for `(0, +, <, ≤₁)` exactly if it is below `1^∞`. The copies need not be closed under terms of sums. This is
  `RnWilken2007Assignment.cor_5_1_of_bridge` without the record, and its field `describing_pattern`.
* `bridge_empty`: the record itself has no instance. Its fields `assign` and `assign_pwLeast` ask for a least covering of every `RelPattern`; but this type has members without any
  covering, since above the point `t` it says nothing about the relation for addition (`no_covering`).
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical OriginalProblems.Patterns Proofs.N61
open DotBuchholzWilken (sumL Desc Heads)
open Wilken2021 (oneInf stdΩ)
open RnAdditiveComponents (addR1_laws)
open RnWilken2007Assignment (InCore PwLe RelPattern IsCovering Wilken2007SkolemBridge inCore_lt_mu)

local notation "Prn" => DotBuchholzWilken.Principal

variable {R : Rows} {U : Finset O} {x p : O} {l : List O} {u : O}

lemma pt_suffix (h : l <:+ pt u) : pt (sumL l) = l :=
  pt_uniq (List.Pairwise.sublist h.sublist (pt_desc u)) (fun z hz => pt_heads u z (h.subset hz)) rfl

/-- **A finite set with no smaller copy around each ordinal below `μ`.** -/
theorem inCore_of_lt (hR : presents (· ≤ 1) true R) (hx : x < epsilonIntersectionMin) : InCore R x := by
  have L := addR1_laws hR
  obtain ⟨U, hU, xU⟩ := exists_mn hR hx
  let V : Finset O := U.biUnion sfx
  have mV : ∀ {u l}, u ∈ U → l <:+ pt u → sumL l ∈ V := fun hu hl => Finset.mem_biUnion.2 ⟨_, hu, mem_sfx hl⟩
  have UV : ∀ u ∈ U, u ∈ V := fun u hu => by have := mV hu (List.suffix_refl (pt u)); rwa [pt_sum] at this
  have ex : ∀ v ∈ V, ∃ u ∈ U, ∃ l, l <:+ pt u ∧ sumL l = v := fun v hv => by
    obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨l, hl, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact ⟨u, hu, l, (List.mem_tails _ _).1 hl, e⟩
  let f := V.orderEmbOfFin rfl
  have mem : ∀ i, f i ∈ V := V.orderEmbOfFin_mem rfl
  have sur : ∀ v ∈ V, ∃ i, f i = v := fun v hv => by
    rw [← Set.mem_range, V.range_orderEmbOfFin rfl]; exact hv
  refine ⟨V.card, f, sur x (UV x xU), fun g h1 h2 h3 le => ?_⟩
  let G : O → O := Function.extend f g id
  have eG : ∀ i, G (f i) = g i := fun i => f.injective.extend_apply g id i
  have Glt : ∀ a ∈ V, ∀ b ∈ V, a < b → G a < G b := fun a ha b hb ab => by
    obtain ⟨i, rfl⟩ := sur a ha
    obtain ⟨j, rfl⟩ := sur b hb
    rw [eG, eG]; exact not_le.1 fun h => ((h1 j i).2 h).not_gt ab
  have Gadd : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V → G a + G b = G (a + b) := fun a ha b hb hab => by
    obtain ⟨i, rfl⟩ := sur a ha
    obtain ⟨j, rfl⟩ := sur b hb
    obtain ⟨k, hk⟩ := sur _ hab
    rw [← hk, eG, eG, eG]; exact (h3 i j k).1 hk.symm
  have Grow : ∀ a ∈ V, ∀ b ∈ V, R 1 a b → R 1 (G a) (G b) := fun a ha b hb r => by
    obtain ⟨i, rfl⟩ := sur a ha
    obtain ⟨j, rfl⟩ := sur b hb
    rw [eG, eG]; exact (h2 i j).1 r
  have Gle : ∀ a ∈ V, G a ≤ a := fun a ha => by obtain ⟨i, rfl⟩ := sur a ha; rw [eG]; exact le i
  have V0 : (0 : O) ∈ V := mV (l := []) xU List.nil_suffix
  have G0 : G 0 = 0 := le_antisymm (Gle 0 V0) zero_le
  have Gpos : ∀ p ∈ V, Prn p → G p ≠ 0 := fun p hp pp => (zero_le.trans_lt (Glt 0 V0 p hp pp.1)).ne'
  -- the leading terms of the values
  let h : O → O := fun p => ω ^ log ω (G p)
  have hle : ∀ p ∈ V, Prn p → h p ≤ G p := fun p hp pp => opow_log_le_self _ (Gpos p hp pp)
  have gd : Gd (· ∈ V) h := by
    refine ⟨fun p _ _ => ⟨opow_pos _ omega0_pos, isPrincipal_add_omega0_opow _⟩, fun p q pp pq hp hq l => ?_⟩
    have e := Gadd p hp q hq (by rw [absorb pq l]; exact hq)
    rw [absorb pq l] at e
    have e' := add_eq_right_iff_mul_omega0_le.1 e
    refine (opow_lt_opow_iff_right one_lt_omega0).2 (Order.succ_le_iff.1 ((opow_le_iff_le_log one_lt_omega0 (Gpos q hq pq)).1 ?_))
    rw [opow_succ]
    exact (mul_le_mul_left (hle p hp pp) ω).trans e'
  have part : ∀ {u}, u ∈ U → ∀ p ∈ pt u, p ∈ V := fun hu p hp => UV p (hU.tc _ hu p hp)
  have low : ∀ u ∈ U, ∀ l, l <:+ pt u → hat h (sumL l) ≤ G (sumL l) := by
    intro u hu l
    induction l with
    | nil => intro _; rw [show sumL ([] : List O) = 0 from rfl, hat_zero, G0]
    | cons p l ih =>
      intro hl
      have hl' : l <:+ pt u := (List.suffix_cons p l).trans hl
      have pu : p ∈ pt u := hl.subset (by simp)
      have := Gadd p (part hu p pu) _ (mV hu hl') (mV hu hl)
      rw [show sumL (p :: l) = p + sumL l from rfl, ← this]
      have e : hat h (p + sumL l) = h p + hat h (sumL l) := by
        unfold hat
        rw [show p + sumL l = sumL (p :: l) from rfl, pt_suffix hl, pt_suffix hl']; rfl
      rw [e]; exact add_le_add (hle p (part hu p pu) (pt_heads u p pu)) (ih hl')
  have cv : Cv R U h := by
    refine ⟨gd.mono fun p _ hp => UV p hp, fun r rU pr d dU row => ?_⟩
    rcases eq_or_ne d 0 with rfl | d0
    · rw [hat_zero, add_zero]; exact L.refl _
    have rd : r < r + d := lt_add_of_pos_right r (pos_iff_ne_zero.2 d0)
    have rV := UV r rU
    have r1 := Grow r rV _ (UV _ dU) row
    have pg : Prn (G r) := ind_iff.1 (PatMat.Add.principal_of_row hR le_rfl r1 (Glt r rV _ (UV _ dU) rd))
    have eh : h r = G r := by
      obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 pg.2).resolve_left pg.1.ne'
      show ω ^ log ω (G r) = G r
      rw [← he, log_opow one_lt_omega0]
    have tr := (hU.tc _ dU).mono (D' := (· ∈ V)) fun p _ _ hp => UV p hp
    have e := hat_add gd ((ls_prin pr).2 rV) tr.right
    rw [hat_prin pr] at e
    have := low _ dU _ (List.suffix_refl _)
    rw [pt_sum, e] at this
    rw [eh] at this ⊢
    exact L.between r1 le_self_add this
  have fixp : ∀ p ∈ U, Prn p → G p = p := fun p hp pp => by
    have := hU.fix h cv (fun q hq pq => (hle q (UV q hq) pq).trans (Gle q (UV q hq))) p hp pp
    exact le_antisymm (Gle p (UV p hp)) (this.ge.trans (hle p (UV p hp) pp))
  have fixl : ∀ u ∈ U, ∀ l, l <:+ pt u → G (sumL l) = sumL l := by
    intro u hu l
    induction l with
    | nil => exact fun _ => G0
    | cons p l ih =>
      intro hl
      have hl' : l <:+ pt u := (List.suffix_cons p l).trans hl
      have pu : p ∈ pt u := hl.subset (by simp)
      have := Gadd p (part hu p pu) _ (mV hu hl') (mV hu hl)
      rw [show sumL (p :: l) = p + sumL l from rfl, ← this, ih hl', fixp p (hU.tc u hu p pu) (pt_heads u p pu)]
  refine funext fun i => ?_
  obtain ⟨u, hu, l, hl, e⟩ := ex _ (mem i)
  rw [← eG, ← e]; exact fixl u hu l hl

/-- **Wilken's Corollary 5.1** (*Assignment*, JSL 2007), without hypotheses. -/
theorem inCore_iff (hR : presents (· ≤ 1) true R) (x : O) : InCore R x ↔ x < oneInf stdΩ := by
  rw [← mu_eq]; exact ⟨inCore_lt_mu hR, inCore_of_lt hR⟩

/-! ### The record has no instance -/

/-- Three points with values 0, 1 and one more; it is wrongly said that 0 + x is not x for the last point x. -/
noncomputable def badPattern : RelPattern where
  n := 3
  hn := by decide
  addRel a b c := c.1 ≤ 1 ∧ a.1 + b.1 = c.1
  indec u := u.1 = 1
  t := 1
  ht_indec := rfl
  sigma u := (u.1.1 : O)
  sigma_zero := by simp
  sigma_strictMono _ _ h := Nat.cast_lt.2 h
  sigma_add a b c := by
    have := c.2
    rw [← Nat.cast_add, Nat.cast_inj]
    exact ⟨fun h => h.2, fun h => ⟨c.2, h⟩⟩
  sigma_indec u h := by rw [h, Nat.cast_one]; exact ⟨isPrincipal_add_one, one_pos⟩
  tau_eps_or_one := .inl (by simp)
  r1 u v := u = v
  r1_refl _ _ := rfl
  r1_le _ _ h := h.le
  r1_trans _ _ _ h h' := h.trans h'
  r1_between _ _ _ h h' e := le_antisymm h (e ▸ h')
  r1_forest _ _ _ h h' := .inl (h.trans h'.symm)
  r1_indec _ _ h h' := absurd h h'

theorem no_covering (o : Fin badPattern.n → O) : ¬ IsCovering R badPattern o := by
  rintro ⟨⟨h1, -, h3, -⟩, -⟩
  have h0 : o (0 : Fin 3) = 0 := (h1 ⟨(0 : Fin 3), by decide⟩).trans badPattern.sigma_zero
  have := (h3 (0 : Fin 3) (2 : Fin 3) (2 : Fin 3)).2 (by rw [h0, zero_add])
  exact absurd this.1 (by decide)

/-- **`Wilken2007SkolemBridge` has no instance**, so the theorems that assume it say nothing. -/
theorem bridge_empty (B : Wilken2007SkolemBridge R) : False := no_covering _ (B.assign_pwLeast badPattern).1

#print axioms inCore_iff
#print axioms bridge_empty

end LogicUnity.CrossRepo.RoadCompensOne

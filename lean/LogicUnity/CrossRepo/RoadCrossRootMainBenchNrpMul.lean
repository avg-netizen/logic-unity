import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpAdd

/-!
# The closed sets of ξ ↦ ω·ξ

* `mul_passes`: **the level of the closed sets of ξ ↦ ω·ξ passes the five parts.**
* `mul_fixed`: in every copy the finite exponents are 0, 1, 2, …; `mul_rigid`: so **in a world ≤ ω^ω each pattern has at most one copy**.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos Down Right sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ plc_zero cast_strict lnorm lnorm_spec lnorm_primrec nl right_nl exists_sum plc_mono plc_lt)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

theorem succ_strict : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h

theorem bs_strict : StrictMono (bar.{u} Nat.succ) := bar_strict succ_strict

theorem bs_zero (e : Ordinal.{u}) : e ∈ Set.range (bar.{u} Nat.succ) ↔ e ≠ 0 := by
  constructor
  · rintro ⟨z, rfl⟩ h
    rcases lt_or_ge z ω with l | l
    · obtain ⟨n, rfl⟩ := lt_omega0.mp l
      rw [bar_nat] at h; exact absurd (Nat.cast_eq_zero.mp h) (Nat.succ_ne_zero n)
    · rw [bar_big _ l] at h; subst h; exact absurd l (not_le.mpr omega0_pos)
  · intro h
    rcases lt_or_ge e ω with l | l
    · obtain ⟨n, rfl⟩ := lt_omega0.mp l
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by rintro rfl; exact h Nat.cast_zero)
      exact ⟨m, bar_nat _ _⟩
    · exact ⟨e, bar_big _ l⟩

/-- One pair. -/
theorem pairM {V : ℕ → Ordinal.{u}} (hV : StrictMono V) (l l' : List ℕ) : mvo 0 (bar Nat.succ) (sm V l) = sm V l' ↔ (lnorm l').map V = (lnorm l).map (bar Nat.succ ∘ V) := by
  refine (pairG (β := 0) bs_strict (B := []) List.Pairwise.nil rfl hV l l').trans ?_
  constructor
  · rintro ⟨m, hm, -, -, h, -⟩
    obtain rfl : m = 0 := by simpa using hm
    simpa using h
  · intro h
    exact ⟨0, le_rfl, by simpa using congrArg List.length h, by simp, by simpa using h, fun h => absurd h (lt_irrefl _)⟩

section
variable {P : Nam} (g : GoodN P) {V : ℕ → Ordinal.{u}} (hV : Val (mvo 0 (bar Nat.succ)) P V)
include g hV

/-- Each rank a is the last exponent of a place. -/
theorem last_place {a : ℕ} (ha : a < top (rankOf P.1)) : ∃ s, s + 1 < P.1.1 ∧ a ∈ nrm (rankOf P.1) (s+1) ∧ ∀ b ∈ nrm (rankOf P.1) (s+1), V a ≤ V b := by
  have rk := rankOf_spec g.1
  obtain ⟨s, hs, e⟩ := rk.onto ha
  have hl : s < (rankOf P.1).length := by rw [rk.1]; exact hs
  have et : (rankOf P.1).take (s+1) = (rankOf P.1).take s ++ [a] := by
    rw [List.take_succ_eq_append_getElem hl, ← List.getD_eq_getElem _ 0 hl, e]
  obtain ⟨m, em⟩ := lnorm_snoc ((rankOf P.1).take s) a
  have en : nrm (rankOf P.1) (s+1) = (lnorm ((rankOf P.1).take s)).take m ++ [a] := by rw [nrm, et, em]
  refine ⟨s, by omega, by rw [en]; simp, fun b hb => ?_⟩
  have d := (sm_lnorm hV.1 ((rankOf P.1).take (s+1))).2
  change Dn ((nrm (rankOf P.1) (s+1)).map V) at d
  rw [en, List.map_append, Dn, List.pairwise_append] at d
  rw [en] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact d.2.2 _ (List.mem_map_of_mem hb) _ (by simp)
  · rw [List.mem_singleton.mp hb]

/-- The place before. -/
theorem prev_place {a : ℕ} (ha : a < top (rankOf P.1)) (h0 : V a ≠ 0) : ∃ b, V a = bar Nat.succ (V b) := by
  obtain ⟨s, hs, h1, h2⟩ := last_place g hV ha
  obtain ⟨i, hi⟩ := hV.2.2 (s+1) hs ((lift_range bs_strict hV.1 _).mpr fun b hb => (bs_zero _).mpr fun h => h0 (le_antisymm ((h2 b hb).trans_eq h) zero_le))
  have e := (pairM hV.1 _ _).mp (hV.2.1 _ hi)
  have : V a ∈ (nrm (rankOf P.1) (s+1)).map V := List.mem_map_of_mem h1
  rw [show (nrm (rankOf P.1) (s+1)).map V = _ from e] at this
  obtain ⟨b, -, hb⟩ := List.mem_map.mp this
  exact ⟨b, hb.symm⟩

/-- **The finite exponents of a copy are 0, 1, 2, …** -/
theorem mul_fixed : ∀ (n a : ℕ), a < top (rankOf P.1) → V a = n → a = n := by
  intro n
  induction n with
  | zero =>
    intro a _ e
    by_contra h
    have := hV.1 (Nat.pos_of_ne_zero h)
    rw [e, Nat.cast_zero] at this; exact not_lt_zero this
  | succ n ih =>
    intro a ha e
    obtain ⟨b, hb⟩ := prev_place g hV ha (by rw [e]; exact_mod_cast Nat.succ_ne_zero n)
    have hb' : V b = n := by
      rcases lt_or_ge (V b) ω with l | l
      · obtain ⟨m, hm⟩ := lt_omega0.mp l
        rw [hm, bar_nat, e] at hb
        have : n + 1 = m.succ := Nat.cast_injective hb
        rw [hm]; congr 1; omega
      · rw [bar_big _ l, e] at hb
        rw [← hb] at l; exact absurd l (not_le.mpr (natCast_lt_omega0 _))
    have ba : b < a := hV.1.lt_iff_lt.mp (by rw [hb', e]; exact_mod_cast Nat.lt_succ_self n)
    have := ih b (ba.trans ha) hb'
    have le : ∀ k : ℕ, (k : Ordinal.{u}) ≤ V k := fun k => by
      induction k with
      | zero => exact (Nat.cast_zero (R := Ordinal.{u})).le.trans zero_le
      | succ k ih => rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (ih.trans_lt (hV.1 (Nat.lt_succ_self k)))
    have := le a
    rw [e] at this
    have : a ≤ n+1 := Nat.cast_le.mp this
    omega

/-- **An exponent is infinite iff its place is a fixed point.** -/
theorem mul_loop {a : ℕ} (ha : a < top (rankOf P.1)) : ω ≤ V a → ∃ s, a ∈ nrm (rankOf P.1) (s+1) ∧ (∀ b ∈ nrm (rankOf P.1) (s+1), V a ≤ V b) ∧ (s+1, s+1) ∈ P.2 := by
  intro l
  obtain ⟨s, hs, h1, h2⟩ := last_place g hV ha
  have e : mvo 0 (bar Nat.succ) (plc V (rankOf P.1) (s+1)) = plc V (rankOf P.1) (s+1) :=
    (pairM hV.1 _ _).mpr (List.map_congr_left fun b hb => (bar_big _ (l.trans (h2 b hb))).symm)
  obtain ⟨i, hi⟩ := hV.2.2 (s+1) hs ⟨_, e⟩
  have e' := (mvo_strict 0 bs_strict).injective ((hV.2.1 _ hi).trans e.symm)
  have rk := rankOf_spec g.1
  have b1 : i ≤ (rankOf P.1).length := by have : i < P.1.1 := (g.2 _ hi).1; rw [rk.1]; omega
  have b2 : s+1 ≤ (rankOf P.1).length := by rw [rk.1]; omega
  have : i = s+1 := by
    rcases lt_trichotomy i (s+1) with q | q | q
    · exact absurd e' (plc_lt V _ q b2).ne
    · exact q
    · exact absurd e' (plc_lt V _ q b1).ne'
  exact ⟨s, h1, h2, this ▸ hi⟩

end

/-- The bounds: the exponents of a fixed point are infinite. -/
noncomputable def lowm (P : Nam) : List (ℕ × (ℕ × ℕ)) := P.2.flatMap fun p => if p.1 = p.2 then (nrm (rankOf P.1) p.2).map (fun a => (a, (1, 0))) else []

/-- 0, ω, … -/
noncomputable def qn (i : ℕ) : Ordinal.{u} := (i : ℕ)

theorem qn_strict : StrictMono qn.{u} := cast_strict

theorem ph_one : ph qn.{u} (1, 0) = ω := by simp [ph, qn]

theorem lowm_bound {P : Nam} {V : ℕ → Ordinal.{u}} (hV : Val (mvo 0 (bar Nat.succ)) P V) : ∀ p ∈ lowm P, ph qn p.2 ≤ V p.1 := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  split_ifs at hq with e
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    rw [ph_one]
    by_contra l
    obtain ⟨n, hn⟩ := lt_omega0.mp (not_le.mp l)
    have h := (pairM hV.1 _ _).mp (hV.2.1 p hp)
    rw [e] at h
    have h := List.map_inj_left.mp h a ha
    dsimp only at hn
    rw [Function.comp, hn, bar_nat] at h
    exact absurd (Nat.cast_injective h) (Nat.succ_ne_self n).symm
  · exact absurd hq List.not_mem_nil

/-- **If there is a copy, the candidate is the least one.** -/
theorem grdm_least {P : Nam} (g : GoodN P) (ex : ∃ V, Val (mvo.{u} 0 (bar Nat.succ)) P V) :
    Val (mvo 0 (bar Nat.succ)) P (fun a => ph qn.{u} (grd lowm P a)) ∧ ∀ W : ℕ → Ordinal.{u}, Val (mvo 0 (bar Nat.succ)) P W → ∀ a, ph qn (grd lowm P a) ≤ W a := by
  obtain ⟨g1, g2, g3⟩ := grd_spec lowm qn_strict.{u} (by simp [qn]) P
  obtain ⟨V, hV⟩ := ex
  have below := g3 V hV.1 (lowm_bound hV)
  set W := fun a => ph qn.{u} (grd lowm P a) with hW
  have le (k : ℕ) : (k : Ordinal.{u}) ≤ W k := by
    induction k with
    | zero => exact (Nat.cast_zero (R := Ordinal.{u})).le.trans zero_le
    | succ k ih => rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (ih.trans_lt (g1 (Nat.lt_succ_self k)))
  have fin {a : ℕ} (ha : a < top (rankOf P.1)) (l : V a < ω) : W a = V a := by
    obtain ⟨n, hn⟩ := lt_omega0.mp l
    refine le_antisymm (below a) ?_
    have := le a
    rw [hn, ← mul_fixed g hV n a ha hn]; exact this
  have inf {a : ℕ} (ha : a < top (rankOf P.1)) (l : ω ≤ V a) : ω ≤ W a := by
    obtain ⟨s, h1, -, h3⟩ := mul_loop g hV ha l
    have := g2 (a, (1, 0)) (List.mem_flatMap.mpr ⟨_, h3, by rw [if_pos rfl]; exact List.mem_map.mpr ⟨a, h1, rfl⟩⟩)
    rwa [ph_one] at this
  refine ⟨⟨g1, fun p hp => (pairM g1 _ _).mpr ?_, fun j hj e => hV.2.2 j hj ?_⟩, fun X hX => g3 X hX.1 (lowm_bound hX)⟩
  · obtain ⟨l1, h⟩ := (zip_eq V (bar Nat.succ ∘ V) _ _).mp ((pairM hV.1 _ _).mp (hV.2.1 p hp))
    refine (zip_eq W (bar Nat.succ ∘ W) _ _).mpr ⟨l1, fun q hq => ?_⟩
    have h := h q hq
    have m1 : q.1 < top (rankOf P.1) := nrm_mem (List.of_mem_zip hq).1
    have m2 : q.2 < top (rankOf P.1) := nrm_mem (List.of_mem_zip hq).2
    dsimp only [Function.comp] at h ⊢
    rcases lt_or_ge (V q.2) ω with l | l
    · have l' : V q.1 < ω := by
        obtain ⟨n, hn⟩ := lt_omega0.mp l
        rw [h, hn, bar_nat]; exact natCast_lt_omega0 _
      rw [fin m1 l', fin m2 l, h]
    · rw [bar_big _ l] at h
      rw [hV.1.injective h, bar_big _ (inf m2 l)]
  · refine (lift_range bs_strict hV.1 _).mpr fun a ha => (bs_zero _).mpr fun h => ?_
    exact (bs_zero _).mp ((lift_range bs_strict g1 _).mp e a ha) (le_antisymm ((below a).trans_eq h) zero_le)

/-! ### The program -/

/-- The map on the codes. -/
def hc (a : ℕ × ℕ) : ℕ × ℕ := if a.1 = 0 then (0, a.2+1) else a

theorem hc_spec (a : ℕ × ℕ) : ph qn.{u} (hc a) = bar Nat.succ (ph qn a) := by
  obtain ⟨i, n⟩ := a
  rw [hc]
  split_ifs with h
  · obtain rfl : i = 0 := h
    simp only [ph, qn, Nat.cast_zero, mul_zero, zero_add]
    exact (bar_nat Nat.succ n).symm
  · refine (bar_big _ ?_).symm
    have : (1 : Ordinal.{u}) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    calc ω = ω * 1 := (mul_one _).symm
      _ ≤ ω * qn i := mul_le_mul_right this _
      _ ≤ _ := le_self_add

/-- The test. -/
noncomputable def chkM (P : Nam) : Prop := (∀ p ∈ P.2, le2 lx ((cdp (grd lowm) P p.1).map hc) (cdp (grd lowm) P p.2) = true ∧ le2 lx (cdp (grd lowm) P p.2) ((cdp (grd lowm) P p.1).map hc) = true) ∧
  ∀ j < P.1.1, (∀ a ∈ nrm (rankOf P.1) j, grd lowm P a ≠ (0, 0)) → ∃ p ∈ P.2, p.2 = j

theorem ph_zero (a : ℕ × ℕ) : ph qn.{u} a = 0 ↔ a = (0, 0) := by
  obtain ⟨i, n⟩ := a
  simp [ph, qn, omega0_ne_zero]

theorem chkM_iff (P : Nam) : chkM P ↔ Val (mvo.{u} 0 (bar Nat.succ)) P (fun a => ph qn (grd lowm P a)) := by
  have g1 := (grd_spec lowm qn_strict.{u} (by simp [qn]) P).1
  rw [Val, and_iff_right g1]
  refine and_congr (forall₂_congr fun p _ => ?_) (forall₂_congr fun j _ => ?_)
  · have e : sm (ph qn.{u}) ((cdp (grd lowm) P p.1).map hc) = mvo 0 (bar Nat.succ) (plc (fun a => ph qn (grd lowm P a)) (rankOf P.1) p.1) := by
      rw [← cdp_val, mvo, zero_add, sm_map, show (ph qn.{u} ∘ hc) = bar Nat.succ ∘ ph qn from funext hc_spec, ← sm_map, ← lift_sm bs_strict, sm_map]; rfl
    rw [le2x_iff qn_strict.{u}, le2x_iff qn_strict.{u}, e, cdp_val]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  · refine imp_congr ((lift_range bs_strict g1 _).trans (forall₂_congr fun a _ => ?_)).symm ?_
    · rw [bs_zero, Ne, ph_zero]
    · exact ⟨fun ⟨p, hp, e⟩ => ⟨p.1, by rw [← e]; exact hp⟩, fun ⟨i, hi⟩ => ⟨_, hi, rfl⟩⟩

theorem cand_mul : Cand (mvo.{u} 0 (bar Nat.succ)) qn (grd lowm) chkM := fun P g => ⟨(chkM_iff P).trans ⟨fun h => ⟨_, h⟩, fun h => (grdm_least g h).1⟩, grdm_least g⟩

theorem lowm_primrec : Primrec lowm := by
  have e : Primrec fun x : Nam × (ℕ × ℕ) => rankOf x.1.1 := rankOf_primrec.comp (Primrec.fst.comp Primrec.fst)
  have L' : Primrec fun x : Nam × (ℕ × ℕ) => nrm (rankOf x.1.1) x.2.2 := nrm_primrec.comp e (Primrec.snd.comp Primrec.snd)
  have a : Primrec fun z : (Nam × (ℕ × ℕ)) × ℕ => (z.2, ((1, 0) : ℕ × ℕ)) := Primrec.snd.pair (Primrec.const _)
  have m : Primrec fun x : Nam × (ℕ × ℕ) => (nrm (rankOf x.1.1) x.2.2).map (fun a => (a, ((1, 0) : ℕ × ℕ))) := Primrec.list_map L' a.to₂
  exact Primrec.list_flatMap Primrec.snd (Primrec.ite (pr_eq (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) m (Primrec.const [])).to₂

theorem hc_primrec : Primrec hc := Primrec.ite (pr_eq Primrec.fst (Primrec.const 0)) ((Primrec.const 0).pair (Primrec.succ.comp Primrec.snd)) Primrec.id

theorem chkM_primrec : PrimrecPred chkM := by
  have pg : Primrec₂ (grd lowm) := grd_primrec lowm_primrec
  have c := cdp_primrec pg
  have cb : Primrec₂ fun (P : Nam) (i : ℕ) => (cdp (grd lowm) P i).map hc := Primrec.list_map c (hc_primrec.comp Primrec.snd).to₂
  refine PrimrecPred.and ?_ ?_
  · refine pr_all (P := fun (P : Nam) p => le2 lx ((cdp (grd lowm) P p.1).map hc) (cdp (grd lowm) P p.2) = true ∧ le2 lx (cdp (grd lowm) P p.2) ((cdp (grd lowm) P p.1).map hc) = true) Primrec.snd ?_
    have x1 : Primrec fun x : Nam × (ℕ × ℕ) => (cdp (grd lowm) x.1 x.2.1).map hc := cb.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have x2 : Primrec fun x : Nam × (ℕ × ℕ) => cdp (grd lowm) x.1 x.2.2 := c.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
    exact (Primrec.eq.comp (le2x_primrec.comp x1 x2) (Primrec.const true)).and (Primrec.eq.comp (le2x_primrec.comp x2 x1) (Primrec.const true))
  · refine pr_all_lt (P := fun (P : Nam) j => (∀ a ∈ nrm (rankOf P.1) j, grd lowm P a ≠ (0, 0)) → ∃ p ∈ P.2, p.2 = j) (Primrec.fst.comp Primrec.fst) ?_
    have n : Primrec fun x : Nam × ℕ => nrm (rankOf x.1.1) x.2 := nrm_primrec.comp (rankOf_primrec.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have w : Primrec fun z : (Nam × ℕ) × ℕ => grd lowm z.1.1 z.2 := pg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have w' : PrimrecPred fun z : (Nam × ℕ) × ℕ => grd lowm z.1.1 z.2 ≠ (0, 0) := (Primrec.eq.comp w (Primrec.const (0, 0))).not
    have l : Primrec fun x : Nam × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
    have a : Primrec fun z : (Nam × ℕ) × (ℕ × ℕ) => z.2.2 := Primrec.snd.comp Primrec.snd
    have b : Primrec fun z : (Nam × ℕ) × (ℕ × ℕ) => z.1.2 := Primrec.snd.comp Primrec.fst
    have ab : PrimrecPred fun z : (Nam × ℕ) × (ℕ × ℕ) => z.2.2 = z.1.2 := pr_eq a b
    exact pr_imp (pr_all (P := fun (x : Nam × ℕ) (a : ℕ) => grd lowm x.1 a ≠ (0, 0)) n w') (pr_ex (P := fun (x : Nam × ℕ) (p : ℕ × ℕ) => p.2 = x.2) l ab)

theorem mvo_mul : mvo.{u} 0 (bar Nat.succ) = fun x => ω * x := by
  rw [← mv_mul]; rfl

/-- Every code is below ω^ω². -/
theorem codes_lt (l : List (ℕ × ℕ)) : sm (ph qn.{u}) l < ω ^ (ω * ω : Ordinal.{u}) := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons a l ih =>
    refine (isPrincipal_add_omega0_opow _) ?_ ih
    refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
    have : ph qn.{u} a < ph qn.{u} (a.1+1, 0) := (ph_lt qn_strict).mpr (by simp [lx])
    refine this.trans_le ?_
    simp only [ph, qn, Nat.cast_zero, add_zero]
    exact mul_le_mul_right (natCast_lt_omega0 _).le _

/-- **The level of the closed sets of ξ ↦ ω·ξ passes the five parts.** -/
theorem mul_passes : (rep fun x : Ordinal.{u} => ω * x).Passes := by
  rw [← mvo_mul]
  refine Level.passes_of (fun (α : Ordinal.{u}) => ?_) (prog_uniform qn_strict (grd_primrec lowm_primrec) cand_mul) (rep_recover (mvo_strict 0 bs_strict))
  refine prog_occ qn_strict (grd_primrec lowm_primrec) chkM_primrec cand_mul α ?_
  rcases le_or_gt (ω ^ (ω * ω : Ordinal.{u})) α with h | h
  · exact Or.inr fun l => (codes_lt l).trans_le h
  · left
    obtain ⟨A, -, rfl⟩ := exists_nf α
    have : ∀ e ∈ A, ∃ i, qn.{u} i = e / ω := fun e he => by
      have l : e < ω * ω := by
        refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ h)
        obtain ⟨s, t, rfl⟩ := List.append_of_mem he
        rw [smA_app]
        exact le_trans (le_self_add (a := ω ^ (id e))) (le_add_self)
      obtain ⟨n, hn⟩ := lt_omega0.mp ((lt_mul_iff_div_lt omega0_ne_zero).mp l)
      exact ⟨n, hn.symm⟩
    obtain ⟨l, rfl⟩ := codes this
    exact ⟨l, by rw [sm_map]; rfl⟩

/-- **In a world ≤ ω^ω each pattern has at most one copy.** -/
theorem mul_rigid {α : Ordinal.{u}} (hα : α ≤ ω ^ (ω : Ordinal.{u})) (P : (rep fun x : Ordinal.{u} => ω * x).Pat)
    (x y : Fin ((rep fun x : Ordinal.{u} => ω * x).size P) → Iio α) (hx : (rep _).Copy P α x) (hy : (rep _).Copy P α y) : x = y := by
  have hx : CopyE (fun x : Ordinal.{u} => ω * x) P.1 x := hx
  have hy : CopyE (fun x : Ordinal.{u} => ω * x) P.1 y := hy
  rw [← mvo_mul] at hx hy
  obtain ⟨V, hV, eV⟩ := (copyE_val P.2 _).mp hx
  obtain ⟨W, hW, eW⟩ := (copyE_val P.2 _).mp hy
  have key {V : ℕ → Ordinal.{u}} {x : Fin P.1.1.1 → Iio α} (hV : Val (mvo 0 (bar Nat.succ)) P.1 V) (eV : ∀ i : Fin P.1.1.1, (x i : Ordinal.{u}) = plc V (rankOf P.1.1) i.val)
      {a : ℕ} (ha : a < top (rankOf P.1.1)) : V a = a := by
    obtain ⟨s, hs, h1, -⟩ := last_place P.2 hV ha
    have : V a < ω := by
      refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ (((x ⟨s+1, hs⟩).2 : (x ⟨s+1, hs⟩ : Ordinal.{u}) < α).trans_le hα))
      rw [eV]
      have m : a ∈ (rankOf P.1.1).take (s+1) := nm_mem (lt := nl) (P := fun a => a ∈ (rankOf P.1.1).take (s+1)) (l := (rankOf P.1.1).take (s+1)) (fun _ h => h) a h1
      change _ ≤ sm V ((rankOf P.1.1).take (s+1))
      obtain ⟨u, t, e⟩ := List.append_of_mem m
      rw [e, smA_app]
      exact le_trans (le_self_add (a := ω ^ (V a))) (le_add_self)
    obtain ⟨n, hn⟩ := lt_omega0.mp this
    rw [hn, mul_fixed P.2 hV n a ha hn]
  funext i
  refine Subtype.ext ?_
  rw [eV, eW]
  exact plc_congr (fun a ha => (key hV eV ha).trans (key hW eW ha).symm) i.val

end LogicUnity.CrossRepo.MainBenchMrp

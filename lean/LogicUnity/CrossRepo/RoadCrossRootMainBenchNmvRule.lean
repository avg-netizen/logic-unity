import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvLevel

/-!
# The movers with a rule on exponents

`nmv b h` = `fam (mv b h)`: the map ω^a + ω^c + … ↦ ω^(b 0) + … + ω^(h a) + ω^(h c) + …, for a strictly increasing h : ℕ → ℕ, with h as the identity from ω on.

* `nmv_least`: **every pattern that occurs has a least copy**, for every h, computable or not; so all worlds agree (`nmv_agree`).
* `nmv_uniform`, `nmv_occ`: for computable h one program compares the names, and in each world it is decidable which patterns occur.
* `nmv_compare_iff`: **for α ≥ ω^ω the names can be compared by a program iff h is computable**; `nmv_passes_iff`: **the level passes the five parts iff h is computable.**
* `exists_not_computable`: some strictly increasing h is not computable.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt ltG_primrec put_primrec)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ cast_strict lnorm lnorm_spec exists_sum nl right_nl)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

/-- **The level of the rule h and the list b.** -/
noncomputable abbrev nmv (b : List ℕ) (h : ℕ → ℕ) : Level.{u+1, u+1} := fam (mv.{u} b h)

/-- The system of a pattern. -/
noncomputable def sysP (b : List ℕ) (P : Nam) : Sys := sysOf (lnorm b) (rankOf P.1, P.2)

section
variable {b : List ℕ} {h : ℕ → ℕ} (hh : StrictMono h) {α : Ordinal.{u}}

theorem iio_lt (z : Iio α) : (z : Ordinal.{u}) < α := z.2

/-- Copies by exponents. -/
theorem copyN_iff {S : Ordinal.{u} → Ordinal.{u}} {P : Nam} (g : GoodN P) {e : List ℕ} (r : Rank P.1 e) (x : Fin P.1.1 → Iio α) :
    CopyN S P x ↔ ∃ V : ℕ → Ordinal.{u}, StrictMono V ∧ (∀ p ∈ P.2, S (plc V e p.1) = plc V e p.2) ∧ ∀ i : Fin P.1.1, (x i : Ordinal.{u}) = plc V e i.val := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨V, hV, E⟩ := (copyz_iff g.1 r x).mp h1
    refine ⟨V, hV, fun p hp => ?_, E⟩
    have := h2 ⟨p.1, (g.2 p hp).1⟩ ⟨p.2, (g.2 p hp).2⟩ hp
    rwa [E, E] at this
  · rintro ⟨V, hV, H, E⟩
    exact ⟨(copyz_iff g.1 r x).mpr ⟨V, hV, E⟩, fun i j m => by rw [E, E]; exact H _ m⟩

include hh

/-- **The copies are the solutions of the system.** -/
theorem copy_sol {P : Nam} (g : GoodN P) (x : Fin P.1.1 → Iio α) : CopyN (mv b h) P x ↔ ∃ V : ℕ → Ordinal.{u}, StrictMono V ∧ SolO (bar h) (sysP b P) V ∧
    ∀ i : Fin P.1.1, (x i : Ordinal.{u}) = plc V (rankOf P.1) i.val := by
  rw [copyN_iff g (rankOf_spec g.1)]
  refine exists_congr fun V => and_congr_right fun hV => and_congr_left fun _ => ?_
  exact (sys_iff (bar_strict hh) hV b _ _).symm

/-- **The least solution gives the least copy.** -/
theorem least_of {P : (nmv.{u} b h).Pat} {V : ℕ → Ordinal.{u}} (sV : SolO (bar h) (sysP b P.1) V)
    (lV : ∀ W, SolO (bar h) (sysP b P.1) W → ∀ i < (sysP b P.1).1, V i ≤ W i) :
    (∀ α : Ordinal.{u}, (nmv b h).Occurs P α → ∃ c : Fin ((nmv b h).size P) → Iio α, (nmv b h).LeastCopy P α c ∧ ∀ i, (c i : Ordinal.{u}) = plc V (rankOf P.1.1) i.val) ∧
    ∀ α : Ordinal.{u}, (nmv b h).Occurs P α ↔ ∀ i < P.1.1.1, plc V (rankOf P.1.1) i < α := by
  obtain ⟨V', hV', E⟩ := exists_strict _ V sV.1
  have sV' := solo_congr (fun i hi => (E i hi).symm) sV
  have e (i : ℕ) : plc V (rankOf P.1.1) i = plc V' (rankOf P.1.1) i := plc_congr (fun i hi => (E i hi).symm) i
  have below {α : Ordinal.{u}} {x : Fin P.1.1.1 → Iio α} (hx : CopyN (mv b h) P.1 x) (i : Fin P.1.1.1) : plc V (rankOf P.1.1) i.val ≤ x i := by
    obtain ⟨W, hW, sW, EW⟩ := (copy_sol hh P.2 x).mp hx
    rw [EW, e]
    exact sm_le_sm hV' hW fun a ha => by
      have := lt_top (List.mem_of_mem_take ha)
      rw [E a this]; exact lV W sW a this
  have mk {α : Ordinal.{u}} (H : ∀ i : Fin P.1.1.1, plc V (rankOf P.1.1) i.val < α) : CopyN (mv b h) P.1 fun i => (⟨plc V (rankOf P.1.1) i.val, H i⟩ : Iio α) :=
    (copy_sol hh P.2 _).mpr ⟨V', hV', sV', fun i => e i.val⟩
  constructor
  · rintro α ⟨x, hx⟩
    have H (i : Fin P.1.1.1) : plc V (rankOf P.1.1) i.val < α := (below hx i).trans_lt (iio_lt (α := α) (x i))
    exact ⟨_, ⟨mk H, fun d hd i => below hd i⟩, fun _ => rfl⟩
  · intro α
    constructor
    · rintro ⟨x, hx⟩ i hi
      exact (below hx ⟨i, hi⟩).trans_lt (iio_lt (α := α) (x ⟨i, hi⟩))
    · intro H; exact ⟨_, mk fun i => H i.val i.2⟩

theorem sol_of_occurs {P : (nmv.{u} b h).Pat} (o : (nmv b h).Occurs P α) : ∃ V : ℕ → Ordinal.{u}, SolO (bar h) (sysP b P.1) V := by
  obtain ⟨x, hx⟩ := o
  obtain ⟨V, -, sV, -⟩ := (copy_sol hh P.2 x).mp hx
  exact ⟨V, sV⟩

/-- **Every pattern that occurs has a least copy**, with no condition on h except that it increases. -/
theorem nmv_least (α : Ordinal.{u}) : (nmv.{u} b h).Least α := by
  intro P o
  obtain ⟨V, sV, lV⟩ := solo_least (bar_strict hh) (sol_of_occurs hh o)
  obtain ⟨c, hc, -⟩ := (least_of hh sV lV).1 α o
  exact ⟨c, hc⟩

/-- **All worlds agree.** -/
theorem nmv_agree (α β : Ordinal.{u}) : (nmv.{u} b h).Agree α β := (fam_agree_iff _).mpr (nmv_least hh) α β

end

/-! ### Codes of the values -/

/-- The number n codes n/2 or ω + n/2. -/
noncomputable def ev (n : ℕ) : Ordinal.{u} := if n % 2 = 0 then ((n / 2 : ℕ) : Ordinal.{u}) else ω + ((n / 2 : ℕ) : Ordinal.{u})

/-- The order of the codes. -/
def ct (a b : ℕ) : Bool := decide (a % 2 < b % 2 ∨ (a % 2 = b % 2 ∧ a / 2 < b / 2))

theorem ct_right : Right ct ev.{u} fun _ => True := by
  intro a b _ _
  rw [ct, decide_eq_true_iff, ev, ev]
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb]
  · simp only [lt_irrefl, true_and, false_or, if_true]; exact Nat.cast_lt.symm
  · simpa using (natCast_lt_omega0 (a/2)).trans_le le_self_add
  · simpa using (natCast_lt_omega0 (b/2)).le.trans le_self_add
  · simp only [lt_irrefl, true_and, false_or, one_ne_zero, if_false, add_lt_add_iff_left]; exact Nat.cast_lt.symm

theorem ct_primrec : Primrec₂ ct := by
  have a : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have b : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have two : Primrec fun _ : ℕ × ℕ => 2 := Primrec.const 2
  exact ((pr_lt (Primrec.nat_mod.comp a two) (Primrec.nat_mod.comp b two)).or ((pr_eq (Primrec.nat_mod.comp a two) (Primrec.nat_mod.comp b two)).and
    (pr_lt (Primrec.nat_div.comp a two) (Primrec.nat_div.comp b two)))).decide

theorem le2_primrec : Primrec₂ (le2 ct) := by
  have n : Primrec (nm ct) := Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × List ℕ) => MainMeasSum.put ct p.1 p.2) Primrec.id (Primrec.const [])
    ((put_primrec ct_primrec).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.not.comp ((ltG_primrec ct_primrec).comp (n.comp Primrec.snd) (n.comp Primrec.fst))

theorem le2_ev (l l' : List ℕ) : le2 ct l l' = true ↔ sm ev.{u} l ≤ sm ev l' := le2_iff ct_right (fun _ _ => trivial) fun _ _ => trivial

/-- The code of the exponent a. -/
def cod (r : ℕ × List ℕ) (a : ℕ) : ℕ := if a < r.1 then 2 * r.2.getD a 0 else 2 * (a - r.1) + 1

theorem ev_cod (r : ℕ × List ℕ) (a : ℕ) : ev.{u} (cod r a) = join r.1 (fun i => r.2.getD i 0) a := by
  rw [cod, join]
  split_ifs with l
  · rw [ev, if_pos (by omega), Nat.mul_div_cancel_left _ (by omega)]
  · rw [ev, if_neg (by omega), show (2 * (a - r.1) + 1) / 2 = a - r.1 by omega]

/-- The code of the place i. -/
def plv (r : ℕ × List ℕ) (e : List ℕ) (i : ℕ) : List ℕ := (e.take i).map (cod r)

theorem ev_plv (r : ℕ × List ℕ) (e : List ℕ) (i : ℕ) : sm ev.{u} (plv r e i) = plc (join r.1 fun i => r.2.getD i 0) e i := by
  rw [plv, sm_map]; exact sm_congr fun a _ => ev_cod r a

theorem plv_primrec : Primrec fun x : (ℕ × List ℕ) × List ℕ × ℕ => plv x.1 x.2.1 x.2.2 := by
  refine Primrec.list_map (Primrec.list_take.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)) ?_
  have a : Primrec fun y : ((ℕ × List ℕ) × List ℕ × ℕ) × ℕ => y.2 := Primrec.snd
  have r : Primrec fun y : ((ℕ × List ℕ) × List ℕ × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
  have two : Primrec fun _ : ((ℕ × List ℕ) × List ℕ × ℕ) × ℕ => 2 := Primrec.const 2
  exact (Primrec.ite (pr_lt a (Primrec.fst.comp r)) (Primrec.nat_mul.comp two (pr_get (Primrec.snd.comp r) a))
    (Primrec.succ.comp (Primrec.nat_mul.comp two (Primrec.nat_sub.comp a (Primrec.fst.comp r))))).to₂

/-- A test for all values. -/
theorem vals_primrec {A : Type*} [Primcodable A] {D : A → Dat} {r : A → ℕ × List ℕ} (hD : Primrec D) (hr : Primrec r) {T : List ℕ → Prop} (pT : PrimrecPred T) :
    PrimrecPred fun x => ∀ i < (D x).1, T (plv (r x) (rankOf (D x)) i) := by
  have e : Primrec fun y : A × ℕ => rankOf (D y.1) := rankOf_primrec.comp (hD.comp Primrec.fst)
  have m : Primrec fun y : A × ℕ => plv (r y.1) (rankOf (D y.1)) y.2 := plv_primrec.comp ((hr.comp Primrec.fst).pair (e.pair Primrec.snd))
  exact pr_all_lt (P := fun (x : A) i => T (plv (r x) (rankOf (D x)) i)) (Primrec.fst.comp hD) (pT.comp m)

/-- Every ordinal below ω^(ω+ω) has a code. -/
theorem exists_ev {x : Ordinal.{u}} (hx : x < ω ^ ((ω : Ordinal.{u}) + ω)) : ∃ l : List ℕ, sm ev l = x := by
  obtain ⟨L, rfl⟩ := exists_sum x
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a L ih =>
    have h1 : ω ^ a < ω ^ ((ω : Ordinal.{u}) + ω) := lt_of_le_of_lt (show ω ^ a ≤ sm id (a :: L) from le_self_add) hx
    have h2 : sm id L < ω ^ ((ω : Ordinal.{u}) + ω) := lt_of_le_of_lt (show sm id L ≤ sm id (a :: L) from le_add_self) hx
    obtain ⟨l, hl⟩ := ih h2
    have h1 := (opow_lt_opow_iff_right one_lt_omega0).mp h1
    obtain ⟨n, hn⟩ : ∃ n, ev.{u} n = a := by
      rcases lt_or_ge a ω with h | h
      · obtain ⟨n, rfl⟩ := lt_omega0.mp h
        exact ⟨2 * n, by rw [ev, if_pos (by omega), Nat.mul_div_cancel_left _ (by omega)]⟩
      · obtain ⟨d, rfl⟩ := exists_add_of_le h
        obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left _).mp h1)
        exact ⟨2 * n + 1, by rw [ev, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]⟩
    exact ⟨n :: l, by rw [sm, sm, hl, hn]; rfl⟩

theorem ev_lt (l : List ℕ) : sm ev.{u} l < ω ^ ((ω : Ordinal.{u}) + ω) := by
  refine sm_lt ct_right fun a _ => ?_
  rw [ev]
  split_ifs
  · exact (natCast_lt_omega0 _).trans_le le_self_add
  · exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)

/-! ### Programs for computable h -/

section
variable (b : List ℕ) {h : ℕ → ℕ}

theorem sysP_primrec : letI := namCode; Primrec fun P : {P : Nam // GoodN P} => sysP b P.1 := by
  letI := namCode
  exact (sysOf_primrec _).comp ((rankOf_primrec.comp (Primrec.fst.comp nval_primrec)).pair (Primrec.snd.comp nval_primrec))

/-- What the program finds. -/
theorem nmv_prog (hh : StrictMono h) (ch : Computable h) : letI := namCode; ∃ G : {P : Nam // GoodN P} → Option (ℕ × List ℕ), Computable G ∧ ∀ P : (nmv.{u} b h).Pat,
    (∀ α : Ordinal.{u}, (nmv b h).Occurs P α → ∃ r, G P = some r) ∧ ∀ r, G P = some r →
      (∀ α : Ordinal.{u}, (nmv b h).Occurs P α → ∃ c : Fin ((nmv b h).size P) → Iio α, (nmv b h).LeastCopy P α c ∧ ∀ i, (c i : Ordinal.{u}) = sm ev (plv r (rankOf P.1.1) i.val)) ∧
      ∀ α : Ordinal.{u}, (nmv b h).Occurs P α ↔ ∀ i < P.1.1.1, sm ev (plv r (rankOf P.1.1) i) < α := by
  letI := namCode
  obtain ⟨G, cG, H⟩ := solo_prog.{u} hh ch (top (lnorm b))
  refine ⟨fun P => G (sysP b P.1), cG.comp (sysP_primrec b).to_comp, fun P => ?_⟩
  obtain ⟨h1, h2⟩ := H (sysP b P.1) (sysOf_low _ _)
  refine ⟨fun α o => h1 (sol_of_occurs hh o), fun r hr => ?_⟩
  obtain ⟨sV, lV⟩ := h2 r hr
  simp only [ev_plv]
  exact least_of hh sV lV

/-- **One program compares the names in all worlds.** -/
theorem nmv_uniform (hh : StrictMono h) (ch : Computable h) : (nmv.{u} b h).Uniform := by
  letI := namCode
  obtain ⟨G, cG, H⟩ := nmv_prog.{u} b hh ch
  let N (n : {P : Nam // GoodN P} × ℕ) : List ℕ := Option.casesOn (G n.1) [] fun r => plv r (rankOf n.1.1.1) n.2
  have cN : Computable N := by
    refine Computable.option_casesOn (cG.comp Computable.fst) (Computable.const []) ?_
    have e : Primrec fun x : ({P : Nam // GoodN P} × ℕ) × (ℕ × List ℕ) => rankOf x.1.1.1.1 := rankOf_primrec.comp (Primrec.fst.comp (nval_primrec.comp (Primrec.fst.comp Primrec.fst)))
    exact (plv_primrec.comp (Primrec.snd.pair (e.pair (Primrec.snd.comp Primrec.fst)))).to_comp.to₂
  refine ⟨fun p => le2 ct (N p.1) (N p.2), le2_primrec.to_comp.comp (cN.comp Computable.fst) (cN.comp Computable.snd), fun (α : Ordinal.{u}) P Q o o' => ?_⟩
  obtain ⟨r, hr⟩ := (H P).1 α o
  obtain ⟨r', hr'⟩ := (H Q).1 α o'
  obtain ⟨c, hc, ec⟩ := ((H P).2 r hr).1 α o
  obtain ⟨d, hd, ed⟩ := ((H Q).2 r' hr').1 α o'
  refine ⟨c, d, hc, hd, fun i j => ?_⟩
  have e1 : N (P, i.val) = plv r (rankOf P.1.1) i.val := by simp only [N, hr]
  have e2 : N (Q, j.val) = plv r' (rankOf Q.1.1) j.val := by simp only [N, hr']
  dsimp only
  rw [e1, e2, le2_ev.{u}, ← ec, ← ed]
  exact Subtype.coe_le_coe

theorem vals_test {T : List ℕ → Prop} (pT : PrimrecPred T) : letI := namCode; ∃ V : {P : Nam // GoodN P} × (ℕ × List ℕ) → Bool, Computable V ∧
    ∀ P r, V (P, r) = true ↔ ∀ i < P.1.1.1, T (plv r (rankOf P.1.1) i) := by
  letI := namCode
  have D : Primrec fun x : {P : Nam // GoodN P} × (ℕ × List ℕ) => x.1.1.1 := Primrec.fst.comp (nval_primrec.comp Primrec.fst)
  have r : Primrec fun x : {P : Nam // GoodN P} × (ℕ × List ℕ) => x.2 := Primrec.snd
  obtain ⟨_, k⟩ := vals_primrec D r pT
  exact ⟨_, k.to_comp, fun P r => decide_eq_true_iff⟩

/-- **In every world it is decidable which patterns occur.** -/
theorem nmv_occ (hh : StrictMono h) (ch : Computable h) (α : Ordinal.{u}) : (nmv.{u} b h).Occ α := by
  classical
  letI := namCode
  obtain ⟨G, cG, H⟩ := nmv_prog.{u} b hh ch
  -- the test for the values
  obtain ⟨T, pT, hT⟩ : ∃ T : List ℕ → Prop, PrimrecPred T ∧ ∀ l, T l ↔ sm ev l < α := by
    by_cases a : ω ^ ((ω : Ordinal.{u}) + ω) ≤ α
    · exact ⟨fun _ => True, (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp, fun l => iff_of_true trivial ((ev_lt l).trans_le a)⟩
    · obtain ⟨A, rfl⟩ := exists_ev (not_le.mp a)
      refine ⟨fun l => ¬ le2 ct A l = true, (Primrec.eq.comp (le2_primrec.comp (Primrec.const A) Primrec.id) (Primrec.const true)).not, fun l => ?_⟩
      change ¬ (le2 ct A l = true) ↔ _
      rw [le2_ev.{u}, not_le]
  obtain ⟨V, cV, hV⟩ := vals_test pT
  refine computablePred_of (f := fun P => Option.casesOn (G P) false fun r => V (P, r)) ?_ fun P => ?_
  · refine Computable.option_casesOn cG (Computable.const false) ?_
    exact cV.to₂
  · cases hr : G P with
    | none =>
      refine iff_of_false (by simp) fun o => ?_
      obtain ⟨r, e⟩ := (H P).1 α o
      rw [hr] at e; exact absurd e (by simp)
    | some r =>
      dsimp only
      rw [hV, ((H P).2 r hr).2 α]
      exact forall₂_congr fun i _ => hT _

/-- **For computable h the level passes the five parts.** -/
theorem nmv_passes (hh : StrictMono h) (ch : Computable h) : (nmv.{u} b h).Passes :=
  Level.passes_of (nmv_occ b hh ch) (nmv_uniform b hh ch) (fam_recover _)

end

end LogicUnity.CrossRepo.MainBenchMrp

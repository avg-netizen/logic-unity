import LogicUnity.CrossRepo.DeepTermCompare4
import LogicUnity.CrossRepo.ThresholdGeneral

/-! # Forests after a copy forest: symbolic states over a section base

After a copy forest with state `st` (`DeepTermCompare4.CS`) the forest operator `h` sits
over the section `Φ = A (Kst st)` (the closed coordinates followed by `e+1` zeros):

* limit count (`st.β = none`): `h` is the next-value operator `L Φ 0` of `Φ`;
* successor count: `h` calibrates an `f` with `deriv f = Φ` (`block_succ`).

(`cs_base`.) The forest elements that may follow (nodes, markers with node-only bodies)
are handled by the general threshold calculus of `ThresholdGeneral`. The states (`FB`):

* `G`: the copy-forest operator `h` itself;
* `T o τ c`: `Tf Φ o τ c = x ↦ Hier (L Φ o) c (max x τ)` (now with `o = 0` allowed);
* `P o τ c k`: `MH (Tf Φ o τ c) (k+1)`, a pending run;
* `Pb k`: `MH h (k+1)`, a pending run directly on a successor copy block (its marker agrees
  with `D Φ` only above `0`, `ThresholdGeneral.thr_of_cal`).

Every level operator `L Φ o` is the next-value operator of a finitary Veblen section
`A (Ko st o)` (`veb_Ko`), so `Hier (L Φ o) c y` is computable (`hstep`, from
`DeepTermCompare4Next`'s `iotaK`/`normA`). Transitions: `FB.add` (a node), `FB.mark` (a
marker with a node-only body), `FB.apply` (a unit); specs `FB.add_spec`, `FB.mark_spec`,
`FB.apply_spec`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare5

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 (NextRange not_limit_succ)
open LogicUnity.Lanes.AstraA6 (EpsilonBase)
open LogicUnity.CrossRepo.FiniteArityVeblen (V Sec)
open LogicUnity.CrossRepo.VeblenLink (Base base_cal sec_base Sec_eq_rh block_limit)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code plus power pred1 good_zero eval_zero
  power_spec plus_spec pred1_spec)
open LogicUnity.CrossRepo.DeepTermCompare4 (A KOK nextK nextK_spec iotaK iotaK_spec normA
  normA_spec A_normal strip strip_spec secA epsA CS CInv cinv_apply)
open LogicUnity.CrossRepo.DeepTermCompare3 (natC natC_spec cmax cmax_spec power_ne_zero
  eval_ne_zero ne_zero_of_eval pow_pred one_add_nat)
open LogicUnity.CrossRepo.ThresholdGeneral

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. A successor block calibrates a base whose derivative is the new section -/

open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4 in
theorem block_succ {Φ g : Op} (hΦ : EpsilonBase Φ) (h : Base Φ g) (e : ℕ) (β : O) :
    ∃ f, Calibrates f (it (B (e+1)) (β+1) g) ∧ deriv f = Sec (e+1) Φ (β+1) := by
  obtain ⟨f, g', c, hf, ef, -, hit⟩ := base_cal hΦ h
  rw [hit e (β+1) (by simp)]
  refine ⟨Lv (Sd e) f (β+1), ?_, ?_⟩
  · have cal := (calibrationG (good_all e) c (β+1)).1
    have w : wrkG (B (e+1)) g' (β+1) = it (B (e+1)) (β+1) g' := by
      unfold wrkG; rw [if_neg (not_limit_succ β)]
    rwa [w] at cal
  · rw [deriv_Lv_succ e hf β, ← Sec_eq_rh hf.normal hf.positive, sec_base hf ef e (by simp)]

/-! ## 2. The section base of a copy-forest state -/

/-- Closed coordinates, padding, and the count of the open block. -/
def Pre (st : CS) : List Code := st.P ++ List.replicate (st.r - (st.e+2)) .zero ++ [st.α]

/-- The section the copy-forest operator sits over. -/
def Kst (st : CS) : List Code := Pre st ++ List.replicate (st.e+1) .zero

/-- The coordinates of level `o` over that section. -/
def Ko (st : CS) (o : Code) : List Code := Pre st ++ List.replicate st.e .zero ++ [o]

theorem sec_Kst (st : CS) (h : st.e + 2 ≤ st.r) :
    Sec (st.e+1) (A (st.P ++ List.replicate st.r .zero)) (cv st.α) = A (Kst st) := by
  rw [secA st.P (r := st.r) (e := st.e+1) h st.α]
  simp [Kst, Pre, List.append_assoc]

theorem veb_Ko (st : CS) (o : Code) : veblenWith (A (Kst st)) (cv o) = A (Ko st o) := by
  have h := secA (Pre st) (r := st.e+1) (e := 0) (by omega) o
  simp only [Nat.add_sub_cancel, List.replicate_zero] at h
  exact h

theorem Ko_good {st : CS} {h : O → O} (H : CInv st h) {o : Code} (ho : o.Good) :
    ∀ k ∈ Ko st o, k.Good := by
  obtain ⟨hP, -, hα, -⟩ := H
  intro k hk
  simp only [Ko, Pre, List.mem_append, List.mem_replicate, List.mem_singleton] at hk
  rcases hk with (((hk | ⟨-, rfl⟩) | rfl) | ⟨-, rfl⟩) | rfl
  · exact hP k hk
  · exact good_zero
  · exact hα
  · exact good_zero
  · exact ho

theorem Ko_nz {st : CS} {h : O → O} (H : CInv st h) (o : Code) : ∃ k ∈ Ko st o, k ≠ .zero :=
  ⟨st.α, by simp [Ko, Pre], H.2.2.2.1⟩

theorem L_next (st : CS) (o : Code) :
    NextRange (A (Ko st o)) (L (A (Kst st)) (cv o)) := by
  have h := L_spec (epsA (Kst st)) (cv o)
  rwa [veb_Ko] at h

/-- The base facts a tail state needs. -/
structure BaseOK (Φ h : O → O) (lim : Bool) : Prop where
  eps : EpsilonBase Φ
  lim_eq : lim = true → h = L Φ 0
  cal : lim = false → ∃ f, Calibrates f h ∧ deriv f = Φ

theorem BaseOK.exp {Φ h : O → O} {lim : Bool} (B : BaseOK Φ h lim) : ∀ x, x < h x := by
  cases lim with
  | true => rw [B.lim_eq rfl]; exact L_exp B.eps 0
  | false => obtain ⟨f, c, -⟩ := B.cal rfl; exact c.expansive

/-- **The base of a copy-forest state.** -/
theorem cs_base {st : CS} {h : O → O} (H : CInv st h) :
    BaseOK (A (Kst st)) h st.β.isNone := by
  obtain ⟨hP, hr, hα, hα0, hβ, hβ', g, hg, rfl⟩ := H
  refine ⟨epsA _, fun hn => ?_, fun hn => ?_⟩
  · have nr := block_limit (epsA _) hg st.e (hβ' (Option.isNone_iff_eq_none.1 hn))
    rw [sec_Kst st hr] at nr
    rw [eq_nxt A_normal nr, L, veblenWith_zero]
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (by simpa using hn)
    obtain ⟨-, e⟩ := hβ b hb
    obtain ⟨f, c, hd⟩ := block_succ (epsA _) hg st.e (cv b)
    rw [← e, sec_Kst st hr] at hd
    rw [e]
    exact ⟨f, c, hd⟩

/-! ## 3. The computable row: `Hier` of a next-value operator -/

/-- `Hier h c y` for the next-value operator `h` of `A K`. -/
def hstep (K : List Code) (c y : Code) : Code :=
  if c = .zero then nextK (strip K) y else normA (strip K) (plus (iotaK (strip K) y) (power c))

theorem hstep_spec {K : List Code} (hg : ∀ k ∈ K, k.Good) (hz : ∃ k ∈ K, k ≠ .zero)
    {c y : Code} (hc : c.Good) (hy : y.Good) {h : O → O} (hh : NextRange (A K) h) :
    (hstep K c y).Good ∧ cv (hstep K c y) = Hier h (cv c) (cv y) := by
  obtain ⟨k, e⟩ := strip_spec K hg hz
  have hh' : NextRange (A (strip K)) h := by rw [e]; exact hh
  obtain ⟨gi, lt, least⟩ := iotaK_spec k hy
  have hι : A (strip K) (cv (iotaK (strip K) y)) = h (cv y) := by
    have m : IsLeast {z | cv y < z ∧ z ∈ Set.range (A (strip K))}
        (A (strip K) (cv (iotaK (strip K) y))) := by
      refine ⟨⟨lt, _, rfl⟩, ?_⟩
      rintro z ⟨hz, x, rfl⟩
      exact A_normal.monotone (least x hz)
    exact m.unique (hh' (cv y))
  unfold hstep
  split
  next c0 =>
    subst c0
    obtain ⟨g, l⟩ := nextK_spec k hy
    exact ⟨g, by rw [eval_zero, Hier_zero]; exact l.unique (hh' _)⟩
  next c0 =>
    obtain ⟨pg, pv⟩ := power_spec hc
    obtain ⟨sg, sv⟩ := plus_spec _ _ gi pg
    obtain ⟨g, v⟩ := normA_spec k sg
    refine ⟨g, ?_⟩
    rw [v, sv, pv, hier_nextRange A_normal hh'
      (Order.one_le_iff_pos.2 (LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_pos_good hc c0)) _ _ hι]

/-! ## 4. Tail states -/

inductive FB
  /-- the copy-forest operator -/
  | G
  /-- `Tf Φ o τ c` -/
  | T (o τ c : Code)
  /-- `MH (Tf Φ o τ c) (k+1)` -/
  | P (o τ c : Code) (k : ℕ)
  /-- `MH h (k+1)` (successor copy block only) -/
  | Pb (k : ℕ)
  deriving Repr

def FB.Good (lim : Bool) : FB → Prop
  | .G => True
  | .T o τ c => o.Good ∧ τ.Good ∧ c.Good
  | .P o τ c _ => o.Good ∧ τ.Good ∧ c.Good
  | .Pb _ => lim = false

noncomputable def FB.sem (Φ h : O → O) : FB → O → O
  | .G => h
  | .T o τ c => Tf Φ (cv o) (cv τ) (cv c)
  | .P o τ c k => MH (Tf Φ (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O)
  | .Pb k => MH h ((k + 1 : ℕ) : O)

/-- A node whose children have value `s` (`k` codes `ω^s`). -/
def FB.add (lim : Bool) : FB → Code → FB
  | .G, k => if lim then .T .zero .zero k else .T .zero .zero (pred1 k)
  | .T o τ c, k => .T o τ (plus c k)
  | .P o τ c j, k => .T (plus o (natC (j + 1))) (cmax τ c) (pred1 k)
  | .Pb j, k => .T (natC (j + 1)) .zero (pred1 k)

/-- A marker whose node-only body has value `v`. -/
def FB.mark (lim : Bool) : FB → Code → FB
  | .G, v => if v = .zero then (if lim then .P .zero .zero .zero 0 else .Pb 0)
      else .T (power v) .zero .zero
  | .T o τ c, v => if v = .zero then .P o τ c 0 else .T (plus o (power v)) (cmax τ c) .zero
  | .P o τ c j, v =>
    if v = .zero then .P o τ c (j + 1) else .T (plus o (power v)) (cmax τ c) .zero
  | .Pb j, v => if v = .zero then .Pb (j + 1) else .T (power v) .zero .zero

/-- The value of a tail operator at `x`. -/
def FB.apply (st : CS) : FB → Code → Code
  | .G, x => st.apply x
  | .T o τ c, x => hstep (Ko st o) c (cmax x τ)
  | .P o τ c 0, x => hstep (Ko st o) (plus c (power x)) (cmax x τ)
  | .P o τ c (j + 1), x =>
    hstep (Ko st (plus o (natC (j + 1)))) (pred1 (power x)) (cmax x (cmax τ c))
  | .Pb 0, x => hstep (Ko st .zero) (pred1 (power x)) x
  | .Pb (j + 1), x => hstep (Ko st (natC (j + 1))) (pred1 (power x)) x

/-! ### Semantic facts -/

theorem Tf_zero_thr {Φ : O → O} (o c : O) : Tf Φ o 0 c = Hier (L Φ o) c := by
  funext x; simp [Tf]

theorem pb_eq {h : O → O} (eh : ∀ x, x < h x) (j : ℕ) :
    MH h ((j + 1 : ℕ) : O) = MH (Delta h) j := by
  rw [← MH_one h, MH_add eh, one_add_nat]

theorem omega_le_opow {v : Code} (hv : v.Good) (h : v ≠ .zero) : (ω : O) ≤ ω ^ cv v := by
  have := opow_le_opow_right omega0_pos
    (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (eval_ne_zero hv h)))
  simpa using this

theorem lim_pow {v : Code} (hv : v.Good) (h : v ≠ .zero) : IsSuccLimit ((ω : O) ^ cv v) :=
  isSuccLimit_opow_left isSuccLimit_omega0 (eval_ne_zero hv h)

section sem
variable {Φ h : O → O} {lim : Bool} (Bs : BaseOK Φ h lim)
include Bs

theorem thr0 (hl : lim = false) : Thr (Delta h) (MH (D Φ) 0) 0 := by
  obtain ⟨f, c, hd⟩ := Bs.cal hl
  rw [MH_zero]; exact thr_of_cal Bs.eps c hd

theorem pb_row (hl : lim = false) (j : ℕ) :
    Hier (MH h ((j + 1 : ℕ) : O)) 1 = Tf Φ ((j + 1 : ℕ) : O) 0 0 := by
  obtain ⟨f, c, hd⟩ := Bs.cal hl
  rw [pb_eq c.expansive, thr_row_L Bs.eps (thr0 Bs hl)
    (fun h => h.ne_bot rfl) j, add_zero, one_add_nat]

theorem pb_limit (hl : lim = false) {l : O} (hl' : IsSuccLimit l) :
    MH h l = Tf Φ l 0 0 := by
  obtain ⟨f, c, hd⟩ := Bs.cal hl
  have l1 : (1 : O) + l = l := one_add_of_omega0_le (omega0_le_of_isSuccLimit hl')
  rw [← l1, ← MH_add c.expansive, MH_one, thr_limit_L Bs.eps (thr0 Bs hl) hl',
    add_zero, l1]

theorem G_limit {l : O} (hl' : IsSuccLimit l) : MH h l = Tf Φ l 0 0 := by
  cases lim with
  | false => exact pb_limit Bs rfl hl'
  | true =>
    have e := limit_markers_gen Bs.eps 0 0 0 hl'
    rw [Tf_zero_thr, Hier_zero, ← Bs.lim_eq rfl, zero_add, max_self] at e
    exact e

theorem FB.add_spec {b : FB} (hb : b.Good lim) {k : Code} (hk : k.Good) (k0 : k ≠ .zero) :
    (b.add lim k).Good lim ∧ (b.add lim k).sem Φ h = Hier (b.sem Φ h) (cv k) := by
  have hΦ := Bs.eps
  obtain ⟨pg, pe, -⟩ := pred1_spec hk k0
  cases b with
  | G =>
    cases lim with
    | true =>
      refine ⟨⟨good_zero, good_zero, hk⟩, ?_⟩
      simp only [FB.add, FB.sem, if_true, eval_zero]
      rw [Tf_zero_thr, Bs.lim_eq rfl]
    | false =>
      obtain ⟨f, c, hd⟩ := Bs.cal rfl
      refine ⟨⟨good_zero, good_zero, pg⟩, ?_⟩
      simp only [FB.add, FB.sem, Bool.false_eq_true, if_false, eval_zero]
      rw [Tf_zero_thr, ← hier_of_cal hΦ c hd, pe]
  | T o τ c =>
    obtain ⟨og, τg, cg⟩ := hb
    obtain ⟨g, e⟩ := plus_spec c k cg hk
    refine ⟨⟨og, τg, g⟩, funext fun x => ?_⟩
    simp only [FB.add, FB.sem]
    rw [hier_Tf_gen hΦ, e]
  | P o τ c j =>
    obtain ⟨og, τg, cg⟩ := hb
    obtain ⟨ng, ne⟩ := plus_spec o (natC (j + 1)) og (natC_spec _).1
    obtain ⟨mg, me⟩ := cmax_spec τg cg
    refine ⟨⟨ng, mg, pg⟩, funext fun x => ?_⟩
    simp only [FB.add, FB.sem]
    rw [← pe, ← Hier_add (lt_MH (Tf_exp hΦ _ _ _) _), pending_row_gen hΦ, hier_Tf_gen hΦ, ne, me,
      (natC_spec _).2, zero_add]
  | Pb j =>
    have hl : lim = false := hb
    refine ⟨⟨(natC_spec _).1, good_zero, pg⟩, funext fun x => ?_⟩
    simp only [FB.add, FB.sem]
    rw [← pe, ← Hier_add (lt_MH Bs.exp _), pb_row Bs hl, hier_Tf_gen hΦ, (natC_spec _).2,
      eval_zero, zero_add]

theorem FB.mark_spec {b : FB} (hb : b.Good lim) {v : Code} (hv : v.Good) :
    (b.mark lim v).Good lim ∧ (b.mark lim v).sem Φ h = MH (b.sem Φ h) (ω ^ cv v) := by
  have hΦ := Bs.eps
  obtain ⟨pg, pv⟩ := power_spec hv
  cases b with
  | G =>
    simp only [FB.mark]
    split
    next h0 =>
      subst h0
      cases lim with
      | true =>
        refine ⟨⟨good_zero, good_zero, good_zero⟩, ?_⟩
        simp only [if_true, FB.sem, eval_zero, opow_zero]
        rw [Tf_zero_thr, Hier_zero, ← Bs.lim_eq rfl]; norm_num
      | false =>
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, if_false, FB.sem, eval_zero, opow_zero]; norm_num
    next h0 =>
      refine ⟨⟨pg, good_zero, good_zero⟩, ?_⟩
      simp only [FB.sem, eval_zero]
      rw [G_limit Bs (lim_pow hv h0), pv]
  | T o τ c =>
    obtain ⟨og, τg, cg⟩ := hb
    simp only [FB.mark]
    split
    next h0 =>
      subst h0
      refine ⟨⟨og, τg, cg⟩, ?_⟩
      simp only [FB.sem, eval_zero, opow_zero]; norm_num
    next h0 =>
      obtain ⟨sg, sv⟩ := plus_spec o (power v) og pg
      obtain ⟨mg, me⟩ := cmax_spec τg cg
      refine ⟨⟨sg, mg, good_zero⟩, ?_⟩
      simp only [FB.sem]
      rw [limit_markers_gen hΦ _ _ _ (lim_pow hv h0), sv, pv, me, eval_zero]
  | P o τ c j =>
    obtain ⟨og, τg, cg⟩ := hb
    simp only [FB.mark]
    split
    next h0 =>
      subst h0
      refine ⟨⟨og, τg, cg⟩, ?_⟩
      simp only [FB.sem, eval_zero, opow_zero]
      rw [MH_add (Tf_exp hΦ _ _ _), ← Nat.cast_succ]
    next h0 =>
      obtain ⟨sg, sv⟩ := plus_spec o (power v) og pg
      obtain ⟨mg, me⟩ := cmax_spec τg cg
      refine ⟨⟨sg, mg, good_zero⟩, ?_⟩
      simp only [FB.sem]
      rw [MH_add (Tf_exp hΦ _ _ _), natCast_add_of_omega0_le (omega_le_opow hv h0),
        limit_markers_gen hΦ _ _ _ (lim_pow hv h0), sv, pv, me, eval_zero]
  | Pb j =>
    simp only [FB.mark]
    split
    next h0 =>
      subst h0
      refine ⟨hb, ?_⟩
      simp only [FB.sem, eval_zero, opow_zero]
      rw [MH_add Bs.exp, ← Nat.cast_succ]
    next h0 =>
      refine ⟨⟨pg, good_zero, good_zero⟩, ?_⟩
      simp only [FB.sem, eval_zero]
      rw [MH_add Bs.exp, natCast_add_of_omega0_le (omega_le_opow hv h0), G_limit Bs (lim_pow hv h0),
        pv]

end sem

theorem FB.apply_spec {st : CS} {h : O → O} (H : CInv st h) {b : FB} (hb : b.Good st.β.isNone)
    {x : Code} (hx : x.Good) :
    (b.apply st x).Good ∧ cv (b.apply st x) = b.sem (A (Kst st)) h (cv x) := by
  have Bs := cs_base H
  have hΦ := Bs.eps
  have HS : ∀ {o : Code}, o.Good → ∀ {c y : Code}, c.Good → y.Good →
      (hstep (Ko st o) c y).Good ∧
        cv (hstep (Ko st o) c y) = Hier (L (A (Kst st)) (cv o)) (cv c) (cv y) :=
    fun ho _ _ hc hy => hstep_spec (Ko_good H ho) (Ko_nz H _) hc hy (L_next st _)
  obtain ⟨cg', ce⟩ := pow_pred hx
  cases b with
  | G => exact cinv_apply H hx
  | T o τ c =>
    obtain ⟨og, τg, cg⟩ := hb
    obtain ⟨mg, me⟩ := cmax_spec hx τg
    obtain ⟨g, e⟩ := HS og cg mg
    refine ⟨g, ?_⟩
    simp only [FB.apply, FB.sem]
    rw [e, me]; rfl
  | P o τ c k =>
    obtain ⟨og, τg, cg⟩ := hb
    cases k with
    | zero =>
      obtain ⟨pg, pv⟩ := power_spec hx
      obtain ⟨sg, se⟩ := plus_spec c (power x) cg pg
      obtain ⟨mg, me⟩ := cmax_spec hx τg
      obtain ⟨g, e⟩ := HS og sg mg
      refine ⟨g, ?_⟩
      simp only [FB.apply, FB.sem]
      rw [e, se, pv, me, zero_add, Nat.cast_one, MH_one]
      show _ = Hier (Tf _ (cv o) (cv τ) (cv c)) (ω ^ cv x) (cv x)
      rw [hier_Tf_gen hΦ]; rfl
    | succ j =>
      obtain ⟨ng, ne⟩ := plus_spec o (natC (j + 1)) og (natC_spec _).1
      obtain ⟨mg, me⟩ := cmax_spec τg cg
      obtain ⟨mg', me'⟩ := cmax_spec hx mg
      obtain ⟨g, e⟩ := HS ng cg' mg'
      refine ⟨g, ?_⟩
      simp only [FB.apply, FB.sem]
      rw [e, me', me, ne, (natC_spec _).2, Nat.cast_succ (j + 1), MH_add_one]
      show _ = Hier (MH (Tf _ (cv o) (cv τ) (cv c)) ((j + 1 : ℕ) : O)) (ω ^ cv x) (cv x)
      rw [← ce, ← Hier_add (lt_MH (Tf_exp hΦ _ _ _) _), pending_row_gen hΦ, hier_Tf_gen hΦ,
        zero_add]
      rfl
  | Pb k =>
    have hl : st.β.isNone = false := hb
    obtain ⟨f, c, hd⟩ := Bs.cal hl
    cases k with
    | zero =>
      obtain ⟨g, e⟩ := HS good_zero cg' hx
      refine ⟨g, ?_⟩
      simp only [FB.apply, FB.sem]
      rw [e, eval_zero, zero_add, Nat.cast_one, MH_one]
      show _ = Hier h (ω ^ cv x) (cv x)
      rw [← ce, hier_of_cal hΦ c hd]
    | succ j =>
      obtain ⟨g, e⟩ := HS (natC_spec (j + 1)).1 cg' hx
      refine ⟨g, ?_⟩
      simp only [FB.apply, FB.sem]
      rw [e, (natC_spec _).2, Nat.cast_succ (j + 1), MH_add_one]
      show _ = Hier (MH h ((j + 1 : ℕ) : O)) (ω ^ cv x) (cv x)
      rw [← ce, ← Hier_add (lt_MH Bs.exp _), pb_row Bs hl, hier_Tf_gen hΦ, zero_add, Tf_zero_thr]

end LogicUnity.CrossRepo.DeepTermCompare5

#print axioms LogicUnity.CrossRepo.DeepTermCompare5.block_succ
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.cs_base
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.hstep_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.FB.add_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.FB.mark_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.FB.apply_spec

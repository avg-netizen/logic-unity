import RoadWeakBaseCvbTree
import LogicUnity.CrossRepo.RoadWeakBaseRcmGood

/-!
# WEAK BASE, covering over any base step, part 2: covering, the order, good pairs, in every model of RCA₀

S, S′ are base steps as in `RoadWeakBaseBatRow`. A *tape over S* is `tap S p`, the stem and the rows of a legal source p; `Rc S U`: U is one. The canonical tapes `Tp S` are among them (`tp_rc`).

* `Cvr S U V`: U and V are the tapes of legal sources p, q over S, and the tree of p embeds in that of q. **`cvr_tap`**: at the tapes of p and q it is `Emb (ts p) (ts q)`, whichever sources are chosen.
* **`cvr_change`**: so covering does not depend on the step. `rLt S`: the order of the tapes over S by the values of the sources; `rLt_change`: it does not depend on the step either; `rLt_tp`: on canonical tapes it is `tLt S`.
* **`cvr_clash`**: if U is covered by V, then V is not before U. `cvr_clash_tp`: the same with `tLt`.
* **`cvr_good`**: KT(Σ) gives good pairs for the tapes over S, `cvr_good_tp` for the canonical ones. **`good_change`**: whether there are good pairs over S does not depend on S (without KT(Σ)).
* `cvr_eps`: over the step ε this is the covering of recognized tapes. `cvr_set`: on the canonical tapes over S covering is a set of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Cvb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd Bat Rco

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {p q r U V W : 𝔐.N} {S S' : Base 𝔐}

/-! ### Sources -/

/-- For each legal source there is one of the same value whose tree `sh` is `ts p`: the one that the parser finds over ε. -/
theorem norm (h : Leg p) : ∃ p', Leg p' ∧ ts p = sh p' ∧ cp 0 p' = cp 0 p := by
  obtain ⟨a, b⟩ := prs_rows h
  have l : Ls (app stm (WeakBase.RR 0 p)) := ls_app ls_stm.1 (Urd.fr_RR _ h 0).1.1
  exact ⟨_, srcT_leg _, (Rco.tree_rows h (srcT_leg _) b.symm).trans (ts_srcT l a), Urd.unique_reading (srcT_leg _) h b⟩
theorem ts_tr (h : Leg p) : Tr sig4 sig4 (ts p) := by obtain ⟨p', -, e, -⟩ := norm h; rw [e]; exact sh_tr _
/-- If the tree of p embeds in that of q, then q is not before p. -/
theorem ts_clash (h : Leg p) (k : Leg q) (e : Emb (ts p) (ts q)) : ¬ sLt q p := by
  obtain ⟨p', -, a, b⟩ := norm h
  obtain ⟨q', -, a', b'⟩ := norm k
  rw [a, a'] at e
  have := cover_clash e
  unfold sLt at this ⊢
  rwa [b, b'] at this
/-- KT(Σ) gives good pairs of legal sources. -/
theorem ts_good (w : KT 𝔐 sig4 sig4) : GoodPairs {p : 𝔐.N | Leg p} fun p q => Emb (ts p) (ts q) := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun p => ts p) (by rdd [fn_ts.app1])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {p : 𝔐.N | Leg p}) (fun p hp => by rw [v]; exact ts_tr hp) F f dom
  exact ⟨i, j, l, by rwa [v, v] at e⟩

/-! ### Tapes over S -/

/-- **The tape of p over S**: the stem, then the rows of p itself (`prt S p` is that of the canonical source of p). -/
noncomputable def tap (S : Base 𝔐) (p : 𝔐.N) : 𝔐.N := app stm (Bat.RR S 0 p)
theorem fn_tap (S : Base 𝔐) : Fn fun v : Fin 1 → 𝔐.N => tap S (v 0) := by unfold tap; rdd [fn_app.app2, (Bat.fn_RR S).app2]
theorem prt_tap (p : 𝔐.N) : Bat.prt S p = tap S (can p) := rfl
theorem tap_iff : tap S p = tap S q ↔ Bat.RR S 0 p = Bat.RR S 0 q := ⟨fun h => app_cl h, fun h => by rw [tap, tap, h]⟩
/-- U is the tape of a legal source over S. -/
def Rc (S : Base 𝔐) (U : 𝔐.N) : Prop := ∃ p, Leg p ∧ tap S p = U
theorem tp_rc (h : Tp S U) : Rc S U := by obtain ⟨p, l, e⟩ := h; exact ⟨_, leg_can l, e⟩
/-- Whether two sources have the same tape does not depend on the step. -/
theorem tap_change (S S' : Base 𝔐) (h : Leg p) (k : Leg q) : tap S p = tap S q ↔ tap S' p = tap S' q := by rw [tap_iff, tap_iff]; exact rows_change S S' h k

/-! ### Covering -/

/-- **U is covered by V over S.** -/
def Cvr (S : Base 𝔐) (U V : 𝔐.N) : Prop := ∃ p q, Leg p ∧ Leg q ∧ tap S p = U ∧ tap S q = V ∧ Emb (ts p) (ts q)
/-- **Covering does not depend on the sources that are chosen.** -/
theorem cvr_tap (h : Leg p) (k : Leg q) : Cvr S (tap S p) (tap S q) ↔ Emb (ts p) (ts q) := by
  refine ⟨fun ⟨p', q', h', k', e, f, l⟩ => ?_, fun l => ⟨p, q, h, k, rfl, rfl, l⟩⟩
  rwa [tree_rows h' h (tap_iff.mp e), tree_rows k' k (tap_iff.mp f)] at l
/-- **Covering does not depend on the step.** -/
theorem cvr_change (S S' : Base 𝔐) (h : Leg p) (k : Leg q) : Cvr S (tap S p) (tap S q) ↔ Cvr S' (tap S' p) (tap S' q) := (cvr_tap h k).trans (cvr_tap h k).symm
/-- The order of the tapes over S: by the values of the sources. -/
def rLt (S : Base 𝔐) (U V : 𝔐.N) : Prop := ∃ p q, Leg p ∧ Leg q ∧ tap S p = U ∧ tap S q = V ∧ sLt p q
theorem rLt_tap (h : Leg p) (k : Leg q) : rLt S (tap S p) (tap S q) ↔ sLt p q := by
  refine ⟨fun ⟨p', q', h', k', e, f, l⟩ => ?_, fun l => ⟨p, q, h, k, rfl, rfl, l⟩⟩
  unfold sLt at l ⊢
  rwa [Bat.unique_reading h' h (tap_iff.mp e), Bat.unique_reading k' k (tap_iff.mp f)] at l
theorem rLt_change (S S' : Base 𝔐) (h : Leg p) (k : Leg q) : rLt S (tap S p) (tap S q) ↔ rLt S' (tap S' p) (tap S' q) := (rLt_tap h k).trans (rLt_tap h k).symm
/-- On canonical tapes it is the order `tLt S`. -/
theorem rLt_tp (hU : Tp S U) (hV : Tp S V) : rLt S U V ↔ tLt S U V := by
  obtain ⟨p, h, rfl⟩ := hU; obtain ⟨q, k, rfl⟩ := hV
  rw [tLt_prt h k, prt_tap, prt_tap, rLt_tap (leg_can h) (leg_can k), sLt_can h k]
/-- **Covered excludes before**, over every base step: if U is covered by V, then V is not before U. -/
theorem cvr_clash (h : Cvr S U V) : ¬ rLt S V U := by
  obtain ⟨p, q, h, k, rfl, rfl, e⟩ := h
  rw [rLt_tap k h]; exact ts_clash h k e
theorem cvr_clash_tp (hU : Tp S U) (hV : Tp S V) (h : Cvr S U V) : ¬ tLt S V U := by rw [← rLt_tp hV hU]; exact cvr_clash h
theorem cvr_refl (h : Rc S U) : Cvr S U U := by obtain ⟨p, h, rfl⟩ := h; exact (cvr_tap h h).mpr (Rcm.emb_rf _ (ts_tr h))

/-! ### Good pairs -/

/-- A sequence of tapes over S has a sequence of sources in the model: the least ones. -/
theorem sources_rc {F : Set 𝔐.N} (f : IsFun F) (t : ∀ n, Rc S (f.val n)) : ∃ G : Set 𝔐.N, ∃ g : IsFun G, ∀ n, Leg (g.val n) ∧ tap S (g.val n) = f.val n := by
  let R (n p : 𝔐.N) : Prop := Leg p ∧ f.val n = tap S p
  have sR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1) := by
    have m := f.mem
    exact Sig0.of_iff (P := fun v : Fin 2 → 𝔐.N => Leg (v 1) ∧ pair (v 0) (tap S (v 1)) ∈ F) (by rdd [sig_leg.ap1, (fn_tap S).app1, m]) fun v => and_congr_right fun _ => f.val_eq
  let Q (n p : 𝔐.N) : Prop := R n p ∧ ∀ q, q < p → ¬ R n q
  have sQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by unfold Q; rdd [sR.ap2]
  have g : IsFun (relSet Q) := by
    refine ⟨relSet_mem sQ, fun n => ?_, fun n x y a b => ?_⟩
    · obtain ⟨p, h, e⟩ := t n
      obtain ⟨x, hx, m⟩ := sig_least (P := fun p => R n p) (Sig0.sig1 (by rdd [sR.ap2])) (a := p) ⟨h, e.symm⟩
      exact ⟨x, mem_relSet.mpr ⟨hx, m⟩⟩
    · have a := mem_relSet.mp a; have b := mem_relSet.mp b
      rcases lt_trichotomy x y with l | l | l
      · exact absurd a.1 (b.2 _ l)
      · exact l
      · exact absurd b.1 (a.2 _ l)
  exact ⟨_, g, fun n => by have := (mem_relSet (R := Q).mp (g.pair_val n)).1; exact ⟨this.1, this.2.symm⟩⟩
/-- Good pairs of tapes over S are good pairs of legal sources. -/
theorem good_iff (S : Base 𝔐) : GoodPairs {U : 𝔐.N | Rc S U} (Cvr S) ↔ GoodPairs {p : 𝔐.N | Leg p} fun p q => Emb (ts p) (ts q) := by
  constructor
  · intro w F f dom
    obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := tap S) (by rdd [(fn_tap S).app1])
    obtain ⟨i, j, l, e⟩ := w.pullback h (D := {p : 𝔐.N | Leg p}) (fun p hp => by rw [v]; exact ⟨p, hp, rfl⟩) F f dom
    exact ⟨i, j, l, by rw [v, v] at e; exact (cvr_tap (dom i) (dom j)).mp e⟩
  · intro w F f dom
    obtain ⟨G, g, h⟩ := sources_rc f dom
    obtain ⟨i, j, l, e⟩ := w G g fun n => (h n).1
    exact ⟨i, j, l, by rw [← (h i).2, ← (h j).2]; exact (cvr_tap (h i).1 (h j).1).mpr e⟩
/-- **Whether each sequence of tapes has a good pair does not depend on the step.** -/
theorem good_change (S S' : Base 𝔐) : GoodPairs {U : 𝔐.N | Rc S U} (Cvr S) ↔ GoodPairs {U : 𝔐.N | Rc S' U} (Cvr S') := (good_iff S).trans (good_iff S').symm
/-- **KT(Σ) gives good pairs for the tapes over S**, for every base step S. -/
theorem cvr_good (w : KT 𝔐 sig4 sig4) (S : Base 𝔐) : GoodPairs {U : 𝔐.N | Rc S U} (Cvr S) := (good_iff S).mpr (ts_good w)
theorem cvr_good_tp (w : KT 𝔐 sig4 sig4) (S : Base 𝔐) : GoodPairs {U : 𝔐.N | Tp S U} (Cvr S) := fun F f dom => cvr_good w S F f fun n => tp_rc (dom n)

/-! ### The step ε, and covering as a set -/

theorem tap_eps (p : 𝔐.N) : tap (eps 𝔐) p = app stm (WeakBase.RR 0 p) := by rw [tap, (RR_eps _ _).1]
/-- Over ε the tapes of legal sources are the recognized tapes. -/
theorem rc_eps : Rc (eps 𝔐) U ↔ Ls U ∧ Rcg U := by
  constructor
  · rintro ⟨p, h, rfl⟩
    rw [tap_eps]; exact ⟨ls_app ls_stm.1 (Urd.fr_RR _ h 0).1.1, (prs_rows h).1⟩
  · rintro ⟨l, h⟩
    exact ⟨_, srcT_leg U, by rw [tap_eps]; exact (rcg_rows l h).1⟩
/-- **Over ε covering is that of the recognized tapes** (`RoadWeakBaseTapLegal`). -/
theorem cvr_eps (hU : Rc (eps 𝔐) U) (hV : Rc (eps 𝔐) V) : Cvr (eps 𝔐) U V ↔ Cov U V := by
  obtain ⟨l, h⟩ := rc_eps.mp hU
  obtain ⟨l', h'⟩ := rc_eps.mp hV
  have a := (rcg_rows l h).1
  have a' := (rcg_rows l' h').1
  rw [← tap_eps] at a a'
  conv_lhs => rw [← a, ← a']
  rw [cvr_tap (srcT_leg U) (srcT_leg V), ts_srcT l h, ts_srcT l' h']
  exact ⟨fun e => ⟨h, h', e⟩, fun e => e.2.2⟩
/-- On canonical tapes the reader over S gives the trees. -/
theorem cvr_rdS (hU : Tp S U) (hV : Tp S V) : Cvr S U V ↔ Emb (ts (can (rdS S U))) (ts (can (rdS S V))) := by
  have a := (tp_iff S).mp hU
  have b := (tp_iff S).mp hV
  rw [prt_tap] at a b
  conv_lhs => rw [← a, ← b]
  exact cvr_tap (leg_can (rdS_leg _ _)) (leg_can (rdS_leg _ _))
/-- **Covering of canonical tapes over S is a set of the model.** -/
theorem cvr_set (S : Base 𝔐) : relSet (fun U V : 𝔐.N => Tp S U ∧ Tp S V ∧ Cvr S U V) ∈ 𝔐.sets := by
  have : (fun U V : 𝔐.N => Tp S U ∧ Tp S V ∧ Cvr S U V) = fun U V => Tp S U ∧ Tp S V ∧ Emb (ts (can (rdS S U))) (ts (can (rdS S V))) := by
    funext U V; exact propext (and_congr_right fun h => and_congr_right fun k => cvr_rdS h k)
  rw [this]
  exact relSet_mem (by rdd [(sig_tp S).ap1, sig_emb.ap2, fn_ts.app1, fn_can.app1, (fn_rdS S).app1])
end
#print axioms cvr_change
#print axioms cvr_clash_tp
#print axioms cvr_good
#print axioms good_change
#print axioms cvr_eps
#print axioms cvr_set
end LogicUnity.CrossRepo.WeakBase.Cvb

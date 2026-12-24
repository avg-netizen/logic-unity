import LogicUnity.CrossRepo.RoadWeakBaseNtySen
import LogicUnity.CrossRepo.RoadWeakBaseOmrStd
import LogicUnity.CrossRepo.RoadWeakBaseHndFst

/-!
Second reading of RoadWeakBaseNty{Iso,Om,Sen}: control theorems.
* `iso_inj`: an `Iso` between linear orders is one to one on its domain.
* `nm_om_zero`: `nm_om` fails for m = 0.
* `aca_of_shift`: if 1 + X ≅ X by a function of the model for every infinite well-order X, then ACA₀ (section 6 of PROOF.md says this without proof).
* On ℕ the orders have the types that their names say, computed from ranks, without the isomorphisms of `NtyOm` (`nm_rk` uses `nm_eq`):
  `od_rk` 1 + κ, `prd_rk` α·κ, `pw_rk` ω^κ, `tp_rk` ω + 1, `lam_rk` ω^(ω+1), `nm_rk` ω^(ω^ω·(1 + κ)), `tab_rk` ω^(ω^(ω+1)·m), `all_rk` ω^(ω^(ω+2)).
-/

universe u

namespace AudNty
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Rea LogicUnity.CrossRepo.WeakBase.Ret LogicUnity.CrossRepo.WeakBase.Clr LogicUnity.CrossRepo.WeakBase.Nty

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

theorem iso_inj {D L E M F : Set 𝔐.N} (l : Lin D L) (l' : Lin E M) (h : Iso D L E M F) : ∃ f : IsFun F, ∀ x, x ∈ D → ∀ y, y ∈ D → f.val x = f.val y → x = y := by
  obtain ⟨f, a, -, c⟩ := h
  refine ⟨f, fun x hx y hy e => ?_⟩
  rcases l.tot x y hx hy with q | q | q
  · exact absurd ((c x hx y hy).mp q) (e ▸ l'.irr _ (a x hx))
  · exact q
  · exact absurd ((c y hy x hx).mp q) (e ▸ l'.irr _ (a x hx))

/-- `nm_eq` for any two sets of numbers, no hypothesis at all. -/
example (D L : Set 𝔐.N) : NmD D L = Pw (PrD (OD D) (WD 𝔐)) (PrL (OL L) (WL 𝔐)) := (nm_eq D L).1

/-- **For m = 0 there is no isomorphism**: N(∅) has two elements, ω^(Λ·0) has one. -/
theorem nm_om_zero : ¬ ∃ F, Iso (NmD (EM 𝔐 0) (L2 𝔐)) (NmL (L2 𝔐)) (Pw (PrD (Bl 𝔐 0) (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) (LexL (PrL (NLt 𝔐) (ΛL 𝔐))) F := by
  rintro ⟨F, f, a, -, c⟩
  have z : (0 : 𝔐.N) ∈ NmD (EM 𝔐 0) (L2 𝔐) := pw_nil
  obtain ⟨s, s1, s2, s3⟩ := seq_fn (𝔐 := 𝔐) (g := fun _ => pair 0 0) (.const _) 1
  have hs : s ∈ NmD (EM 𝔐 0) (L2 𝔐) := by
    refine ⟨s1, fun i hi => ?_, fun i hi j hj => ?_⟩
    · rw [s3 i (s2 ▸ hi)]
      exact ⟨by rw [fst_pair, snd_pair], .inl (fst_pair _ _), by rw [snd_pair]; exact pw_nil⟩
    · have := lt_one (s2 ▸ hi); subst this; exact absurd hj (not_lt_zero _)
  have e (x : 𝔐.N) (hx : x ∈ Pw (PrD (Bl 𝔐 0) (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) : len x = 0 := by
    by_contra h
    exact not_lt_zero _ (hx.2.1 0 (pos_iff_ne_zero.mpr h)).2.1
  have l0 : len (0 : 𝔐.N) = 0 := by
    by_contra h
    have := e _ (pw_nil (𝔐 := 𝔐)); exact h this
  have q : Less (NmL (L2 𝔐)) 0 s := lexL.mpr ⟨0, by rw [s2]; exact zero_lt_one', _root_.zero_le, fun i hi => absurd hi (not_lt_zero _), .inl l0.symm⟩
  obtain ⟨k, k1, -⟩ := lexL.mp ((c _ z _ hs).mp q)
  rw [e _ (a _ hs)] at k1; exact not_lt_zero _ k1

/-- **1 + X ≅ X gives the first ω elements of X.** -/
theorem fst_of_shift {D L F : Set 𝔐.N} (l : Lin D L) (h : Iso (OD D) (OL L) D L F) : Hnd.FstF D L := by
  obtain ⟨g, a, b, c⟩ := h
  have g0 : g.val 0 ∈ D := a 0 (.inl rfl)
  obtain ⟨H, f, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun _ y y' => g.val (y + 1) = y') (by bdd [g.graph]) (P := fun y => y ∈ D) (by bdd [Fn0.memF l.dom]) g0 fun n y hy => ⟨_, a _ (od_succ hy), rfl⟩
  have hf := val_fn f
  have lg : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less L (v 0) (v 1) := by bdd [Fn0.less l.graph]
  have less {n : ℕ} {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) : Sig0 𝔐 fun v => Less L (a v) (b v) :=
    lg.fn (σ := fun i : Fin 2 => Fin.cons (α := fun _ => (Fin n → 𝔐.N) → 𝔐.N) a (fun _ => b) i) fun i => by
      refine Fin.cases ?_ (fun _ => ?_) i
      exacts [ha, hb]
  have hd (n) : f.val n ∈ D := (hs n).1
  have hn (n) : g.val (f.val n + 1) = f.val (n + 1) := (hs n).2
  have up (x y) (hx : x ∈ D) (hy : y ∈ D) : Less L x y ↔ Less L (g.val (x + 1)) (g.val (y + 1)) := by
    rw [← c _ (od_succ hx) _ (od_succ hy), ol, olt_succ]
  have s1 (n) : Less L (f.val n) (f.val (n + 1)) := by
    refine pi_induction (P := fun n => Less L (f.val n) (f.val (n + 1))) (Sig0.pi1 (by rdd [less, hf.app1])) ?_ (fun n h => ?_) n
    · rw [← hn, h0]; exact (c _ (.inl rfl) _ (od_succ g0)).mp (ol.mpr (zero_olt _))
    · rw [← hn, ← hn (n + 1)]; exact (up _ _ (hd _) (hd _)).mp h
  refine Hnd.fst_of_enum l f hd (fun i j hj => ?_) fun i u hu q => ?_
  · refine pi_induction (P := fun i => ∀ j, j < i → Less L (f.val j) (f.val i)) (Sig0.pi1 (by rdd [less, hf.app1])) (fun j hj => absurd hj (not_lt_zero _)) (fun i ih j hj => ?_) i j hj
    rcases ((lt_succ_le _ _).mp hj).eq_or_lt with rfl | r
    · exact s1 _
    · exact l.tr _ _ _ (hd _) (hd _) (hd _) (ih j r) (s1 i)
  · have key : ∀ i u, u ∈ D → Less L u (f.val i) → ∃ j, j < i ∧ f.val j = u := by
      refine pi_induction (P := fun i => ∀ u, u ∈ D → Less L u (f.val i) → ∃ j, j < i ∧ f.val j = u) (Pi1.mk (R := fun v u => u ∈ D → Less L u (f.val (v 0)) → ∃ j, j < v 0 ∧ f.val j = u) (by rdd [less, hf.app1, Fn.memF l.dom])) (fun u hu q => ?_) fun i ih u hu q => ?_
      · obtain ⟨x, hx, rfl⟩ := b u hu
        rw [h0] at q
        exact absurd (ol.mp ((c _ hx _ (.inl rfl)).mpr q)) (olt_zero _)
      · obtain ⟨x, hx, rfl⟩ := b u hu
        rw [← hn] at q
        have q := (c _ hx _ (od_succ (hd i))).mpr q
        rcases hx with rfl | ⟨x, -, rfl, hx⟩
        · exact ⟨0, pos_iff_ne_zero.mpr (succ_ne_zero _), h0⟩
        · obtain ⟨j, j1, rfl⟩ := ih x hx (olt_succ.mp (ol.mp q))
          exact ⟨j + 1, add_lt_add_left j1 1, (hn j).symm⟩
    obtain ⟨j, -, h⟩ := key i u hu q; exact ⟨j, h⟩

/-- **If 1 + X ≅ X by a function of the model for all infinite well-orders X, then ACA₀.** -/
theorem aca_of_shift (H : ∀ D L : Set 𝔐.N, WO D L → (∀ m, ∃ e, Tup D L m e) → ∃ F, Iso (OD D) (OL L) D L F) : SigmaCA 𝔐 :=
  ca_of_first fun D L w t => let ⟨_, h⟩ := H D L w t; fst_of_shift w.toLin h
end

/-! ### On ℕ -/
section
open LogicUnity.CrossRepo.WeakBase.Std Ordinal

theorem rk_inj {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (e : φ a = φ b) : a = b := by
  rcases l.tot a b ha hb with q | q | q
  · exact absurd ((R.lt a b ha hb).mp q) (e ▸ lt_irrefl _)
  · exact q
  · exact absurd ((R.lt b a hb ha).mp q) (e ▸ lt_irrefl _)

theorem pw_rk {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) : Rk (Pw (𝔐 := standard) D L) (LexL (𝔐 := standard) L) (ev φ) (ω ^ κ) where
  lt a b ha hb := (lexL (𝔐 := standard)).trans (ev_lt l R ha hb)
  on o := ⟨fun ⟨_, h, e⟩ => e ▸ ev_bd l R h, fun h => ev_onto l R h⟩

theorem nat_rk : Rk (Set.univ : Set ℕ) (NLt standard) (fun n => (n : Ordinal.{0})) ω where
  lt a b _ _ := (nlt (𝔐 := standard)).trans Nat.cast_lt.symm
  on o := ⟨fun ⟨n, _, e⟩ => e ▸ natCast_lt_omega0 n, fun h => let ⟨n, e⟩ := lt_omega0.mp h; ⟨n, trivial, e.symm⟩⟩

theorem bl_rk (m : ℕ) : Rk (Bl standard m) (NLt standard) (fun n => (n : Ordinal.{0})) m where
  lt a b _ _ := (nlt (𝔐 := standard)).trans Nat.cast_lt.symm
  on o := by
    constructor
    · rintro ⟨n, h, rfl⟩; exact Nat.cast_lt.mpr h
    · intro h
      obtain ⟨n, rfl⟩ := lt_omega0.mp (h.trans (natCast_lt_omega0 m))
      exact ⟨n, Nat.cast_lt.mp h, rfl⟩

theorem lex_lt {α a b x y : Ordinal.{0}} (hx : x < α) (hy : y < α) : α * a + x < α * b + y ↔ a < b ∨ a = b ∧ x < y := by
  have key {a b x y : Ordinal.{0}} (hx : x < α) (h : a < b) : α * a + x < α * b + y :=
    calc α * a + x < α * a + α := (add_lt_add_iff_left _).mpr hx
      _ = α * Order.succ a := (mul_succ _ _).symm
      _ ≤ α * b := mul_le_mul_right (Order.succ_le_of_lt h) α
      _ ≤ α * b + y := le_self_add
  constructor
  · intro h
    rcases lt_trichotomy a b with q | rfl | q
    · exact .inl q
    · exact .inr ⟨rfl, (add_lt_add_iff_left _).mp h⟩
    · exact absurd h (key hy q).asymm
  · rintro (h | ⟨rfl, h⟩)
    · exact key hx h
    · exact (add_lt_add_iff_left _).mpr h

/-- **A·B, B more important, has the type α·κ.** -/
theorem prd_rk {D L E M : Set ℕ} {φ ψ : ℕ → Ordinal.{0}} {κ α : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) (S : Rk E M ψ α) (α0 : α ≠ 0) :
    Rk (PrD (𝔐 := standard) D E) (PrL (𝔐 := standard) L M) (fun p => α * φ (LogicUnity.CrossRepo.WeakBase.fst (𝔐 := standard) p) + ψ (LogicUnity.CrossRepo.WeakBase.snd (𝔐 := standard) p)) (α * κ) where
  lt p q hp hq := by
    refine (prl (𝔐 := standard)).trans ?_
    rw [lex_lt ((S.on _).mp ⟨_, hp.2.2, rfl⟩) ((S.on _).mp ⟨_, hq.2.2, rfl⟩)]
    exact or_congr (R.lt _ _ hp.2.1 hq.2.1) (and_congr ⟨fun e => congrArg φ e, rk_inj l R hp.2.1 hq.2.1⟩ (S.lt _ _ hp.2.2 hq.2.2))
  on o := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h := (lex_lt (α := α) (b := κ) (y := 0) ((S.on _).mp ⟨_, hp.2.2, rfl⟩) (pos_iff_ne_zero.mpr α0)).mpr (.inl ((R.on _).mp ⟨_, hp.2.1, rfl⟩))
      rwa [add_zero] at h
    · intro h
      obtain ⟨x, hx, e⟩ := (R.on (o / α)).mpr ((Ordinal.lt_mul_iff_div_lt α0).mp h)
      obtain ⟨y, hy, e'⟩ := (S.on (o % α)).mpr (Ordinal.mod_lt o α0)
      refine ⟨RCA0.pair (𝔐 := standard) x y, prd_pair (𝔐 := standard) hx hy, ?_⟩
      show α * φ (LogicUnity.CrossRepo.WeakBase.fst (𝔐 := standard) (RCA0.pair (𝔐 := standard) x y)) + ψ (LogicUnity.CrossRepo.WeakBase.snd (𝔐 := standard) (RCA0.pair (𝔐 := standard) x y)) = o
      rw [fst_pair, snd_pair, e, e']; exact Ordinal.div_add_mod o α

/-- **`OD`, `OL` is 1 + X.** -/
theorem od_rk {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (R : Rk D L φ κ) : Rk (OD (𝔐 := standard) D) (OL (𝔐 := standard) L) (fun a : ℕ => if a = 0 then 0 else 1 + φ (a - 1)) (1 + κ) where
  lt a b ha hb := by
    refine (ol (𝔐 := standard)).trans ?_
    rcases ha with rfl | ⟨x, -, rfl, hx⟩ <;> rcases hb with rfl | ⟨y, -, rfl, hy⟩
    · exact iff_of_false (olt_zero (𝔐 := standard) _) (lt_irrefl _)
    · refine iff_of_true (zero_olt (𝔐 := standard) _) ?_
      show (if (0 : ℕ) = 0 then (0 : Ordinal.{0}) else _) < if (show ℕ from y) + 1 = 0 then 0 else 1 + φ ((show ℕ from y) + 1 - 1)
      rw [if_pos rfl, if_neg (Nat.succ_ne_zero _)]; exact zero_lt_one.trans_le le_self_add
    · refine iff_of_false (olt_zero (𝔐 := standard) _) ?_
      show ¬ _ < if (0 : ℕ) = 0 then (0 : Ordinal.{0}) else _
      rw [if_pos rfl]; exact not_lt_zero
    · refine (olt_succ (𝔐 := standard)).trans ?_
      show _ ↔ (if (show ℕ from x) + 1 = 0 then (0 : Ordinal.{0}) else 1 + φ ((show ℕ from x) + 1 - 1)) < if (show ℕ from y) + 1 = 0 then 0 else 1 + φ ((show ℕ from y) + 1 - 1)
      rw [if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, Nat.add_sub_cancel, add_lt_add_iff_left]
      exact R.lt x y hx hy
  on o := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases ha with rfl | ⟨x, -, rfl, hx⟩
      · show (if (0 : ℕ) = 0 then (0 : Ordinal.{0}) else _) < _
        rw [if_pos rfl]; exact zero_lt_one.trans_le le_self_add
      · show (if (show ℕ from x) + 1 = 0 then (0 : Ordinal.{0}) else 1 + φ ((show ℕ from x) + 1 - 1)) < _
        rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, add_lt_add_iff_left]; exact (R.on _).mp ⟨x, hx, rfl⟩
    · intro h
      rcases lt_or_ge o 1 with q | q
      · exact ⟨0, .inl rfl, by rw [if_pos rfl]; exact (Order.lt_one_iff.mp q).symm⟩
      · obtain ⟨o', rfl⟩ := exists_add_of_le q
        obtain ⟨x, hx, rfl⟩ := (R.on o').mpr ((add_lt_add_iff_left _).mp h)
        exact ⟨x + 1, od_succ (𝔐 := standard) hx, by
          show (if (show ℕ from x) + 1 = 0 then (0 : Ordinal.{0}) else 1 + φ ((show ℕ from x) + 1 - 1)) = _
          rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]⟩

/-- **`TpL` is ω + 1.** -/
theorem tp_rk : Rk (Set.univ : Set ℕ) (TpL standard) (fun a : ℕ => if a = 0 then ω else ((a - 1 : ℕ) : Ordinal.{0})) (ω + 1) where
  lt a b _ _ := by
    refine (tpl (𝔐 := standard)).trans ?_
    show (¬ a = 0 ∧ (b = 0 ∨ a < b)) ↔ _
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · rw [if_pos ha, if_neg hb]; exact iff_of_false (fun h => h.1 ha) (natCast_lt_omega0 _).asymm
    · rw [if_neg ha, if_pos hb]; exact iff_of_true ⟨ha, .inl hb⟩ (natCast_lt_omega0 _)
    · rw [if_neg ha, if_neg hb, Nat.cast_lt]; omega
  on o := by
    constructor
    · rintro ⟨a, -, rfl⟩
      by_cases ha : a = 0
      · simp only [ha, if_true]; exact lt_add_one ω
      · simp only [ha, if_false]; exact (natCast_lt_omega0 _).trans (lt_add_one ω)
    · intro h
      rcases (Order.lt_add_one_iff.mp h).lt_or_eq with q | rfl
      · obtain ⟨n, rfl⟩ := lt_omega0.mp q
        exact ⟨n + 1, trivial, by simp⟩
      · exact ⟨0, trivial, by simp⟩

/-- **`ΛD`, `ΛL` is ω^(ω+1)**, `WD`, `WL` is ω^ω. -/
theorem lam_rk : ∃ φ, Rk (ΛD standard) (ΛL standard) φ (ω ^ (ω + 1)) := ⟨_, pw_rk (tp_lin (𝔐 := standard)) tp_rk⟩
theorem w_rk : ∃ φ, Rk (WD standard) (WL standard) φ (ω ^ (ω : Ordinal.{0})) := ⟨_, pw_rk (nlt_lin (𝔐 := standard)) nat_rk⟩

/-- **The names over X have the type ω^(ω^ω·(1 + κ)).** -/
theorem nm_rk {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) : ∃ ψ, Rk (NmD (𝔐 := standard) D L) (NmL (𝔐 := standard) L) ψ (ω ^ (ω ^ (ω : Ordinal.{0}) * (1 + κ))) := by
  obtain ⟨χ, h⟩ := w_rk
  have k := pw_rk (prd_lin (𝔐 := standard) (od_lin l) w_lin) (prd_rk (od_lin (𝔐 := standard) l) (od_rk R) h (opow_ne_zero _ omega0_ne_zero))
  rw [(nm_eq (𝔐 := standard) D L).1, (nm_eq (𝔐 := standard) D L).2]
  exact ⟨_, k⟩

/-- **The orders in `WOt` and `WOa` for Λ**: ω^(ω^(ω+1)·m) and ω^(ω^(ω+2)). -/
theorem tab_rk (m : ℕ) : ∃ ψ, Rk (Pw (𝔐 := standard) (PrD (Bl standard m) (ΛD standard)) (PrL (NLt standard) (ΛL standard))) (LexL (𝔐 := standard) (PrL (NLt standard) (ΛL standard))) ψ (ω ^ (ω ^ (ω + 1 : Ordinal.{0}) * m)) := by
  obtain ⟨χ, h⟩ := lam_rk
  exact ⟨_, pw_rk (prd_lin (𝔐 := standard) (bl_lin (𝔐 := standard) m) lam_lin) (prd_rk (bl_lin (𝔐 := standard) m) (bl_rk m) h (opow_ne_zero _ omega0_ne_zero))⟩
theorem all_rk : ∃ ψ, Rk (Pw (𝔐 := standard) (PrD Set.univ (ΛD standard)) (PrL (NLt standard) (ΛL standard))) (LexL (𝔐 := standard) (PrL (NLt standard) (ΛL standard))) ψ (ω ^ (ω ^ (ω + 2 : Ordinal.{0}))) := by
  obtain ⟨χ, h⟩ := lam_rk
  have e : (ω : Ordinal.{0}) ^ (ω + 1 : Ordinal.{0}) * ω = ω ^ (ω + 2 : Ordinal.{0}) := by
    rw [← opow_succ, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]
  have k := pw_rk (prd_lin (𝔐 := standard) (nlt_lin (𝔐 := standard)) lam_lin) (prd_rk (nlt_lin (𝔐 := standard)) nat_rk h (opow_ne_zero _ omega0_ne_zero))
  rw [e] at k; exact ⟨_, k⟩
end
end AudNty

#print axioms AudNty.iso_inj
#print axioms AudNty.nm_om_zero
#print axioms AudNty.aca_of_shift
#print axioms AudNty.nm_rk
#print axioms AudNty.tab_rk
#print axioms AudNty.all_rk

import LogicUnity.CrossRepo.RoadWeakBaseRstStd

/-!
# WEAK BASE: on ℕ the legal sources of the models are the legal sources of the library

The parts are in earlier modules: `leg_std` (legality), `cp_std` (value), `RR_std` (rows), `prt_std` (print), `can_std` (canonical source), `sLt_std` (order). New is that different sources and different values have different codes (`cm_inj`, `ce_inj`), and the summary.
* `cm p`: the code of a source p of the language Mixed. `lg`: the code of a legal source, as a map from the legal sources to {x : Leg x}. **`lg_bij`**: it is one-to-one and onto.
* **`legal_nat`**: for each legal p the code has the value, the canonical source, the rows, the print of p, and between two codes the order of the library.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep)

set_option autoImplicit false

theorem cl_inj {l k : List standard.N} (h : cl l = cl k) : l = k := by
  induction l generalizing k with
  | nil => cases k with
    | nil => rfl
    | cons b k => exact absurd h.symm (cons_ne _ _)
  | cons a l ih => cases k with
    | nil => exact absurd h (cons_ne _ _)
    | cons b k => obtain ⟨e, h⟩ := cons_inj.mp h; rw [e, ih h]
/-- **A number is the code of at most one source.** -/
theorem cm_inj {p q : Mixed} (h : cm p = cm q) : p = q := by
  induction p generalizing q with
  | seed => cases q with
    | seed => rfl
    | raise t => exact absurd h.symm (cons_ne _ _)
    | move => exact absurd h.symm (cons_ne _ _)
  | raise t ih => cases q with
    | seed => exact absurd h (cons_ne _ _)
    | raise s => rw [ih (q := s) (by have := congrArg tl h; rwa [cm, cm, tl_rai, tl_rai] at this)]
    | move => exact absurd h (rai_ne_mov _ _ _ _ _)
  | move p q d K w hp hq hK => cases q with
    | seed => exact absurd h (cons_ne _ _)
    | raise s => exact absurd h.symm (rai_ne_mov _ _ _ _ _)
    | move p' q' d' K' w' =>
      rw [cm, cm] at h
      have h1 := congrArg mp1 h; have h2 := congrArg mp2 h; have h3 := congrArg mpk h; have h4 := congrArg mpw h
      simp only [mp1_mov, mp2_mov, mpk_mov, mpw_mov] at h1 h2 h3 h4
      have h3 := cl_inj h3
      obtain rfl : d = d' := by simpa using congrArg List.length h3
      have h3 := List.ofFn_injective h3
      rw [hp h1, hq h2, cw_inj h4, show K = K' from funext fun i => hK i (congrFun h3 i)]

theorem cn_inj : ∀ {a b : ONote}, cn a = cn b → a = b
  | .zero, .zero, _ => rfl
  | .zero, .oadd _ _ _, h => absurd h.symm (cons_ne _ _)
  | .oadd _ _ _, .zero, h => absurd h (cons_ne _ _)
  | .oadd e n a, .oadd e' n' a', h => by
    obtain ⟨h1, h2⟩ := cons_inj.mp h
    obtain ⟨h2, h3⟩ := cons_inj.mp h2
    rw [cn_inj h1, cn_inj h3, PNat.coe_injective (show (n : ℕ) = n' from h2)]
mutual
/-- **Different expressions have different codes.** -/
theorem ce_inj : ∀ {u v : Expr}, ce u = ce v → u = v
  | .seed, .seed, _ => rfl
  | .seed, .move _ _ _ _, h => absurd (by rw [ce, ce] at h; exact h.symm) (cons_ne _ _)
  | .move _ _ _ _, .seed, h => absurd (by rw [ce, ce] at h; exact h) (cons_ne _ _)
  | .move n p q c, .move n' p' q' c', h => by
    rw [ce, ce] at h
    obtain ⟨h1, h⟩ := cons_inj.mp h
    obtain ⟨h2, h⟩ := cons_inj.mp h
    obtain ⟨h3, h4⟩ := cons_inj.mp h
    rw [ce_inj h2, ce_inj h3, cs_inj h4, show n = n' from h1]
theorem cs_inj : ∀ {c d : Cnf}, cs c = cs d → c = d
  | [], [], _ => rfl
  | [], (none, _) :: _, h => absurd (by rw [cs, cs] at h; exact h.symm) (cons_ne _ _)
  | [], (some _, _) :: _, h => absurd (by rw [cs, cs] at h; exact h.symm) (cons_ne _ _)
  | (none, _) :: _, [], h => absurd (by rw [cs, cs] at h; exact h) (cons_ne _ _)
  | (some _, _) :: _, [], h => absurd (by rw [cs, cs] at h; exact h) (cons_ne _ _)
  | (none, _) :: _, (some _, _) :: _, h => by
    rw [cs, cs] at h; exact absurd (cons_inj.mp (cons_inj.mp h).1).1.symm (RCA0.succ_ne_zero _)
  | (some _, _) :: _, (none, _) :: _, h => by
    rw [cs, cs] at h; exact absurd (cons_inj.mp (cons_inj.mp h).1).1 (RCA0.succ_ne_zero _)
  | (none, e) :: t, (none, e') :: t', h => by
    rw [cs, cs] at h
    obtain ⟨h1, h2⟩ := cons_inj.mp h
    obtain ⟨-, h1⟩ := cons_inj.mp h1
    rw [Subtype.ext (cn_inj h1), cs_inj h2]
  | (some a, e) :: t, (some a', e') :: t', h => by
    rw [cs, cs] at h
    obtain ⟨h1, h2⟩ := cons_inj.mp h
    obtain ⟨h0, h1⟩ := cons_inj.mp h1
    rw [Subtype.ext (cn_inj h1), cs_inj h2, ce_inj (RCA0.succ_inj _ _ h0)]
end

/-- The code of a legal source. -/
def lg (p : {p : Mixed // p.legal}) : {x : standard.N // Leg x} := ⟨cm p.1, leg_std.mpr ⟨p.1, p.2, rfl⟩⟩
/-- **The legal sources of the model ℕ are the legal sources of the library**, each under one code. -/
theorem lg_bij : Function.Bijective lg :=
  ⟨fun _ _ h => Subtype.ext (cm_inj (congrArg Subtype.val h)), fun ⟨_, h⟩ => by obtain ⟨p, a, e⟩ := leg_std.mp h; exact ⟨⟨p, a⟩, Subtype.ext e⟩⟩

/-- **Value, canonical source, rows, print and order agree.** The value `p.toExpr n` is an expression and `ce` codes expressions; `ct` codes tapes; both are one-to-one (`ce_inj`, `ct_inj`). The equations hold for all sources; legality is used only in the first line. -/
theorem legal_nat : (∀ x : standard.N, Leg x ↔ ∃! p : Mixed, p.legal ∧ cm p = x) ∧
    ∀ p : Mixed, (∀ n : ℕ, cp (nn n) (cm p) = ce (p.toExpr n)) ∧ can (cm p) = cm (canonical p) ∧ (∀ k : ℕ, RR (nn k) (cm p) = ct (p.rows (TapeText.T k))) ∧
      prt (cm p) = ct (emitTape (epsStep 5) p) ∧ ∀ q : Mixed, sLt (cm p) (cm q) ↔ p.cmp q = .lt :=
  ⟨fun _ => leg_std.trans ⟨fun ⟨p, a, e⟩ => ⟨p, ⟨a, e⟩, fun _ h => cm_inj (h.2.trans e.symm)⟩, fun ⟨p, h, _⟩ => ⟨p, h⟩⟩,
    fun p => ⟨cp_std p, can_std p, RR_std p, prt_std p, sLt_std p⟩⟩

end LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase.Std
#print axioms cm_inj
#print axioms ce_inj
#print axioms lg_bij
#print axioms legal_nat

import LogicUnity.CrossRepo.RoadWeakBaseRamOrd
import LogicUnity.CrossRepo.RoadWeakBaseRamTrm

/-!
# WEAK BASE: the clauses for ≺ on the notations below φ(1,0,0,0), and that they fix it, in every model of RCA₀

`Ax E` says of a function E of two numbers ("E x y = 1" is read x ≺ y) that it satisfies 32 statements, each a disjunction of equations and inequations between terms in 0, S, +, ·, E, for all values of the variables.
The code φ(a,b,c) + r is the term `tv a b c r`, a polynomial. "x is a notation" is said by x = 0 or 0 ≺ x (`Nn`).
* **`ax_chi`**: the function `chi` of S + TI satisfies them.
* **`ax_unique`**: **a function E of the model that satisfies them is `chi`**. So the clauses decide ≺ for all pairs of numbers. The proof is an induction on x + y; at each step it uses finitely many instances of the clauses, and numbers.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z a b c d e f p q r s a' b' c' r' k j m : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Numbers that are no pairs -/

/-- (k+j+1)² + (k+j+1) + k + 1: the numbers that are not of the form (x+y)² + x. -/
def np (k j : 𝔐.N) : 𝔐.N := (k + j + 1) * (k + j + 1) + (k + j + 1) + (k + 1)
theorem np_not (x y k j : 𝔐.N) : pair x y ≠ np k j := by
  rcases lt_or_ge (k + j + 1) (x + y) with l | l
  · have h : np k j < pair 0 (k + j + 1 + 1) := (lt_iff _ _).mpr ⟨j, by unfold np pair; ring⟩
    have h' : pair 0 (k + j + 1 + 1) ≤ pair x y := by
      have := mul_le_mul' ((succ_le _ _).mpr l) ((succ_le _ _).mpr l)
      unfold pair; rw [_root_.zero_add, _root_.add_zero]; exact this.trans le_self_add
    exact (h.trans_le h').ne'
  · have h : pair x y ≤ (k + j + 1) * (k + j + 1) + (k + j + 1) := add_le_add (mul_le_mul' l l) (le_self_add.trans l)
    exact (h.trans_lt ((lt_succ_self _).trans_le (add_le_add_right (by exact le_add_self) _))).ne
theorem np_or (n : 𝔐.N) : (∃ x y, n = pair x y) ∨ ∃ k j, n = np k j := by
  refine RCA0.induction (𝔐 := 𝔐) (fun n => (∃ x y, n = pair x y) ∨ ∃ k j, n = np k j) ?_ (.inl ⟨0, 0, by unfold pair; ring⟩) (fun n h => ?_) n
  · refine (Sig1.mk (R := fun v p => v 0 = pair (fst p) (snd p) ∨ v 0 = np (fst p) (snd p)) (by unfold np; rdd)).of_iff fun v => ?_
    constructor
    · rintro (⟨x, y, h⟩ | ⟨x, y, h⟩)
      exacts [⟨pair x y, .inl (by rw [fst_pair, snd_pair]; exact h)⟩, ⟨pair x y, .inr (by rw [fst_pair, snd_pair]; exact h)⟩]
    · rintro ⟨p, h | h⟩; exacts [.inl ⟨_, _, h⟩, .inr ⟨_, _, h⟩]
  · rcases h with ⟨x, y, rfl⟩ | ⟨k, j, rfl⟩
    · rcases zero_or_succ y with rfl | ⟨y, rfl⟩
      · rcases zero_or_succ x with rfl | ⟨x, rfl⟩
        · exact .inl ⟨0, 1, by unfold pair; ring⟩
        · exact .inr ⟨0, x, by unfold pair np; ring⟩
      · exact .inl ⟨x + 1, y, by unfold pair; ring⟩
    · rcases zero_or_succ j with rfl | ⟨j, rfl⟩
      · exact .inl ⟨0, k + 1 + 1, by unfold pair np; ring⟩
      · exact .inr ⟨k + 1, j, by unfold np; ring⟩
/-- **Each number is 0, a code `tv a b c r`, or of one of five other forms.** -/
theorem num_cases (x : 𝔐.N) : x = 0 ∨ (∃ a b c r, x = tv a b c r) ∨ (∃ k j, x = np k j + 1) ∨ (∃ y, x = cons 0 y) ∨ (∃ k j y, x = cons (np k j + 1) y) ∨ (∃ a y, x = cons (cons a 0) y) ∨
    ∃ a k j y, x = cons (cons a (np k j + 1)) y := by
  rcases zero_or_succ x with rfl | ⟨x, rfl⟩
  · exact .inl rfl
  refine .inr ?_
  rcases np_or x with ⟨h, r, rfl⟩ | ⟨k, j, rfl⟩
  swap; · exact .inr (.inl ⟨k, j, rfl⟩)
  rcases zero_or_succ h with rfl | ⟨h, rfl⟩
  · exact .inr (.inr (.inl ⟨r, rfl⟩))
  rcases np_or h with ⟨a, t, rfl⟩ | ⟨k, j, rfl⟩
  swap; · exact .inr (.inr (.inr (.inl ⟨k, j, r, rfl⟩)))
  rcases zero_or_succ t with rfl | ⟨t, rfl⟩
  · exact .inr (.inr (.inr (.inr (.inl ⟨a, r, rfl⟩))))
  rcases np_or t with ⟨b, c, rfl⟩ | ⟨k, j, rfl⟩
  · exact .inl ⟨a, b, c, r, rfl⟩
  · exact .inr (.inr (.inr (.inr (.inr ⟨a, k, j, r, rfl⟩))))
theorem succ_cons {p r q : 𝔐.N} (h : cons p r = q + 1) : pair p r = q := succ_inj _ _ h

/-! ### The clauses -/

/-- x is a notation, said with E. -/
def Nn (E : 𝔐.N → 𝔐.N → 𝔐.N) (x : 𝔐.N) : Prop := x = 0 ∨ E 0 x = 1
/-- **The clauses.** Read E x y = 1 as x ≺ y, `p3 a b c` as φ(a,b,c), `tv a b c r` as φ(a,b,c) + r. -/
structure Ax (E : 𝔐.N → 𝔐.N → 𝔐.N) : Prop where
  two : ∀ x y, E x y = 0 ∨ E x y = 1
  irr : ∀ x, E x x ≠ 1
  tr : ∀ x y z, E x y = 1 → E y z = 1 → E x z = 1
  lin : ∀ x y, E 0 x = 1 → E 0 y = 1 → E x y = 1 ∨ x = y ∨ E y x = 1
  fl : ∀ x y, E x y = 1 → E 0 y = 1
  fr : ∀ x y, E x y = 1 → Nn E x
  -- what a notation φ(a,b,c) + r is
  pa : ∀ a b c r, E 0 (tv a b c r) = 1 → E a (p3 a b c) = 1
  pb : ∀ a b c r, E 0 (tv a b c r) = 1 → E b (p3 a b c) = 1
  pc : ∀ a b c r, E 0 (tv a b c r) = 1 → E c (p3 a b c) = 1
  pr : ∀ a b c r, E 0 (tv a b c r) = 1 → Nn E r
  dec : ∀ a b c a' b' c' r', E 0 (tv a b c (tv a' b' c' r')) = 1 → E (p3 a b c) (p3 a' b' c') ≠ 1
  add : ∀ a b c a' b' c' r', E 0 (p3 a b c) = 1 → E 0 (tv a' b' c' r') = 1 → E (p3 a b c) (p3 a' b' c') ≠ 1 → E 0 (tv a b c (tv a' b' c' r')) = 1
  -- when φ(a,b,c) is one
  nz : ∀ a, Nn E a → E 0 (p3 a 0 0) = 1
  nb1 : ∀ a a' b' c' r', Nn E a → E 0 (tv a' b' c' r') = 1 → r' ≠ 0 → E 0 (p3 a (tv a' b' c' r') 0) = 1
  nb2 : ∀ a a' b' c', Nn E a → E 0 (p3 a' b' c') = 1 → E a a' ≠ 1 → E 0 (p3 a (p3 a' b' c') 0) = 1
  nb3 : ∀ a a' b' c', E a a' = 1 → E 0 (p3 a (p3 a' b' c') 0) ≠ 1
  nc1 : ∀ a b a' b' c' r', Nn E a → Nn E b → E 0 (tv a' b' c' r') = 1 → r' ≠ 0 → E 0 (p3 a b (tv a' b' c' r')) = 1
  nc2 : ∀ a b a' b' c', Nn E a → Nn E b → E 0 (p3 a' b' c') = 1 → E a a' = 1 → E b (p3 a' b' c') ≠ 1 → E 0 (p3 a b (p3 a' b' c')) = 1
  nc3 : ∀ a b b' c', Nn E a → Nn E b → E 0 (p3 a b' c') = 1 → E b b' ≠ 1 → E 0 (p3 a b (p3 a b' c')) = 1
  nc4 : ∀ a b a' b' c', Nn E a → Nn E b → E 0 (p3 a' b' c') = 1 → E a' a = 1 → E 0 (p3 a b (p3 a' b' c')) = 1
  nc5 : ∀ a b a' b' c', E a a' = 1 → E b (p3 a' b' c') = 1 → E 0 (p3 a b (p3 a' b' c')) ≠ 1
  nc6 : ∀ a b b' c', E b b' = 1 → E 0 (p3 a b (p3 a b' c')) ≠ 1
  -- the comparison
  l1 : ∀ a b c a' b' c', E 0 (p3 a b c) = 1 → E a a' = 1 → E b (p3 a' b' c') = 1 → E c (p3 a' b' c') = 1 → E (p3 a b c) (p3 a' b' c') = 1
  l2 : ∀ a b c b' c', E 0 (p3 a b c) = 1 → E b b' = 1 → E c (p3 a b' c') = 1 → E (p3 a b c) (p3 a b' c') = 1
  l3 : ∀ a b c c', E 0 (p3 a b c) = 1 → E 0 (p3 a b c') = 1 → E c c' = 1 → E (p3 a b c) (p3 a b c') = 1
  t1 : ∀ a b c r a' b' c' r', E 0 (tv a b c r) = 1 → E 0 (tv a' b' c' r') = 1 → E (p3 a b c) (p3 a' b' c') = 1 → E (tv a b c r) (tv a' b' c' r') = 1
  t2 : ∀ a b c r r', E 0 (tv a b c r) = 1 → E 0 (tv a b c r') = 1 → E r r' = 1 → E (tv a b c r) (tv a b c r') = 1
  -- all other numbers are no notations
  j1 : ∀ k j, E 0 (np k j + 1) ≠ 1
  j2 : ∀ y, E 0 (cons 0 y) ≠ 1
  j3 : ∀ k j y, E 0 (cons (np k j + 1) y) ≠ 1
  j4 : ∀ a y, E 0 (cons (cons a 0) y) ≠ 1
  j5 : ∀ a k j y, E 0 (cons (cons a (np k j + 1)) y) ≠ 1

theorem chi_z {x : 𝔐.N} : chi 0 x = 1 ↔ Vn x ∧ x ≠ 0 := by
  rw [chi_one]
  exact ⟨fun h => ⟨h.2.1, by rintro rfl; exact vLt_irr h.2.2⟩, fun h => ⟨vn_zero, h.1, pos_vn h.1 h.2⟩⟩
theorem chi_zt {a b c r : 𝔐.N} : chi 0 (tv a b c r) = 1 ↔ Vn (tv a b c r) := chi_z.trans (and_iff_left (tv_ne _ _ _ _))
theorem nn_chi {x : 𝔐.N} : Nn chi x ↔ Vn x := by
  rw [Nn, chi_z]; by_cases h : x = 0
  · subst h; exact iff_of_true (.inl rfl) vn_zero
  · simp [h]
theorem hle_tv {a b c a' b' c' r' : 𝔐.N} : Hle (tv a' b' c' r') (cons a (cons b c)) ↔ ¬ vLt (p3 a b c) (p3 a' b' c') := by
  rw [show tv a' b' c' r' = cons (cons a' (cons b' c')) r' from rfl, hle_cons, Ne, cV_gt]; exact Iff.rfl
theorem vn_add {a b c a' b' c' r' : 𝔐.N} : Vn (tv a b c (tv a' b' c' r')) ↔ Vn (p3 a b c) ∧ Vn (tv a' b' c' r') ∧ ¬ vLt (p3 a b c) (p3 a' b' c') := by
  rw [← hle_tv]
  exact ⟨fun h => ⟨(vn_head h).1, (vn_head h).2, (vn_tv.mp h).2.2.2.2.2.2⟩, fun h => vn_cons h.1 h.2.1 h.2.2⟩
theorem vn_junk {x : 𝔐.N} (x0 : x ≠ 0) (h : ∀ a b c r, x ≠ tv a b c r) : chi 0 x ≠ 1 := fun k => by
  rcases vn_out (chi_z.mp k).1 with e | ⟨a, b, c, r, e⟩; exacts [x0 e, h _ _ _ _ e]

/-- **The order of the notations satisfies the clauses.** -/
theorem ax_chi : Ax (chi : 𝔐.N → 𝔐.N → 𝔐.N) where
  two x y := by unfold chi; split_ifs <;> simp
  irr x h := vLt_irr (chi_one.mp h).2.2
  tr x y z h k := by rw [chi_one] at *; exact ⟨h.1, k.2.1, vLt_tr h.2.2 k.2.2⟩
  lin x y h k := by
    have h := (chi_z.mp h).1; have k := (chi_z.mp k).1
    simp only [chi_one]
    cases o : cV x y
    exacts [.inl ⟨h, k, o⟩, .inr (.inl (eq_of_cV h k o)), .inr (.inr ⟨k, h, cV_gt.mp o⟩)]
  fl x y h := by rw [chi_one] at *; exact ⟨vn_zero, h.2.1, le_vLt (zero_le_vn h.1) h.2.2⟩
  fr x y h := nn_chi.mpr (chi_one.mp h).1
  pa a b c r h := by have := (vn_head (chi_zt.mp h)).1; exact chi_one.mpr ⟨(vn_p3.mp this).1.1, this, (vn_p3.mp this).2.1⟩
  pb a b c r h := by have := (vn_head (chi_zt.mp h)).1; exact chi_one.mpr ⟨(vn_p3.mp this).1.2.1, this, (vn_p3.mp this).2.2.1⟩
  pc a b c r h := by have := (vn_head (chi_zt.mp h)).1; exact chi_one.mpr ⟨(vn_p3.mp this).1.2.2, this, (vn_p3.mp this).2.2.2⟩
  pr a b c r h := nn_chi.mpr (vn_head (chi_zt.mp h)).2
  dec a b c a' b' c' r' h k := (vn_add.mp (chi_zt.mp h)).2.2 (chi_one.mp k).2.2
  add a b c a' b' c' r' h k l := by
    rw [chi_zt] at *; exact vn_add.mpr ⟨h, k, fun q => l (chi_one.mpr ⟨h, (vn_head k).1, q⟩)⟩
  nz a h := chi_zt.mpr (vn_p3zz (nn_chi.mp h))
  nb1 a a' b' c' r' h k r0 := by rw [nn_chi] at h; rw [chi_zt] at *; exact (vn_p3z h k).mpr fun q => r0 q.1
  nb2 a a' b' c' h k l := by
    rw [nn_chi] at h; rw [chi_zt] at *; exact (vn_p3z h k).mpr fun q => l (chi_one.mpr ⟨h, (vn_p3.mp k).1.1, q.2⟩)
  nb3 a a' b' c' h k := by
    rw [chi_zt] at k; have k' := (vn_p3.mp k).1; exact (vn_p3z k'.1 k'.2.1).mp k ⟨rfl, (chi_one.mp h).2.2⟩
  nc1 a b a' b' c' r' h h' k r0 := by rw [nn_chi] at h h'; rw [chi_zt] at *; exact (vn_p3n h h' k).mpr fun q => r0 q.1
  nc2 a b a' b' c' h h' k l m := by
    rw [nn_chi] at h h'; rw [chi_zt] at *; refine (vn_p3n h h' k).mpr fun q => q.2.elim (fun q => m (chi_one.mpr ⟨h', k, q.2⟩)) fun q => ?_
    have := (chi_one.mp l).2.2; rw [cV_of_gt this] at q; cases q.1
  nc3 a b b' c' h h' k l := by
    rw [nn_chi] at h h'; rw [chi_zt] at *; exact (vn_p3n h h' k).mpr fun q => q.2.elim (fun q => vLt_irr q.1) fun q => l (chi_one.mpr ⟨h', (vn_p3.mp k).1.2.1, q.2⟩)
  nc4 a b a' b' c' h h' k l := by
    rw [nn_chi] at h h'; rw [chi_zt] at *; have l := (chi_one.mp l).2.2
    refine (vn_p3n h h' k).mpr fun q => q.2.elim (fun q => vLt_irr (vLt_tr l q.1)) fun q => ?_
    rw [cV_of_lt l] at q; cases q.1
  nc5 a b a' b' c' h l k := by
    rw [chi_zt] at k; have k' := (vn_p3.mp k).1; exact (vn_p3n k'.1 k'.2.1 k'.2.2).mp k ⟨rfl, .inl ⟨(chi_one.mp h).2.2, (chi_one.mp l).2.2⟩⟩
  nc6 a b b' c' h k := by
    rw [chi_zt] at k; have k' := (vn_p3.mp k).1; exact (vn_p3n k'.1 k'.2.1 k'.2.2).mp k ⟨rfl, .inr ⟨cV_refl _, (chi_one.mp h).2.2⟩⟩
  l1 a b c a' b' c' h l m n := by
    rw [chi_zt] at h; rw [chi_one] at *; exact ⟨h, m.2.1, p3_lt1 l.2.2 m.2.2 n.2.2⟩
  l2 a b c b' c' h l m := by
    rw [chi_zt] at h; rw [chi_one] at *; exact ⟨h, m.2.1, p3_lt2 l.2.2 m.2.2⟩
  l3 a b c c' h k l := by
    rw [chi_zt] at h k; rw [chi_one] at *; exact ⟨h, k, p3_lt3 l.2.2⟩
  t1 a b c r a' b' c' r' h k l := by
    rw [chi_zt] at h k; rw [chi_one] at *; exact ⟨h, k, vLt_cons.mpr (.inl l.2.2)⟩
  t2 a b c r r' h k l := by
    rw [chi_zt] at h k; rw [chi_one] at *; exact ⟨h, k, vLt_same.mpr l.2.2⟩
  j1 k j := vn_junk (succ_ne_zero _) fun a b c r e => np_not _ _ _ _ (succ_inj _ _ e).symm
  j2 y := vn_junk (cons_ne _ _) fun a b c r e => cons_ne _ _ (cons_inj.mp e).1.symm
  j3 k j y := vn_junk (cons_ne _ _) fun a b c r e => np_not _ _ _ _ (succ_inj _ _ (cons_inj.mp e).1).symm
  j4 a y := vn_junk (cons_ne _ _) fun a' b c r e => cons_ne _ _ (cons_inj.mp (cons_inj.mp e).1).2.symm
  j5 a k j y := vn_junk (cons_ne _ _) fun a' b c r e => np_not _ _ _ _ (succ_inj _ _ (cons_inj.mp (cons_inj.mp e).1).2).symm

/-! ### They fix the order -/

theorem add_lt_pair (x y : 𝔐.N) : x + y < cons x y := (lt_succ_le _ _).mpr <| by
  rcases zero_or_succ (x + y) with h | ⟨z, h⟩
  · rw [h]; exact zero_le
  · exact (show x + y ≤ (x + y) * (x + y) by rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1), by ring⟩).trans le_self_add
/-- The sizes that the induction needs. -/
theorem z_bc : b + c < p3 a b c := (add_lt_pair b c).trans ((le_add_self).trans_lt ((add_lt_pair a _).trans ((le_self_add).trans_lt (add_lt_pair _ 0))))
theorem z_abc : a + cons b c < p3 a b c := (add_lt_pair a _).trans ((le_self_add).trans_lt (add_lt_pair _ 0))
theorem z_hr' (r0 : r ≠ 0) : p3 a b c + r < tv a b c r := by
  obtain ⟨u, rfl⟩ := (zero_or_succ r).resolve_left r0
  let h := pair a (cons b c)
  have e : ∀ s, tv a b c s = (h + 1 + s) * (h + 1 + s) + (h + 1) + 1 := fun _ => rfl
  rw [lt_iff, e, show p3 a b c = _ from e 0]
  exact ⟨h * (u + 1) + h * (u + 1) + u * (u + 1) + (u + u + 1), by ring⟩
theorem z_hr : p3 a b c + r ≤ tv a b c r := by
  by_cases r0 : r = 0
  · subst r0; rw [_root_.add_zero]
  · exact (z_hr' r0).le

section
variable {E : 𝔐.N → 𝔐.N → 𝔐.N}
theorem Ax.zero (h : Ax E) (h1 : E x y ≠ 1) (h2 : chi x y ≠ 1) : E x y = chi x y := by
  rw [(h.two x y).resolve_right h1, (ax_chi.two x y).resolve_right h2]
theorem Ax.of_iff (h : Ax E) (k : E x y = 1 ↔ chi x y = 1) : E x y = chi x y := by
  by_cases q : chi x y = 1; exacts [(k.mpr q).trans q.symm, h.zero (fun c => q (k.mp c)) q]
/-- E and `chi` agree below n. -/
def Ag (E : 𝔐.N → 𝔐.N → 𝔐.N) (n : 𝔐.N) : Prop := ∀ x y, x + y < n → E x y = chi x y
theorem Ag.nn {n : 𝔐.N} (h : Ag E n) (l : x < n) : Nn E x ↔ Vn x := by rw [← nn_chi, Nn, Nn, h 0 x (by rwa [_root_.zero_add])]
/-- **Which numbers are notations.** -/
theorem Ax.nota (h : Ax E) (z : 𝔐.N) (g : Ag E z) : E 0 z = chi 0 z := by
  refine h.of_iff ?_
  rcases num_cases z with rfl | ⟨a, b, c, r, rfl⟩ | ⟨k, j, rfl⟩ | ⟨y, rfl⟩ | ⟨k, j, y, rfl⟩ | ⟨a, y, rfl⟩ | ⟨a, k, j, y, rfl⟩
  · exact iff_of_false (h.irr 0) (ax_chi.irr 0)
  rotate_left
  · exact iff_of_false (h.j1 _ _) (ax_chi.j1 _ _)
  · exact iff_of_false (h.j2 _) (ax_chi.j2 _)
  · exact iff_of_false (h.j3 _ _ _) (ax_chi.j3 _ _ _)
  · exact iff_of_false (h.j4 _ _) (ax_chi.j4 _ _)
  · exact iff_of_false (h.j5 _ _ _ _) (ax_chi.j5 _ _ _ _)
  have za : a < tv a b c r := (le_self_add.trans_lt z_abc).trans_le (le_self_add.trans z_hr)
  have zb : b < tv a b c r := s2_lt
  have zc : c < tv a b c r := s3_lt
  rcases eq_or_ne r 0 with rfl | r0
  · -- one term
    have H : ∀ {E : 𝔐.N → 𝔐.N → 𝔐.N}, Ax E → E 0 (p3 a b c) = 1 → Nn E a ∧ Nn E b ∧ Nn E c := fun h k => ⟨h.fr _ _ (h.pa _ _ _ _ k), h.fr _ _ (h.pb _ _ _ _ k), h.fr _ _ (h.pc _ _ _ _ k)⟩
    have N : (Nn E a ∧ Nn E b ∧ Nn E c) ↔ (Vn a ∧ Vn b ∧ Vn c) := by rw [g.nn za, g.nn zb, g.nn zc]
    by_cases v : Vn a ∧ Vn b ∧ Vn c
    swap; · exact iff_of_false (fun k => v (N.mp (H h k))) fun k => v (by have := H ax_chi k; simpa only [nn_chi] using this)
    obtain ⟨na, nb, nc⟩ := N.mpr v
    obtain ⟨va, vb, vc⟩ := v
    have ga {x y : 𝔐.N} (l : x ≤ a) (l' : y ≤ cons b c) : E x y = chi x y := g _ _ ((add_le_add l l').trans_lt z_abc)
    have gb {x y : 𝔐.N} (l : x ≤ b) (l' : y ≤ c) : E x y = chi x y := g _ _ ((add_le_add l l').trans_lt z_bc)
    have g0 {y : 𝔐.N} (l : y < p3 a b c) : E 0 y = chi 0 y := g _ _ (by rwa [_root_.zero_add])
    have zbc : c ≤ cons b c := le_add_self.trans (add_lt_pair b c).le
    have zbc' : b ≤ cons b c := le_self_add.trans (add_lt_pair b c).le
    have sa {a b c r : 𝔐.N} : a ≤ tv a b c r := ((le_self_add.trans_lt z_abc).trans_le (le_self_add.trans z_hr)).le
    rcases vn_out vc with rfl | ⟨a', b', c', r', rfl⟩
    · rcases vn_out vb with rfl | ⟨a', b', c', r', rfl⟩
      · exact iff_of_true (h.nz a na) (chi_zt.mpr (vn_p3zz va))
      · have eb : E 0 (tv a' b' c' r') = 1 := (g0 zb).trans (chi_zt.mpr vb)
        by_cases r0 : r' = 0
        · subst r0
          have e := ga le_rfl ((sa (a := a') (b := b') (c := c') (r := 0)).trans zbc')
          by_cases q : chi a a' = 1
          · exact iff_of_false (h.nb3 _ _ _ _ (e.trans q)) (ax_chi.nb3 _ _ _ _ q)
          · exact iff_of_true (h.nb2 _ _ _ _ na eb (e ▸ q)) (ax_chi.nb2 _ _ _ _ (nn_chi.mpr va) (chi_zt.mpr vb) q)
        · exact iff_of_true (h.nb1 _ _ _ _ _ na eb r0) (ax_chi.nb1 _ _ _ _ _ (nn_chi.mpr va) (chi_zt.mpr vb) r0)
    · have ec : E 0 (tv a' b' c' r') = 1 := (g0 zc).trans (chi_zt.mpr vc)
      have nb' := nn_chi.mpr vb
      have na' := nn_chi.mpr va
      have ec' := chi_zt.mpr vc
      by_cases r0 : r' = 0
      · subst r0
        have va' := (vn_p3.mp vc).1.1
        have e1 := ga le_rfl ((sa (a := a') (b := b') (c := c') (r := 0)).trans zbc)
        have e2 := gb le_rfl (le_refl (p3 a' b' c'))
        have e3 : E b b' = chi b b' := gb le_rfl s2_lt.le
        have e4 : E a' a = chi a' a := by
          have := z_abc (a := a) (b := b) (c := p3 a' b' c')
          exact g _ _ ((add_comm a' a ▸ add_le_add_right (a := a) (sa.trans zbc)).trans_lt this)
        cases o : cV a a'
        · have q : chi a a' = 1 := chi_one.mpr ⟨va, va', o⟩
          by_cases q' : chi b (p3 a' b' c') = 1
          · exact iff_of_false (h.nc5 _ _ _ _ _ (e1.trans q) (e2.trans q')) (ax_chi.nc5 _ _ _ _ _ q q')
          · exact iff_of_true (h.nc2 _ _ _ _ _ na nb ec (e1.trans q) (e2 ▸ q')) (ax_chi.nc2 _ _ _ _ _ na' nb' ec' q q')
        · obtain rfl := eq_of_cV va va' o
          by_cases q' : chi b b' = 1
          · exact iff_of_false (h.nc6 _ _ _ _ (e3.trans q')) (ax_chi.nc6 _ _ _ _ q')
          · exact iff_of_true (h.nc3 _ _ _ _ na nb ec (e3 ▸ q')) (ax_chi.nc3 _ _ _ _ na' nb' ec' q')
        · have q : chi a' a = 1 := chi_one.mpr ⟨va', va, cV_gt.mp o⟩
          exact iff_of_true (h.nc4 _ _ _ _ _ na nb ec (e4.trans q)) (ax_chi.nc4 _ _ _ _ _ na' nb' ec' q)
      · exact iff_of_true (h.nc1 _ _ _ _ _ _ na nb ec r0) (ax_chi.nc1 _ _ _ _ _ _ na' nb' ec' r0)
  · -- a sum
    have rp : 0 < r := pos_iff_ne_zero.mpr r0
    have hp : p3 a b c < tv a b c r := (lt_add_of_pos_right _ rp).trans_le z_hr
    have zr : r < tv a b c r := (lt_add_of_pos_left _ (pos_iff_ne_zero.mpr (tv_ne _ _ _ _))).trans_le z_hr
    have e0 : E 0 (p3 a b c) = chi 0 (p3 a b c) := g _ _ (by rwa [_root_.zero_add])
    have er : E 0 r = chi 0 r := g _ _ (by rwa [_root_.zero_add])
    have H : ∀ {E : 𝔐.N → 𝔐.N → 𝔐.N}, Ax E → E 0 (tv a b c r) = 1 → E 0 (p3 a b c) = 1 ∧ E 0 r = 1 := fun h k => ⟨h.fl _ _ (h.pa _ _ _ _ k), (h.pr _ _ _ _ k).resolve_left r0⟩
    by_cases v : chi 0 (p3 a b c) = 1 ∧ chi 0 r = 1
    swap; · exact iff_of_false (fun k => v (by rw [← e0, ← er]; exact H h k)) fun k => v (H ax_chi k)
    rcases vn_out (chi_z.mp v.2).1 with e | ⟨a', b', c', r', rfl⟩
    · exact absurd e r0
    have e : E (p3 a b c) (p3 a' b' c') = chi (p3 a b c) (p3 a' b' c') := by
      have l : p3 a' b' c' ≤ tv a' b' c' r' := le_self_add.trans z_hr
      exact g _ _ ((add_le_add_right l _).trans_lt (z_hr' r0))
    by_cases q : chi (p3 a b c) (p3 a' b' c') = 1
    · exact iff_of_false (fun k => h.dec _ _ _ _ _ _ _ k (e.trans q)) fun k => ax_chi.dec _ _ _ _ _ _ _ k q
    · exact iff_of_true (h.add _ _ _ _ _ _ _ (e0.trans v.1) (er.trans v.2) (e ▸ q)) (ax_chi.add _ _ _ _ _ _ _ v.1 v.2 q)

/-- **First terms.** -/
theorem Ax.head (h : Ax E) (g : Ag E (p3 a b c + p3 a' b' c')) (e : E 0 (p3 a b c) = 1) (e' : E 0 (p3 a' b' c') = 1) (l' : chi (p3 a b c) (p3 a' b' c') = 1) : E (p3 a b c) (p3 a' b' c') = 1 := by
  classical
  obtain ⟨v, v', l⟩ := chi_one.mp l'
  clear l'
  obtain ⟨⟨va, vb, vc⟩, -⟩ := vn_p3.mp v
  obtain ⟨⟨va', vb', vc'⟩, -⟩ := vn_p3.mp v'
  have za : ∀ {a b c : 𝔐.N}, a < p3 a b c := le_self_add.trans_lt z_abc
  have t {x y : 𝔐.N} (l : x + y < p3 a b c + p3 a' b' c') (vx : Vn x) (vy : Vn y) (k : vLt x y) : E x y = 1 := (g _ _ l).trans (chi_one.mpr ⟨vx, vy, k⟩)
  rw [vLt, cV_p3] at l
  cases o : cV a a' <;> rw [o] at l <;> simp only [sel_lt, sel_eq, sel_gt] at l
  · cases o1 : cV b (p3 a' b' c') <;> rw [o1] at l <;> simp only [sel_lt, sel_eq, sel_gt] at l
    · exact h.l1 _ _ _ _ _ _ e (t (add_lt_add za za) va va' o) (t (add_lt_add_left s2_lt _) vb v' o1) (t (add_lt_add_left s3_lt _) vc v' l)
    · unfold zq at l; split_ifs at l
    · cases l
  · obtain rfl := eq_of_cV va va' o
    cases o1 : cV b b' <;> rw [o1] at l <;> simp only [sel_lt, sel_eq, sel_gt] at l
    · exact h.l2 _ _ _ _ _ e (t (add_lt_add s2_lt s2_lt) vb vb' o1) (t (add_lt_add_left s3_lt _) vc v' l)
    · obtain rfl := eq_of_cV vb vb' o1
      exact h.l3 _ _ _ _ e e' (t (add_lt_add s3_lt s3_lt) vc vc' l)
    · have l : vLt (p3 a b c) c' := by rw [← cV_gt]; revert l; cases cV c' (p3 a b c) <;> simp
      exact h.tr _ _ _ (t (add_lt_add_right s3_lt _) v vc' l) (h.pc _ _ _ _ e')
  · cases o1 : cV b' (p3 a b c) <;> rw [o1] at l <;> simp only [sel_lt, sel_eq, sel_gt] at l
    · have l : vLt (p3 a b c) c' := by rw [← cV_gt]; revert l; cases cV c' (p3 a b c) <;> simp
      exact h.tr _ _ _ (t (add_lt_add_right s3_lt _) v vc' l) (h.pc _ _ _ _ e')
    · have := h.pb _ _ _ _ e'; have w := eq_of_cV vb' v o1; rwa [w] at this ⊢
    · exact h.tr _ _ _ (t (add_lt_add_right s2_lt _) v vb' (cV_gt.mp o1)) (h.pb _ _ _ _ e')
/-- True instances of ≺. -/
theorem Ax.true (h : Ax E) (g : Ag E (x + y)) (e : E 0 x = 1) (e' : E 0 y = 1) (l : chi x y = 1) : E x y = 1 := by
  obtain ⟨v, v', l⟩ := chi_one.mp l
  rcases vn_out v with rfl | ⟨a, b, c, r, rfl⟩
  · exact absurd e (h.irr 0)
  rcases vn_out v' with rfl | ⟨a', b', c', r', rfl⟩
  · exact absurd e' (h.irr 0)
  have lr : ∀ {a b c r : 𝔐.N}, r < tv a b c r := (lt_add_of_pos_left _ (pos_iff_ne_zero.mpr (tv_ne _ _ _ _))).trans_le z_hr
  have lp : ∀ {a b c r : 𝔐.N}, p3 a b c ≤ tv a b c r := le_self_add.trans z_hr
  rcases vLt_cons.mp l with l | ⟨l, k⟩
  · exact h.t1 _ _ _ _ _ _ _ _ e e' (h.head (fun x y q => g x y (q.trans_le (add_le_add lp lp))) (h.fl _ _ (h.pa _ _ _ _ e)) (h.fl _ _ (h.pa _ _ _ _ e')) (chi_one.mpr ⟨(vn_head v).1, (vn_head v').1, l⟩))
  · have q := eq_of_cV (vn_head v).1 (vn_head v').1 l
    obtain ⟨rfl, q'⟩ := cons_inj.mp (cons_inj.mp q).1
    obtain ⟨rfl, rfl⟩ := cons_inj.mp q'
    exact h.t2 _ _ _ _ _ e e' ((g _ _ (add_lt_add lr lr)).trans (chi_one.mpr ⟨(vn_head v).2, (vn_head v').2, k⟩))
/-- **The clauses fix the order**: a function of the model that satisfies them is `chi`. -/
theorem ax_unique (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (h : Ax E) (x y : 𝔐.N) : E x y = chi x y := by
  refine ind_sum2 (R := fun x y => E x y = chi x y) (by rdd [hE.app2, fn_chi.app2]) (fun x y g => ?_) x y
  by_cases x0 : x = 0
  · subst x0; exact h.nota y (by rwa [_root_.zero_add] at g)
  by_cases y0 : y = 0
  · subst y0; exact h.zero (fun k => h.irr 0 (h.fl _ _ k)) fun k => ax_chi.irr 0 (ax_chi.fl _ _ k)
  have e1 : E 0 x = chi 0 x := g 0 x (by rw [_root_.zero_add]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr y0))
  have e2 : E 0 y = chi 0 y := g 0 y (by rw [_root_.zero_add]; exact lt_add_of_pos_left _ (pos_iff_ne_zero.mpr x0))
  have H : ∀ {E : 𝔐.N → 𝔐.N → 𝔐.N}, Ax E → E x y = 1 → E 0 x = 1 ∧ E 0 y = 1 := fun h k => ⟨(h.fr _ _ k).resolve_left x0, h.fl _ _ k⟩
  by_cases v : chi 0 x = 1 ∧ chi 0 y = 1
  swap; · exact h.zero (fun k => v (by rw [← e1, ← e2]; exact H h k)) fun k => v (H ax_chi k)
  obtain ⟨v, w⟩ := v
  rcases ax_chi.lin x y v w with l | rfl | l
  · exact (h.true g (e1.trans v) (e2.trans w) l).trans l.symm
  · exact h.zero (h.irr x) (ax_chi.irr x)
  · refine h.zero (fun k => h.irr x (h.tr _ _ _ k (h.true (x := y) (y := x) (by rwa [add_comm]) (e2.trans w) (e1.trans v) l))) fun k => ax_chi.irr x (ax_chi.tr _ _ _ k l)
end
end LogicUnity.CrossRepo.WeakBase.Ram

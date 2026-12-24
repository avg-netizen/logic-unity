import RoadMixedRecogValue

/-!
# Recognized Mixed tapes, part 4: the forest of a source, and Theorem A on forests

`fo`: the forest of a term: in s^a the trees of s after the first one become unmarked items of the root of the first one, then the trees of a become marked items of it.
`pc p j`, `ct p j`: the forest F* below a source row that carries the source p at the level j, without and with the four rows after it. It is defined for every source; nothing is assumed on its word here.
**`le_of_inc`** (Theorem A on forests): if the forest of p goes into that of q, and both are legal, then the value of p is not above that of q, in the order of the library.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open GeminiFiniteProofL2 (cmpCnf CmpPreorder ChainSorted)
open LogicUnity.CrossRepo.MixedRows (Lab L1)
open Alexander313.Carlson (coreBound)
open Ordinal FF

/-! ### The forest -/

/-- The trees after the first one become items of its root, then the trees of I become marked items. -/
def put : FF → FF → FF | .nil, _ => .nil | .cons l x k r, I => .cons l x (k ++ r ++ mark I) .nil
/-- The kid block with the content c. -/
def kb (j : ℕ) (c : FF) : FF := .cons .k false (pad j ++ .cons .n false c .nil) .nil
def fo (j d : ℕ) (C : Fin d → FF) : Tm → FF
  | .nil => .nil
  | .ev _ p => if h : p < d then kb j (C ⟨p, h⟩) else .cons .n false .nil .nil
  | .sq s t => fo j d C s ++ fo j d C t
  | .ex s a => put (fo j d C s) (fo j d C a)
  | .dr s _ => fo j d C s
def fp : FF := .cons .a false (.cons .b false (.cons .g false .nil (.cons .nb false .nil .nil)) .nil) .nil
def pc : Mixed → ℕ → FF
  | .seed, _ => .nil
  | .raise t, j => pc t (j+1)
  | .move a b d K w, j => pc a j ++ .cons .a false (pad j ++ .cons .nc false (fp ++ pc a j) (.cons .nb false (fp ++ pc b j) (fo j d (fun i => fp ++ pc (K i) j) (.tm d 0 w)))) .nil
/-- **The forest below a source row.** -/
def ct (p : Mixed) (j : ℕ) : FF := fp ++ pc p j
def KA (j : ℕ) (A B J : FF) : FF := pad j ++ .cons .nc false A (.cons .nb false B J)
/-- The items of a move. -/
def it (j d : ℕ) (K : Fin d → Mixed) (w : List ℕ) : FF := fo j d (fun i => ct (K i) j) (.tm d 0 w)
theorem ct_raise (t : Mixed) (j : ℕ) : ct (.raise t) j = ct t (j+1) := rfl
theorem pc_move (a b : Mixed) (d : ℕ) (K : Fin d → Mixed) (w : List ℕ) (j : ℕ) :
    pc (.move a b d K w) j = pc a j ++ .cons .a false (KA j (ct a j) (ct b j) (it j d K w)) .nil := rfl
theorem ct_move (a b : Mixed) (d : ℕ) (K : Fin d → Mixed) (w : List ℕ) (j : ℕ) :
    ct (.move a b d K w) j = fp ++ (pc a j ++ .cons .a false (KA j (ct a j) (ct b j) (it j d K w)) .nil) := rfl
theorem ct_a (p : Mixed) (j : ℕ) : Has .a (ct p j) := by simp [ct, fp, Has]

/-! ### Its value -/

/-- c is the content of a source; κ its value as a kid. -/
def Src (c : FF) (κ : K) : Prop := ∃ (p : Mixed) (j : ℕ), p.legal ∧ c = ct p j ∧ κ = kp (p.toExpr j)
theorem src_a : ∀ c κ, Src c κ → Has .a c := by rintro _ _ ⟨p, j, _, rfl, _⟩; exact ct_a p j

theorem mark_lk : ∀ {F : FF}, Lk F → Lk (mark F)
  | .nil, _ => ⟨nofun, nofun⟩
  | .cons l x k r, h => by
    have i := mark_lk (F := r) ⟨fun q => h.1 (.inr (.inr q)), fun q => h.2 (.inr (.inr q))⟩
    exact ⟨fun q => q.elim (fun q => h.1 (.inl q)) (Or.elim · (fun q => h.1 (.inr (.inl q))) i.1), fun q => q.elim (fun q => h.2 (.inl q)) (Or.elim · (fun q => h.2 (.inr (.inl q))) i.2)⟩
theorem lk_app {F G : FF} : Lk (F ++ G) ↔ Lk F ∧ Lk G := by simp only [Lk, has_app]; tauto
/-- All roots are rows n. -/
def Nn : FF → Prop | .nil => True | .cons l _ _ r => l = .n ∧ Nn r
theorem nn_app : ∀ {F G : FF}, Nn F → Nn G → Nn (F ++ G) | .nil, _, _, h => h | .cons _ _ _ _, _, h, h' => ⟨h.1, nn_app h.2 h'⟩
theorem Vl.mark {P : FF → K → Prop} : ∀ {F : FF} (S : K), Nn F → Lk F → Vl P S (mark F) (S * ω ^ su F)
  | .nil, S, _, _ => by simpa [FF.mark, su] using Vl.nil S
  | .cons l x k r, S, n, h => by
    obtain ⟨rfl, n⟩ := n
    have a : Lk k := ⟨fun q => h.1 (.inr (.inl q)), fun q => h.2 (.inr (.inl q))⟩
    have b : Lk r := ⟨fun q => h.1 (.inr (.inr q)), fun q => h.2 (.inr (.inr q))⟩
    refine .lnk a ?_
    rw [su, opow_add, ← mul_assoc]
    exact Vl.mark _ n b

section
variable {j d : ℕ} {C : Fin d → FF}
theorem fo_unf : ∀ t : Tm, Unf (fo j d C t)
  | .nil => trivial
  | .ev _ p => by rw [fo]; split_ifs <;> exact ⟨rfl, trivial⟩
  | .sq s t => by rw [fo, unf_app]; exact ⟨fo_unf s, fo_unf t⟩
  | .ex s a => by
    have := fo_unf s
    rw [fo]
    cases e : fo j d C s with
    | nil => trivial
    | cons => rw [e] at this; exact ⟨this.1, trivial⟩
  | .dr s _ => by rw [fo]; exact fo_unf s
/-- A term of links. -/
theorem fo_ge : ∀ {t : Tm}, Ge d t → Lk (fo j d C t) ∧ Nn (fo j d C t) ∧ su (fo j d C t) = dv (fun _ => 1) t
  | .nil, _ => ⟨⟨nofun, nofun⟩, trivial, rfl⟩
  | .ev _ p, h => by
    have h : d ≤ p := h
    rw [fo, dif_neg (by omega)]
    exact ⟨by simp [Lk, Has], ⟨rfl, trivial⟩, by simp [su, iv, dv]⟩
  | .sq s t, h => by
    obtain ⟨a, b, c⟩ := fo_ge h.1
    obtain ⟨a', b', c'⟩ := fo_ge h.2
    rw [fo]
    exact ⟨lk_app.mpr ⟨a, a'⟩, nn_app b b', by rw [su_app, c, c', dv]⟩
  | .ex s a, h => by
    obtain ⟨x, y, z⟩ := fo_ge h.1
    obtain ⟨x', y', z'⟩ := fo_ge h.2
    have u := fo_unf (j := j) (C := C) s
    rw [fo, dv, ← z, ← z']
    cases e : fo j d C s with
    | nil => exact ⟨⟨nofun, nofun⟩, trivial, by simp [put, su]⟩
    | cons l b k r =>
      rw [e] at x y u
      obtain ⟨rfl, y⟩ := y
      have p : Lk k := ⟨fun q => x.1 (.inr (.inl q)), fun q => x.2 (.inr (.inl q))⟩
      have q : Lk r := ⟨fun q => x.1 (.inr (.inr q)), fun q => x.2 (.inr (.inr q))⟩
      have t : Lk (k ++ r ++ mark (fo j d C a)) := lk_app.mpr ⟨lk_app.mpr ⟨p, q⟩, mark_lk x'⟩
      refine ⟨⟨fun q => ?_, fun q => ?_⟩, ⟨rfl, trivial⟩, ?_⟩
      · rcases q with q | q | q
        · cases q
        · exact t.1 q
        · exact q
      · rcases q with q | q | q
        · cases q
        · exact t.2 q
        · exact q
      · rw [put, su, su, su, add_zero, iv_app, iv_app, iv_mark, iv_unf _ u.2]
  | .dr s _, h => by rw [fo]; exact fo_ge (t := s) h.1
/-- Outside the exponents all roots are kid rows. -/
theorem fo_top : ∀ {t : Tm}, Bs d d t → top .n (fo j d C t) = 0
  | .nil, _ => rfl
  | .ev _ p, h => by rw [fo, dif_pos (show p < d from h)]; rfl
  | .sq s t, h => by rw [fo, top_app, fo_top h.1, fo_top h.2]
  | .ex s a, h => by
    have := fo_top (t := s) h.1
    rw [fo]
    cases e : fo j d C s with
    | nil => rfl
    | cons l x k r =>
      rw [e] at this
      simp only [top] at this
      simp only [put, top]
      omega
  | .dr s _, h => by rw [fo]; exact fo_top (t := s) h.1
/-- The forest of a term with the kids C, of the values k, has the value of the term. -/
theorem fo_vl {P : FF → K → Prop} {ρ : ℕ → K} (hC : ∀ i : Fin d, P (C i) (ρ i)) : ∀ {t : Tm}, Bs d d t → Vl P 0 (fo j d C t) (dv ρ t)
  | .nil, _ => .nil 0
  | .ev _ p, h => by
    have h : p < d := h
    rw [fo, dif_pos h, kb, dv]
    have : Vl P 0 (.cons .n false (C ⟨p, h⟩) .nil) (0 + ρ p) := .src (hC ⟨p, h⟩) (.nil _)
    simpa using Vl.kid (S := 0) (j := j) this (.nil _)
  | .sq s t, h => by
    have a := fo_vl hC h.1
    obtain ⟨e, q, f⟩ := (fo_vl hC h.2).add (fo_unf t)
    rw [zero_add] at q
    rw [fo, dv, q]
    exact a.app (f _)
  | .ex s a, h => by
    have x := fo_vl hC h.1
    obtain ⟨y, z, w⟩ := fo_ge (j := j) (C := C) h.2
    have u := fo_unf (j := j) (C := C) s
    have n := fo_top (j := j) (C := C) (t := s) h.1
    rw [fo, dv, ← w]
    generalize fo j d C s = F at x u n
    generalize dv ρ s = E at x
    cases x with
    | nil => simpa [put] using Vl.nil (P := P) 0
    | src a b => simp [top] at n
    | @kid _ e _ j' I r i b =>
      rw [zero_add] at b
      have : Vl P 0 (pad j' ++ (I ++ r ++ mark (fo j d C a)) |> fun X => .cons .k false X .nil) (0 + E * ω ^ su (fo j d C a)) :=
        .kid ((i.app b).app (Vl.mark _ z y)) (.nil _)
      simpa [put] using this
    | lnk => cases u.1
  | .dr s _, h => by rw [fo, dv]; exact fo_vl (t := s) hC h.1
end
/-- The items of a legal move have the value of its sum. -/
theorem it_vl {a b : Mixed} {d : ℕ} {K : Fin d → Mixed} {w : List ℕ} (l : (Mixed.move a b d K w).legal) (j : ℕ) :
    Vl (fun c κ => ∃ i, c = ct (K i) j ∧ κ = kp ((K i).toExpr j)) 0 (it j d K w) (ph (scriptToCnf d (fun i => (K i).toExpr j) (Script.read d w))) := by
  rw [ph_read fun i => g_expr _ _]
  refine fo_vl (fun i => ⟨i, rfl, by simp [rh]⟩) (bs_tm w 0 ?_)
  exact fun k h => ((TapeText.legal_t d a b .seed K w).2.2.mp l).2.2.2 k h

/-! ### Order -/

theorem kp_le {u v : Expr} (h : pos u ≤ pos v) : kp u ≤ kp v := opow_le_opow_right omega0_pos (mul_le_mul' le_rfl (add_le_add_left h 1))
theorem core_pos : (0 : K) < coreBound := (bot_le : (0 : K) ≤ _).trans_lt (nonote_repr_lt_coreBound 0)
theorem kp_lt {u v : Expr} (h : pos u < pos v) : kp u < kp v :=
  (opow_lt_opow_iff_right one_lt_omega0).mpr ((mul_lt_mul_iff_right₀ core_pos).mpr (by simpa [Order.lt_add_one_iff, Order.add_one_le_iff] using h))
theorem pos_of_kp {u v : Expr} (h : kp u ≤ kp v) : pos u ≤ pos v := not_lt.mp fun k => (kp_lt k).not_ge h
/-- Below a power of ω, sums stay below. -/
theorem kp_add {u v : K} {e : Expr} (hu : u < kp e) (hv : v ≤ kp e) : u + v ≤ kp e :=
  (add_le_add_right hv u).trans (add_of_omega0_opow_le hu le_rfl).le

/-! ### The cut -/

theorem Inc.cut {m : Md} {Z G : FF} (h : Inc m Z G) {l : Lab} (d : l.dir = true) : ∀ {F F' k : FF} {x : Bool}, Z = F ++ .cons l x k F' →
    ∃ G₁ y k' G₂, G = G₁ ++ .cons l y k' G₂ ∧ Inc .top k k' ∧ Inc m F' G₂ := by
  induction h with
  | nil => intro F F' k x e; cases F <;> cases e
  | @mat m l₁ x₁ y₁ k₁ r₁ k₂ r₂ a b h h' _ i =>
    intro F F' k x e
    cases F with
    | nil =>
      simp only [nil_app, FF.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨.nil, _, _, _, rfl, h, h'⟩
    | cons l₃ x₃ k₃ r₃ =>
      simp only [cons_app, FF.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, e⟩ := e
      obtain ⟨G₁, y, k', G₂, rfl, p, q⟩ := i e
      exact ⟨.cons _ _ _ G₁, y, k', G₂, rfl, p, q⟩
  | @down m l₁ y₁ X Y Z k₁ r₁ e h h' _ i =>
    intro F F' k x e'
    rcases Inc.split (e.symm.trans e') with ⟨M, a, b⟩ | ⟨M, a, b⟩
    · cases M with
      | nil =>
        obtain ⟨G₁, y, k', G₂, rfl, p, q⟩ := i (F := .nil) (F' := F') (k := k) (x := x) b.symm
        exact ⟨.cons _ _ _ G₁, y, k', G₂, rfl, p, q⟩
      | cons l₃ x₃ k₃ r₃ =>
        simp only [cons_app, FF.cons.injEq] at b
        obtain ⟨rfl, rfl, rfl, b⟩ := b
        have := (h.top_le d).2 (sub_top _ _)
        subst a
        simp [top] at this
    · obtain ⟨G₁, y, k', G₂, rfl, p, q⟩ := i b
      exact ⟨.cons _ _ _ G₁, y, k', G₂, rfl, p, q⟩
theorem cut_eq {l : Lab} : ∀ {G₁ G₂ X Y k k' : FF} {y y' : Bool}, top l X = 0 → top l Y = 0 → G₁ ++ .cons l y k G₂ = X ++ .cons l y' k' Y → G₁ = X ∧ k = k' ∧ G₂ = Y
  | .nil, _, .nil, _, _, _, _, _, _, _, h => by simp only [nil_app, FF.cons.injEq] at h; exact ⟨rfl, h.2.2.1, h.2.2.2⟩
  | .nil, _, .cons _ _ _ _, _, _, _, _, _, a, _, h => by
    simp only [nil_app, cons_app, FF.cons.injEq] at h
    simp [top, h.1.symm] at a
  | .cons _ _ _ r, G₂, .nil, Y, _, _, _, _, _, b, h => by
    simp only [nil_app, cons_app, FF.cons.injEq] at h
    rw [← h.2.2.2, top_app] at b
    simp [top] at b
  | .cons _ _ _ r, G₂, .cons _ _ _ r', Y, _, _, _, _, a, b, h => by
    simp only [cons_app, FF.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    simp only [top] at a
    obtain ⟨rfl, c, d⟩ := cut_eq (by omega) b h
    exact ⟨rfl, c, d⟩
theorem has_top {x : Lab} : ∀ {F : FF}, ¬ Has x F → top x F = 0
  | .nil, _ => rfl
  | .cons l _ k r, h => by
    simp only [Has, not_or] at h
    simp [top, h.1, has_top h.2.2]
/-- A list goes into one tree whose root has another label: it goes below the root. -/
theorem Inc.inside {m : Md} {l : Lab} {y : Bool} {k F : FF} (h : Inc m F (.cons l y k .nil)) (t : top l F = 0) : Inc (m.sub y) F k := by
  cases h with
  | nil => exact .nil _ _
  | mat => simp [top] at t
  | @down _ _ _ X Y _ _ _ e h h' =>
    cases h'
    rw [e, app_nil]; exact h
theorem Vl.top {P : FF → K → Prop} {S E : K} {F : FF} (v : Vl P S F E) {l : Lab} (n : l ≠ .n) (k : l ≠ .k) : FF.top l F = 0 := by
  induction v with
  | nil => rfl
  | src _ _ i => simp [FF.top, i, n.symm]
  | kid _ _ _ i => simp [FF.top, i, k.symm]
  | lnk _ _ i => simp [FF.top, i, n.symm]
/-- A piece that goes into a list of items goes into the content of a kid. -/
theorem Vl.piece {Q : FF → K → Prop} {S E : K} {J : FF} (v : Vl Q S J E) : ∀ {m : Md} {k : FF}, Inc m (.cons .a false k .nil) J →
    ∃ c κ m', Q c κ ∧ κ ≤ E ∧ Inc m' (.cons .a false k .nil) c := by
  induction v with
  | nil => intro m k h; exact (Inc.not_nil h).elim
  | src q v i =>
    intro m k h
    rcases h.one with ⟨e, _⟩ | h | h
    · cases e
    · exact ⟨_, _, _, q, le_add_self.trans v.le, h⟩
    · exact i h
  | kid _ w i j =>
    intro m k h
    rcases h.one with ⟨e, _⟩ | h | h
    · cases e
    · rcases h.one_app with h | h
      · exact (pad_has (by simp) (by simp) (by simp) _ (h.has (x := .a) (by simp [Has]))).elim
      · obtain ⟨c, κ, m', a, b, d⟩ := i h
        exact ⟨c, κ, m', a, b.trans (le_add_self.trans w.le), d⟩
    · exact j h
  | lnk q _ i =>
    intro m k h
    rcases h.one with ⟨e, _⟩ | h | h
    · cases e
    · exact (q.1 (h.has (by simp [Has]))).elim
    · exact i h

/-! ### The claims (M) and (R) -/

/-- (M): a piece in the forest of q belongs to a source that is not above q. (R): sums of kids in the forest of q. -/
def MR (q : Mixed) : Prop := ∀ j,
  (∀ (m : Md) (i : ℕ) (a b : Mixed) (d : ℕ) (K : Fin d → Mixed) (w : List ℕ), (Mixed.move a b d K w).legal →
    Inc m (.cons .a false (KA i (ct a i) (ct b i) (it i d K w)) .nil) (ct q j) → pos ((Mixed.move a b d K w).toExpr i) ≤ pos (q.toExpr j)) ∧
  ∀ (m : Md) (F : FF) (E : K), Unf F → Vl Src 0 F E → Inc m F (ct q j) → E ≤ kp (q.toExpr j)

theorem seed_le (e : Expr) : cmpExpr .seed e ≠ .gt := by cases e <;> simp [cmpExpr, cmpExprFuel]
theorem MR.le {q : Mixed} (h : MR q) : ∀ (p : Mixed) (i j : ℕ), p.legal → Inc .top (ct p i) (ct q j) → pos (p.toExpr i) ≤ pos (q.toExpr j)
  | .seed, _, _, _, _ => pos_le (g_expr _ _) (seed_le _)
  | .raise t, i, j, l, k => MR.le h t (i+1) j l k
  | .move a b d K w, i, j, l, k => (h j).1 .top i a b d K w l (by rw [ct, pc_move] at k; exact k.snd.snd)

theorem fp_c : ¬ Has .c fp := by simp [fp, Has]
theorem KA_c (i : ℕ) (A B J : FF) : Has .c (.cons .a false (KA i A B J) .nil) := by
  have := pad_top i
  simp only [Has, KA, has_app]
  refine .inr (.inl (.inl ?_))
  by_contra k
  rw [has_top k] at this; omega
/-- Kids do not go to the four rows after a source row. -/
theorem Vl.fp {S E : K} {F G : FF} {m : Md} (v : Vl Src S F E) (u : Unf F) (h : Inc m F (fp ++ G)) : Inc m F G := by
  obtain ⟨X, Y, rfl, a, b⟩ := h.tgt
  suffices X = .nil by subst this; exact b
  obtain ⟨M, w, -⟩ := v.split
  have uX := ((unf_app _ _).mp u).1
  have n : ¬ Has .n X := fun q => by have := a.has q; simp [MixedRecog.fp, Has] at this
  have k : ¬ Has .k X := fun q => by have := a.has q; simp [MixedRecog.fp, Has] at this
  cases w with
  | nil => rfl
  | src => simp [Has] at n
  | kid => simp [Has] at k
  | lnk => cases uX.1

theorem KA_a {i j : ℕ} {A B J A' B' J' : FF} (hJ : top .c J = 0) (hJ' : top .c J' = 0) (n : top .nc J' = 0) (n' : top .nb J' = 0)
    (h : Inc .top (KA i A B J) (KA j A' B' J')) : i ≤ j ∧ Inc .top A A' ∧ Inc .top B B' ∧ Inc .top J J' := by
  have t := (h.top_le (x := .c) rfl).1
  simp only [KA, top_app, top, pad_top, hJ, hJ'] at t
  simp at t
  obtain ⟨G₁, y, k, G₂, e, a, b⟩ := h.cut (l := .nc) rfl (F := pad i) rfl
  obtain ⟨-, rfl, rfl⟩ := cut_eq (has_top (pad_has (by simp) (by simp) (by simp) j)) (by simpa [top] using n) e.symm
  obtain ⟨G₁, y, k, G₂, e, a', b'⟩ := b.cut (l := .nb) rfl (F := .nil) rfl
  obtain ⟨-, rfl, rfl⟩ := cut_eq (X := .nil) rfl n' e.symm
  exact ⟨by omega, a, a', b'⟩

theorem mr : ∀ q : Mixed, q.legal → MR q
  | .seed, _, j => by
    refine ⟨fun m i a b d K w _ h => ?_, fun m F E u v h => ?_⟩
    · have := h.has (KA_c _ _ _ _)
      simp [ct, pc, fp, Has] at this
    · have h := v.fp u (G := .nil) h
      cases h
      cases v; exact bot_le
  | .raise t, l, j => mr t l (j+1)
  | .move a' b' d' K' w', l, j => by
    obtain ⟨la, lb, lK, -⟩ := (TapeText.legal_t d' a' b' .seed K' w').2.2.mp l
    have A := mr a' la
    have B := mr b' lb
    have C := fun i => mr (K' i) (lK i)
    let s : Cnf := scriptToCnf d' (fun i => (K' i).toExpr j) (Script.read d' w')
    have gs : GS s := gs_script (fun i => g_expr _ _) _
    have cs : ChainSorted s := GeminiFiniteProofL2.scriptToCnf_sorted L1 _ _ _
    have V := it_vl l j
    have ge := g_expr (.move a' b' d' K' w') j
    have e : (Mixed.move a' b' d' K' w').toExpr j = .move j (a'.toExpr j) (b'.toExpr j) s := rfl
    -- the laws
    have pa : pos (a'.toExpr j) < pos ((Mixed.move a' b' d' K' w').toExpr j) := pos_lt (g_expr _ _) ge (by rw [e]; exact L1.move_p_lt _ _ _ _)
    have pb : pos (b'.toExpr j) ≤ pos ((Mixed.move a' b' d' K' w').toExpr j) := pos_le ge (by rw [e]; exact L1.move_q_le _ _ _ _)
    have pb' : ph s ≠ 0 → pos (b'.toExpr j) < pos ((Mixed.move a' b' d' K' w').toExpr j) := fun h => pos_lt (g_expr _ _) ge (by
      cases c : cmpExpr (b'.toExpr j) ((Mixed.move a' b' d' K' w').toExpr j) with
      | lt => rfl
      | eq => rw [e] at c; exact (h (by rw [L1.move_q_eq_nil _ _ _ _ c]; rfl)).elim
      | gt => rw [e] at c; exact (L1.move_q_le _ _ _ _ c).elim)
    have ps : ph s ≤ kp ((Mixed.move a' b' d' K' w').toExpr j) := by
      have := (ph_le (y := [(some ((Mixed.move a' b' d' K' w').toExpr j), 0)]) gs (fun u f m => by simp at m; rw [m.1]; exact ge) cs trivial).mp (by rw [e]; exact L1.move_c_le _ _ _ _)
      simpa [ph, eo, kp, repr_nil] using this
    generalize (Mixed.move a' b' d' K' w').toExpr j = x at *
    have sub : ∀ c κ, (∃ i, c = ct (K' i) j ∧ κ = kp ((K' i).toExpr j)) → (∀ c₁ κ₁, Src c₁ κ₁ → Inc .top c₁ c → κ₁ ≤ κ) ∧ ∀ m F E, Unf F → Vl Src 0 F E → Inc m F c → E ≤ κ := by
      rintro _ _ ⟨i, rfl, rfl⟩
      refine ⟨?_, (C i j).2⟩
      rintro _ _ ⟨p, i₁, l₁, rfl, rfl⟩ h
      exact kp_le ((C i).le p i₁ j l₁ h)
    refine ⟨fun m i a b d K w l₁ h => ?_, fun m F E u v h => ?_⟩
    · have hc := KA_c i (ct a i) (ct b i) (it i d K w)
      have inA {m : Md} (h : Inc m (.cons .a false (KA i (ct a i) (ct b i) (it i d K w)) .nil) (ct a' j)) := ((A j).1 m i a b d K w l₁ h).trans pa.le
      rw [ct_move] at h
      rcases h.one_app with h | h
      · exact (fp_c (h.has hc)).elim
      rcases h.one_app with h | h
      · exact inA (h.left fp)
      rcases h.one with ⟨_, h⟩ | h | h
      · have V₁ := it_vl l₁ i
        have V₁' : Vl Src 0 (it i d K w) _ := V₁.mono (by rintro _ _ ⟨i₁, rfl, rfl⟩; exact ⟨K i₁, i, ((TapeText.legal_t d a b .seed K w).2.2.mp l₁).2.2.1 i₁, rfl, rfl⟩)
        obtain ⟨la₁, lb₁, -, -⟩ := (TapeText.legal_t d a b .seed K w).2.2.mp l₁
        obtain ⟨t, ha, hb, hJ⟩ := KA_a (V₁.top (by simp) (by simp)) (V.top (by simp) (by simp)) (V.top (by simp) (by simp)) (V.top (by simp) (by simp)) h
        have S := V.sums src_a sub V₁' (.inl rfl) hJ le_rfl
        rw [e]
        exact pos_le (by rw [← e]; exact ge) (L1.cmpExpr_move_mono t (le_of_pos (g_expr _ _) (g_expr _ _) (A.le a i j la₁ ha)) (le_of_pos (g_expr _ _) (g_expr _ _) (B.le b i j lb₁ hb))
          ((ph_le (gs_script (fun i => g_expr _ _) _) gs (GeminiFiniteProofL2.scriptToCnf_sorted L1 _ _ _) cs).mpr S))
      · rcases h.one_app with h | h
        · exact (pad_has (by simp) (by simp) (by simp) _ (h.has (x := .a) (by simp [Has]))).elim
        rcases h.one with ⟨e, _⟩ | h | h
        · cases e
        · exact inA h
        rcases h.one with ⟨e, _⟩ | h | h
        · cases e
        · exact ((B j).1 _ i a b d K w l₁ h).trans pb
        · obtain ⟨_, _, m', ⟨i₁, rfl, rfl⟩, le, h⟩ := V.piece h
          exact ((C i₁ j).1 m' i a b d K w l₁ h).trans (pos_of_kp (le.trans ps))
      · exact (Inc.not_nil h).elim
    · rw [ct_move] at h
      have h := v.fp u h
      obtain ⟨F₁, F₂, rfl, h₁, h₂⟩ := h.tgt
      obtain ⟨u₁, u₂⟩ := (unf_app _ _).mp u
      obtain ⟨E₁, v₁, v₂⟩ := v.split
      obtain ⟨E₂, rfl, f₂⟩ := v₂.add u₂
      have v₂ := f₂ 0
      rw [zero_add] at v₂
      have h₂ := h₂.inside (v₂.top (by simp) (by simp))
      have h₂ := v₂.strip src_a (.inr u₂) h₂
      obtain ⟨F₃, F₄, rfl, h₃, h₄⟩ := Inc.tgt (G := .cons .nc false (ct a' j) .nil) h₂
      obtain ⟨u₃, u₄⟩ := (unf_app _ _).mp u₂
      obtain ⟨E₃, v₃, v₄⟩ := v₂.split
      obtain ⟨E₄, rfl, f₄⟩ := v₄.add u₄
      have v₄ := f₄ 0
      rw [zero_add] at v₄
      obtain ⟨F₅, F₆, rfl, h₅, h₆⟩ := Inc.tgt (G := .cons .nb false (ct b' j) .nil) h₄
      obtain ⟨u₅, u₆⟩ := (unf_app _ _).mp u₄
      obtain ⟨E₅, v₅, v₆⟩ := v₄.split
      obtain ⟨E₆, rfl, f₆⟩ := v₆.add u₆
      have v₆ := f₆ 0
      rw [zero_add] at v₆
      have r₁ := (A j).2 _ _ _ u₁ v₁ (h₁.left fp)
      have r₃ := (A j).2 _ _ _ u₃ v₃ (h₃.inside (v₃.top (by simp) (by simp)))
      have r₅ := (B j).2 _ _ _ u₅ v₅ (h₅.inside (v₅.top (by simp) (by simp)))
      have r₆ := V.sums src_a sub v₆ (.inr u₆) h₆ le_rfl
      have pa := kp_lt pa
      refine kp_add (r₁.trans_lt pa) (kp_add (r₃.trans_lt pa) ?_)
      by_cases z : ph s = 0
      · have : E₆ = 0 := le_antisymm (r₆.trans z.le) bot_le
        rw [this, add_zero]
        exact r₅.trans (kp_le pb)
      · exact kp_add (r₅.trans_lt (kp_lt (pb' z))) (r₆.trans ps)

/-- **Theorem A on forests.** The rows in front stand for the first source row of a tape. -/
theorem le_of_inc {p q : Mixed} (l : p.legal) (k : q.legal) (h : Inc .top (.cons .n false (ct p 0) .nil) (.cons .n false (ct q 0) .nil)) : p.cmp q ≠ .gt := by
  refine le_of_pos (g_expr p 0) (g_expr q 0) ?_
  rcases h.one with ⟨_, h⟩ | h | h
  · exact (mr q k).le p 0 0 l h
  · have := (mr q k 0).2 _ (.cons .n false (ct p 0) .nil) _ ⟨rfl, trivial⟩ (.src ⟨p, 0, l, rfl, rfl⟩ (.nil _)) h
    rw [zero_add] at this
    exact pos_of_kp this
  · exact (Inc.not_nil h).elim
#print axioms le_of_inc
#print axioms it_vl
end LogicUnity.CrossRepo.MixedRecog

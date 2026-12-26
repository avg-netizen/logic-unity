import LogicUnity.CrossRepo.RoadCrossRootFoothillModel
import LogicUnity.CrossRepo.LaverFBridge

/-!
# What it costs that no product is trivial

`nontrivial_iff`: a model of the laws of `FoothillChain.Laws` in which no element is trivial
(`crit a < ⊤`) and below each critical point there are only finitely many critical points exists
if and only if every one-generator term is different from the identity in some dyadic Laver
table. The right side is one of the known equivalent forms of the totality of Laver's function
(R. Dougherty and T. Jech, *Finite left-distributive algebras and embedding algebras*), which is
not provable in primitive recursive arithmetic. So no toy with these properties is cheap.

The proof compares the left powers of an element with a Laver table; compare J. Van Name,
*Generalizations of Laver tables* (arXiv 1812.02761), Theorem 3.10.
-/

namespace LogicUnity.FoothillNontrivial

open Proofs.III25 FoothillChain CrossRepo.LaverFBridge

section Forward

variable {A K : Type*} [LinearOrder K] [OrderTop K] (L : Laws A K)

/-- No trivial element, and finitely many critical points below each critical point. -/
def Tame : Prop :=
  (∀ a, L.crit a < ⊤) ∧ ∀ c, {γ | γ ≤ L.crit c ∧ ∃ x, L.crit x = γ}.Finite

/-- Left powers: `pw a 0 = a`, `pw a (n+1) = pw a n * a`. -/
def pw (a : A) : ℕ → A
  | 0 => a
  | n + 1 => L.op (pw a n) a

/-- The value of a term at `a`. -/
def ev (a : A) : LTerm → A
  | .gen => a
  | .dot s t => L.op (ev a s) (ev a t)

theorem le_act (a c : A) : L.crit c ≤ L.act a (L.crit c) := by
  rcases lt_or_ge (L.crit c) (L.crit a) with h | h
  · rw [L.act_lt a c h]
  · rcases eq_or_lt_of_le (le_top : L.crit c ≤ ⊤) with ht | ht
    · rw [ht, L.act_top]
    · exact (L.lt_act a _ h ht).le

theorem exists_large (hT : Tame L) (a c : A) : ∃ n, L.crit c ≤ L.crit (pw L a n) := by
  by_contra h
  push Not at h
  have := L.length_lt (pw L a) (fun _ => a) (fun _ => rfl) (hT.2 c).toFinset
    (by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact fun hh => absurd hh.1 (not_le.mpr (hT.1 c)))
    0 (2 ^ (hT.2 c).toFinset.card)
    (fun j _ => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨(h _).le, _, rfl⟩)
  exact lt_irrefl _ this

/-- Below `crit c` the left powers of `a` multiply as in a table of the least size `N` for which
the `N`-th power reaches `crit c`. -/
theorem agree_table (a c : A) {N : ℕ} (hN : 0 < N) (hc : L.crit c ≤ L.crit (pw L a (N - 1))) :
    ∀ d x, x + d = N → 0 < x → ∀ y, 0 < y → y ≤ N →
      L.agree (L.crit c) (L.op (pw L a (x - 1)) (pw L a (y - 1)))
        (pw L a (value N x y - 1)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro x hx x0 y y0 yN
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have : x = N := by omega
      subst this
      rw [(value_source x).top y0 yN]
      exact L.coherent _ _ _ hc
    · have xN : x < N := by omega
      induction y, y0 using Nat.le_induction with
      | base =>
        rw [(value_source N).first x0 xN]
        obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        exact L.refl _ _
      | succ y y1 ihy =>
        have hy := ihy (by omega)
        have r := value_range x0 xN.le y1 (by omega : y ≤ N)
        rw [(value_source N).next x0 xN y1 (by omega)]
        have h2 := ihd (N - value N x y) (by have := r.2.2 xN; omega) (value N x y)
          (by have := r.2.1; omega) r.1 (x + 1) (by omega) (by omega)
        have e : L.op (pw L a (x - 1)) (pw L a (y + 1 - 1)) =
            L.op (L.op (pw L a (x - 1)) (pw L a (y - 1))) (pw L a (x + 1 - 1)) := by
          obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
          obtain ⟨l, rfl⟩ : ∃ l, x = l + 1 := ⟨x - 1, by omega⟩
          exact L.ld _ _ _
        rw [e]
        exact L.trans _ _ _ _ (L.op_left _ _ _ _ hy) h2

theorem crit_le_of_agree {c x y : A} (h : L.agree (L.crit c) x y) (hx : L.crit c ≤ L.crit x) :
    L.crit c ≤ L.crit y := by
  by_contra hy
  rw [not_le] at hy
  have := L.agree_crit _ _ _ (L.symm _ _ _ h) hy
  exact absurd (this ▸ hx) (not_le.mpr hy)

/-- If no element is trivial and the left powers of one element `a` reach every critical point,
then every one-generator term is nontrivial in some dyadic Laver table. -/
theorem levels_of_unbounded (hnt : ∀ x, L.crit x < ⊤) (a : A)
    (hpw : ∀ c, ∃ n, L.crit c ≤ L.crit (pw L a n)) (t : LTerm) : ∃ n, evalL n t ≠ 2 ^ n := by
  classical
  set c := L.op (ev L a t) (ev L a t) with hcdef
  have hlt : L.crit (ev L a t) < L.crit c := by
    rw [hcdef, L.crit_op]; exact L.lt_act _ _ le_rfl (hnt _)
  have hex := hpw c
  set M := Nat.find hex with hM
  have hc : L.crit c ≤ L.crit (pw L a (M + 1 - 1)) := Nat.find_spec hex
  have hmin : ∀ x, 0 < x → x ≤ M + 1 → L.crit c ≤ L.crit (pw L a (x - 1)) → x = M + 1 := by
    intro x x0 xM hx
    have := Nat.find_min' hex hx
    omega
  have tab := fun x y (x0 : 0 < x) (xN : x ≤ M + 1) (y0 : 0 < y) (yN : y ≤ M + 1) =>
    agree_table L a c (Nat.succ_pos M) hc (M + 1 - x) x (by omega) x0 y y0 yN
  have top : TopColumn (M + 1) := by
    intro x x0 xN
    have r := value_range x0 xN (Nat.succ_pos M) le_rfl
    refine hmin _ r.1 r.2.1 (crit_le_of_agree L (tab x (M + 1) x0 xN (Nat.succ_pos M) le_rfl) ?_)
    exact (hc.trans (le_act L (pw L a (x - 1)) (pw L a (M + 1 - 1)))).trans
      (L.crit_op _ _).ge
  obtain ⟨m, hm⟩ := (topColumn_iff_dyadic (Nat.succ_pos M)).1 top
  simp only [Nat.succ_eq_add_one] at hm tab hc
  rw [hm] at tab hc
  have key : ∀ s, L.agree (L.crit c) (ev L a s) (pw L a (evalL m s - 1)) := by
    intro s
    induction s with
    | gen => exact L.refl _ _
    | dot s u hs hu =>
      obtain ⟨h1, h2⟩ := evalL_range m s
      obtain ⟨h3, h4⟩ := evalL_range m u
      refine L.trans _ _ _ _ (L.op_left _ _ _ _ hs) (L.trans _ _ _ _ ?_ (tab _ _ h1 h2 h3 h4))
      exact L.mono _ _ _ _ (le_act L _ _) (L.op_right _ _ _ _ hu)
  refine ⟨m, fun h => ?_⟩
  have h1 := key t
  rw [h] at h1
  exact absurd (crit_le_of_agree L (L.symm _ _ _ h1) hc) (not_le.mpr hlt)

/-- In a tame model every one-generator term is nontrivial in some dyadic Laver table. -/
theorem levels_of_tame [Nonempty A] (hT : Tame L) (t : LTerm) : ∃ n, evalL n t ≠ 2 ^ n :=
  levels_of_unbounded L hT.1 (Classical.arbitrary A) (exists_large L hT _) t

end Forward

/-! ### The converse -/

open FoothillModel in
/-- The sequence of the values of a term. -/
def seqOf (t : LTerm) : Seq :=
  ⟨fun n => evalL n t, fun n => ⟨(evalL_range n t).1, (evalL_range n t).2, evalL_proj n t⟩⟩

open FoothillModel in
/-- The model of `FoothillModel.laws`, restricted to the values of terms. -/
noncomputable def termLaws : Laws {s : Seq // ∃ t, s = seqOf t} K where
  op a b := ⟨op a.1 b.1, by
    obtain ⟨s, hs⟩ := a.2
    obtain ⟨t, ht⟩ := b.2
    exact ⟨.dot s t, by rw [hs, ht]; rfl⟩⟩
  act a := laws.act a.1
  crit a := laws.crit a.1
  agree γ a b := laws.agree γ a.1 b.1
  lt_act a := laws.lt_act a.1
  act_top a := laws.act_top a.1
  crit_op a b := laws.crit_op a.1 b.1
  refl γ a := laws.refl γ a.1
  symm γ a b := laws.symm γ a.1 b.1
  trans γ a b c := laws.trans γ a.1 b.1 c.1
  mono γ δ a b := laws.mono γ δ a.1 b.1
  op_left γ a a' b := laws.op_left γ a.1 a'.1 b.1
  op_right γ a b b' := laws.op_right γ a.1 b.1 b'.1
  coherent γ a b := laws.coherent γ a.1 b.1
  agree_crit γ a b := laws.agree_crit γ a.1 b.1
  ld a b c := Subtype.ext (laws.ld a.1 b.1 c.1)

open FoothillModel in
theorem tame_termLaws (h : ∀ t : LTerm, ∃ n, evalL n t ≠ 2 ^ n) : Tame termLaws := by
  have h1 : ∀ a, termLaws.crit a < ⊤ := by
    rintro ⟨_, t, rfl⟩
    refine lt_of_le_of_ne le_top fun hh => ?_
    obtain ⟨n, hn⟩ := h t
    exact hn ((crit_eq_top (seqOf t)).1 hh n)
  refine ⟨h1, fun c => ?_⟩
  rcases crit_cases c.1 with ⟨n, hn⟩ | hn
  · refine ((Set.finite_Iic n).image pt).subset ?_
    rintro γ ⟨hγ, x, rfl⟩
    have hx := h1 x
    change crit x.1 < ⊤ at hx
    change crit x.1 ≤ crit c.1 at hγ
    change crit x.1 ∈ _
    rcases crit_cases x.1 with ⟨m, hm⟩ | hm
    · rw [hm, hn] at hγ
      rw [hm]
      exact ⟨m, by simpa [pt] using hγ, rfl⟩
    · exact absurd hx (by rw [hm]; exact lt_irrefl _)
  · exact absurd (h1 c) (by change ¬ crit c.1 < ⊤; rw [hn]; exact lt_irrefl _)

/-- Tame models exist exactly if every one-generator term is nontrivial in some dyadic table. -/
theorem nontrivial_iff :
    (∃ (A K : Type) (_ : LinearOrder K) (_ : OrderTop K) (L : Laws A K), Nonempty A ∧ Tame L) ↔
      ∀ t : LTerm, ∃ n, evalL n t ≠ 2 ^ n := by
  constructor
  · rintro ⟨A, K, _, _, L, hA, hT⟩ t
    exact levels_of_tame L hT t
  · intro h
    exact ⟨_, _, _, _, termLaws, ⟨⟨seqOf .gen, .gen, rfl⟩⟩, tame_termLaws h⟩

end LogicUnity.FoothillNontrivial

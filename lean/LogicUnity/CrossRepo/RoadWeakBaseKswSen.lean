import LogicUnity.CrossRepo.RoadWeakBaseKswSrc

/-!
# WEAK BASE, a symbol with two exchangeable places, part 2: the sentence, and derivations in RCA₀

**`swSent`**: each sequence of terms over one constant c, g (one place), h (two places) and f (three places) has t_i embedded in t_j for some i < j, where the embedding may exchange the two places of h.
* **`covc_sw_prv`: RCA₀ derives `covcSent ⟹ swSent`**, where `covcSent` is the covering principle for canonical codes. `sw_gf_prv`: RCA₀ derives `swSent ⟹ gfSent` (the terms without h). `fo_sw_prv`: `foSent ⟹ swSent`
  (the same terms with the usual embedding).
* **`covc_sw_between`**: the chain `ntSent ⟹ covcSent ⟹ swSent ⟹ gfSent`.
* `sw_std`: what `swSent` says in ℕ, with the terms and their embedding as inductive types. `swSent_nat`: it is true in ℕ.

Proved later: RCA₀ derives `foSent ⟺ swSent` and `covcSent ⟹ foSent` (`fo_sw_iff_prv`, `covc_fo_prv` in `RoadWeakBaseSwapOrdSen`). The converse `gfSent ⟹ swSent` is not derivable in ACA₀, if ACA₀ with one well-order does not derive a longer one
(`sep_of` in `RoadWeakBaseNextEpsSen`, where the hypothesis is stated). Not proved in this file: anything on the converse `swSent ⟹ covcSent`; for it see `RoadWeakBaseCovOrdSen`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)
open LogicUnity.CrossRepo.WeakBase.Ksw (Exm sig_exm exm_iff exm_nn exm_atom exm_in emb_exm exm_emb covc_good_exm)
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-- The embedding with exchange, as a formula. -/
def dExm : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Exm (v 0) (v 1) :=
  .rec2 (fun 𝔐 _ R s t => (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (R s (t1 t) ∨ R s (t2 t) ∨ R s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((R (t1 s) (t1 t) ∧ R (t2 s) (t2 t) ∧ R (t3 s) (t3 t)) ∨ (lb t = 0 ∧ R (t1 s) (t2 t) ∧ R (t2 s) (t1 t) ∧ R (t3 s) (t3 t))))))) (by dff)
    (fun _ _ _ t => t) (fun _ _ => .var 1) (fun _ _ => sig_exm) (fun _ _ _ _ => exm_iff) fun 𝔐 _ R R' s t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · rw [h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (t2_lt e), h _ _ (t1_lt e)]
def dGsw : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Fou t} Exm := .good (P := fun _ _ t => Fou t) dFou dExm
/-- **Kruskal's theorem for the terms over c, g, h, f, where the embedding may exchange the two places of h.** -/
def swSent : Sentence := dGsw.φ
/-- **What `swSent` says in a model of RCA₀.** -/
theorem tru_swSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 swSent ↔ GoodPairs {t : 𝔐.N | Fou t} Exm := dGsw.tru_iff 𝔐

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- The usual embedding of the same terms is stronger. -/
theorem fo_sw (w : GoodPairs {t : 𝔐.N | Fou t} Emb) : GoodPairs {t : 𝔐.N | Fou t} Exm := fun F f dom => by
  obtain ⟨i, j, l, e⟩ := w F f dom; exact ⟨i, j, l, emb_exm e⟩
/-- On the terms without h the two embeddings agree. -/
theorem sw_gf (w : GoodPairs {t : 𝔐.N | Fou t} Exm) : GoodPairs {t : 𝔐.N | Tgf t} Emb := fun F f dom => by
  obtain ⟨i, j, l, e⟩ := w F f fun n => gf_fo (dom n); exact ⟨i, j, l, exm_emb (dom i) (dom j) e⟩
end

/-- **RCA₀ derives: the covering principle for canonical codes implies Kruskal's theorem for the terms over c, g, h, f with exchange of the two places of h.** -/
theorem covc_sw_prv : Prv RCA (covcSent ⟹ swSent) := prv_imp dCovc dGsw fun _ _ => covc_good_exm
/-- **RCA₀ derives `swSent ⟹ gfSent`.** -/
theorem sw_gf_prv : Prv RCA (swSent ⟹ gfSent) := prv_imp dGsw dGgf fun _ _ => sw_gf
/-- RCA₀ derives `foSent ⟹ swSent`: the usual embedding is one with exchange. -/
theorem fo_sw_prv : Prv RCA (foSent ⟹ swSent) := prv_imp dGfo dGsw fun _ _ => fo_sw
/-- **`swSent` stands between the covering principle for canonical codes and `gfSent`.** -/
theorem covc_sw_between : Prv RCA (ntSent ⟹ covcSent) ∧ Prv RCA (covcSent ⟹ swSent) ∧ Prv RCA (swSent ⟹ gfSent) ∧ Prv RCA (gfSent ⟹ cfSent) :=
  ⟨nt_covc_prv, covc_sw_prv, sw_gf_prv, covc_between.2.2.2.2⟩

/-! ### On ℕ -/

/-- The terms over c, g, h, f. -/
inductive HTm
  | c
  | g (x : HTm)
  | h (x y : HTm)
  | f (x y z : HTm)
namespace HTm
/-- **The embedding of terms with exchange**: s goes into a branch of t, or s and t have the same symbol and the branches are embedded place by place, or both are h and the branches are embedded crosswise. -/
inductive Le : HTm → HTm → Prop
  | c : Le c c
  | g {x x'} : Le x x' → Le (g x) (g x')
  | h {x y x' y'} : Le x x' → Le y y' → Le (h x y) (h x' y')
  | hs {x y x' y'} : Le x y' → Le y x' → Le (h x y) (h x' y')
  | f {x y z x' y' z'} : Le x x' → Le y y' → Le z z' → Le (f x y z) (f x' y' z')
  | g1 {s x} : Le s x → Le s (g x)
  | h1 {s x y} : Le s x → Le s (h x y)
  | h2 {s x y} : Le s y → Le s (h x y)
  | f1 {s x y z} : Le s x → Le s (f x y z)
  | f2 {s x y z} : Le s y → Le s (f x y z)
  | f3 {s x y z} : Le s z → Le s (f x y z)
theorem c_le (t : HTm) : Le c t := by induction t with
  | c => exact .c
  | g _ a => exact .g1 a
  | h _ _ a _ => exact .h1 a
  | f _ _ _ a _ _ => exact .f1 a
/-- The code of a term. -/
def cod : HTm → standard.N
  | c => cc
  | g x => gg (cod x)
  | h x y => hh (cod x) (cod y)
  | f x y z => ff (cod x) (cod y) (cod z)
theorem cod_c {t : HTm} (h : cod t = cc) : t = c := by
  cases t with
  | c => rfl
  | _ => exact absurd h (node_ne_atom _ _ _ _ _)
end HTm
open HTm
/-- **On ℕ the embedding `Exm` of codes is the embedding of terms with exchange.** -/
theorem exm_std {s t : HTm} : Exm (cod s) (cod t) ↔ HTm.Le s t := by
  obtain ⟨-, n2, n3, -, -, n6⟩ := lab_ne (𝔐 := standard)
  have z {s : HTm} : Exm (cod s) (cc : standard.N) ↔ s = .c := ⟨fun h => HTm.cod_c (exm_atom.mp h), fun h => by rw [h]; exact exm_atom.mpr rfl⟩
  have cc' : Exm (cc : standard.N) cc := exm_atom.mpr rfl
  have far {j x y z : standard.N} : ¬ Exm (node j x y z) cc := fun h => node_ne_atom _ _ _ _ _ (exm_atom.mp h)
  constructor
  · intro H
    induction t generalizing s with
    | c => rw [z.mp H]; exact .c
    | g x a =>
      cases s with
      | c => exact HTm.c_le _
      | g x' => rcases exm_nn.mp H with (h | h | h) | ⟨-, -, -, h⟩ | ⟨e, -⟩; exacts [absurd h far, absurd h far, .g1 (a (s := .g x') h), .g (a h), absurd e.symm n3]
      | h x' y' => rcases exm_nn.mp H with (h | h | h) | ⟨e, -⟩ | ⟨-, e, -⟩; exacts [absurd h far, absurd h far, .g1 (a (s := .h x' y') h), absurd e n3, absurd e.symm n3]
      | f x' y' z' => rcases exm_nn.mp H with (h | h | h) | ⟨e, -⟩ | ⟨e, -⟩; exacts [absurd h far, absurd h far, .g1 (a (s := .f x' y' z') h), absurd e n6, absurd e.symm n2]
    | h x y a b =>
      cases s with
      | c => exact HTm.c_le _
      | g x' => rcases exm_nn.mp H with (h | h | h) | ⟨e, -⟩ | ⟨e, -⟩; exacts [.h1 (a (s := .g x') h), .h2 (b (s := .g x') h), absurd h far, absurd e.symm n3, absurd e.symm n3]
      | h x' y' => rcases exm_nn.mp H with (h | h | h) | ⟨-, h, h', -⟩ | ⟨-, -, h, h', -⟩; exacts [.h1 (a (s := .h x' y') h), .h2 (b (s := .h x' y') h), absurd h far, .h (a h) (b h'), .hs (b h) (a h')]
      | f x' y' z' => rcases exm_nn.mp H with (h | h | h) | ⟨e, -⟩ | ⟨e, -⟩; exacts [.h1 (a (s := .f x' y' z') h), .h2 (b (s := .f x' y' z') h), absurd h far, absurd e.symm n2, absurd e.symm n2]
    | f x y z a b d =>
      cases s with
      | c => exact HTm.c_le _
      | g x' => rcases exm_nn.mp H with (h | h | h) | ⟨e, -⟩ | ⟨e, -⟩; exacts [.f1 (a (s := .g x') h), .f2 (b (s := .g x') h), .f3 (d (s := .g x') h), absurd e.symm n6, absurd e.symm n3]
      | h x' y' => rcases exm_nn.mp H with (h | h | h) | ⟨e, -⟩ | ⟨-, e, -⟩; exacts [.f1 (a (s := .h x' y') h), .f2 (b (s := .h x' y') h), .f3 (d (s := .h x' y') h), absurd e n2, absurd e.symm n2]
      | f x' y' z' => rcases exm_nn.mp H with (h | h | h) | ⟨-, h, h', h''⟩ | ⟨e, -⟩; exacts [.f1 (a (s := .f x' y' z') h), .f2 (b (s := .f x' y' z') h), .f3 (d (s := .f x' y' z') h), .f (a h) (b h') (d h''), absurd e.symm n2]
  · intro H
    induction H with
    | c => exact cc'
    | g _ a => exact exm_nn.mpr (.inr (.inl ⟨rfl, cc', cc', a⟩))
    | h _ _ a b => exact exm_nn.mpr (.inr (.inl ⟨rfl, a, b, cc'⟩))
    | hs _ _ a b => exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, a, b, cc'⟩))
    | f _ _ _ a b d => exact exm_nn.mpr (.inr (.inl ⟨rfl, a, b, d⟩))
    | g1 _ a => exact exm_in (.inr (.inr a))
    | h1 _ a => exact exm_in (.inl a)
    | h2 _ a => exact exm_in (.inr (.inl a))
    | f1 _ a => exact exm_in (.inl a)
    | f2 _ a => exact exm_in (.inr (.inl a))
    | f3 _ a => exact exm_in (.inr (.inr a))
theorem fou_std (t : standard.N) : Fou t ↔ ∃ s : HTm, s.cod = t := by
  constructor
  · intro h
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, d⟩
      · exact ⟨.c, rfl⟩
      · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).2.2 a; exact ⟨.g s, rfl⟩
      · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨.h s r, rfl⟩
      · obtain ⟨s, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; obtain ⟨w, rfl⟩ := ih z (lt_node _ _ _ _).2.2 d; exact ⟨.f s r w, rfl⟩
  · rintro ⟨s, rfl⟩
    induction s with
    | c => exact fo_iff.mpr (.inl rfl)
    | g _ a => exact fo_iff.mpr (.inr (.inl ⟨_, rfl, a⟩))
    | h _ _ a b => exact fo_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, a, b⟩)))
    | f _ _ _ a b d => exact fo_iff.mpr (.inr (.inr (.inr ⟨_, _, _, rfl, a, b, d⟩)))
/-- **What `swSent` says in ℕ.** -/
theorem sw_std : Tru standard swSent ↔ ∀ s : ℕ → HTm, ∃ i j, i < j ∧ HTm.Le (s i) (s j) := by
  rw [tru_swSent]
  constructor
  · intro w s
    have g : IsFun (𝔐 := standard) (relSet fun (n : ℕ) y => y = (s n).cod) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (n : ℕ) : g.val n = (s n).cod := g.val_eq.mpr (mem_relSet.mpr rfl)
    obtain ⟨i, j, l, e⟩ := w _ g fun n => by rw [v]; exact (fou_std _).mpr ⟨_, rfl⟩
    rw [v, v] at e
    exact ⟨i, j, l, exm_std.mp e⟩
  · intro w G g d
    choose s e using fun n => (fou_std _).mp (d n)
    obtain ⟨i, j, l, k⟩ := w s
    exact ⟨i, j, l, by rw [← e i, ← e j]; exact exm_std.mpr k⟩
/-- **`swSent` is true in ℕ**, since `foSent` is. -/
theorem swSent_nat : Tru standard swSent := (tru_swSent _).mpr (fo_sw ((tru_foSent _).mp ntSent_nat.2.2.1))

end
end LogicUnity.CrossRepo.WeakBase.Uni

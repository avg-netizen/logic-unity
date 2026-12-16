import LogicUnity.CrossRepo.Wilken2021TSBijectionEval
/-!
# W17 — Theorem 3.36 of Wilken 2021: what is closed, and the exact remaining gap

Umbrella module of round W17. Imports
* `Wilken2021TSBijectionMono` — **full Lemma 3.22** (`lemma_3_22_full`, `tsExt_strictMono`);
* `Wilken2021TSBijectionHat` — **Lemma 3.31** (`lemma_3_31`);
* `Wilken2021TSBijectionEval` — **Thm 3.36(1),(2) on all of `M`** (`thm_3_36_mult`).

With Lemma 3.22 unconditional, Theorem 3.36 reduces to a single statement:
* `thm_3_36_1_of_2`: (2) ⟹ (1) (`ts` is injective);
* `thm_3_36_2_iff`: (2) ⟺ (1) ∧ `ts` is onto `TS`;
* `thm_3_36_3_mono_of_2`, `thm_3_36_3_cont_of_2`: (2) ⟹ (3), both halves.
Pointwise, `evalO_tsExt_iff` shows that 3.36(1) at `α` ⟺ 3.36(2) at `ts(α)`.

Unconditional instances of 3.36(1),(2) (`thm_3_36_instances`): every `α ∈ M`, every segment root,
the bands `υ_{λ+n+1}·ξ` (`ξ ≤ υ_{λ+n+1}`), everything below `ε₀`. In addition, closure under every
Def. 3.20.2.1 join (`thm_3_36_join21_seg`).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {a b : TSOrd}

/-! ## The logical structure of Theorem 3.36, with Lemma 3.22 discharged -/

/-- Pointwise: `o(ts(α)) = α` iff `ts(o(ts(α))) = ts(α)`. -/
theorem evalO_tsExt_iff (pa : IsAddPrincipal a) :
    evalO (tsExt a) = a ↔ tsExt (evalO (tsExt a)) = tsExt a :=
  ⟨fun h => by rw [h], fun h => tsExt_injective (evalO_isAddPrincipal _) pa h⟩

/-- **Thm 3.36(2) ⟹ 3.36(1)** (injectivity of `ts`, from Lemma 3.22). -/
theorem thm_3_36_1_of_2 (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s) (pa : IsAddPrincipal a) :
    evalO (tsExt a) = a :=
  (evalO_tsExt_iff pa).mpr (H2 _ (tsExt_mem_ExtTS pa))

/-- **Thm 3.36(2) ⟺ 3.36(1) ∧ surjectivity of `ts : P → TS`.** -/
theorem thm_3_36_2_iff :
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ↔
      ((∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
        ∀ s, IsExtTS s → ∃ a, IsAddPrincipal a ∧ tsExt a = s) := by
  constructor
  · intro H2
    exact ⟨fun a pa => thm_3_36_1_of_2 H2 pa,
      fun s hs => ⟨evalO s, evalO_isAddPrincipal s, H2 s hs⟩⟩
  · rintro ⟨H1, S⟩ s hs
    obtain ⟨a, pa, rfl⟩ := S s hs
    rw [H1 a pa]

/-- **Thm 3.36(3), monotone half**, from 3.36(2) alone. -/
theorem thm_3_36_3_mono_of_2 (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s) {s u : List TSOrd}
    (hs : IsExtTS s) (hu : IsExtTS u) (h : SeqLexLT s u) : evalO s < evalO u :=
  evalO_strictMono_of H2 (fun _ _ pa pg d => tsExt_strictMono pa pg d) hs hu h

/-- **Thm 3.36(3), continuity in the last component**, from 3.36(2) alone. -/
theorem thm_3_36_3_cont_of_2 (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s) {r : List TSOrd}
    {β : TSOrd} (hr : r ≠ []) (hs : IsExtTS (r ++ [β])) (wβ : ω < β)
    (lim : ∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) :
    evalO (r ++ [β]) =
      sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) :=
  evalO_continuous_of (fun _ pa => thm_3_36_1_of_2 H2 pa) H2
    (fun _ _ pa pg d => tsExt_strictMono pa pg d) hr hs wβ lim

/-- On the set where 3.36(1) holds, `o` reflects and preserves `<lex` (no hypothesis on `TS`). -/
theorem evalO_lex_iff_of {a g : TSOrd} (pa : IsAddPrincipal a) (pg : IsAddPrincipal g)
    (ha : evalO (tsExt a) = a) (hg : evalO (tsExt g) = g) :
    SeqLexLT (tsExt a) (tsExt g) ↔ evalO (tsExt a) < evalO (tsExt g) := by
  rw [ha, hg]; exact tsExt_lex_iff pa pg

/-! ## Unconditional instances -/

private theorem eps_ne (n : ℕ) (l : TSOrd) : IsEps (upsilon (l + ↑(n+1))) :=
  upsilon_eps _ (by
    intro z
    have k : ((n+1 : ℕ) : TSOrd) ≤ l + ↑(n+1) := le_add_self
    rw [z] at k
    exact absurd (Nat.cast_eq_zero.mp (le_antisymm k zero_le)) (Nat.succ_ne_zero n))

/-- Def. 3.24 in a segment, above the band `(γ, γ^ω)`: `ts(α) = (υ_{λ+1},…,υ_{λ+n})⌢tsτ(α)`. -/
theorem tsExt_eq_base {l : TSOrd} {n : ℕ} (e : upsilonSeg a = (l, n))
    (h : n = 0 ∨ (max (upsilon (l + n)) 1) ^ ω ≤ a) :
    tsExt a = segPrefix l n ++ tsBase (max (upsilon (l + n)) 1) a := by
  rw [tsExt_eq_seg e]
  cases n with
  | zero =>
    rw [if_pos rfl]
    simp only [segPrefix, List.nil_append, Nat.cast_zero, add_zero, tsBase, max_assoc, max_self]
  | succ n =>
    have eG := eps_ne n l
    have mx : max (upsilon (l + ↑(n+1))) 1 = upsilon (l + ↑(n+1)) :=
      max_eq_left (one_lt_of_eps eG).le
    have k := h.resolve_left (Nat.succ_ne_zero n)
    rw [mx] at k
    obtain ⟨_, _, GX⟩ := powOmega_facts eG
    rw [if_neg (Nat.succ_ne_zero n), if_neg (ne_of_gt (GX.trans_le k)), if_neg (not_lt.mpr k), mx]

/-- **Thm 3.36(1) is closed under Def. 3.20.2.1 joins**: if `α =NF ω^W·ω^Q` (above `τ^ω`) has
`tsτ(α) = tsτ(ω^W)⌢ω^Q` and 3.36(1) holds at `ω^W` (with termination), it holds at `α`. -/
theorem thm_3_36_join21_seg {l : TSOrd} {n : ℕ} (e : upsilonSeg a = (l, n))
    (pa : IsAddPrincipal a) (m : ¬ IsMultPrincipal a) (w : (max (upsilon (l + n)) 1) ^ ω < a)
    {W Q : TSOrd} (hS : IsLastSplit W Q (log ω a))
    (J : tsBase (max (upsilon (l + n)) 1) a = tsBase (max (upsilon (l + n)) 1) (ω ^ W) ++ [ω ^ Q])
    (H : evalO (tsExt (ω ^ W)) = ω ^ W ∧ Acc EvalCall (tsExt (ω ^ W))) :
    evalO (tsExt a) = a ∧ Acc EvalCall (tsExt a) := by
  have spec := upsilonSeg_spec a
  rw [e] at spec
  obtain ⟨L, lo, hi⟩ := spec
  dsimp only at L lo hi
  have hτ : IsE1 (max (upsilon (l + n)) 1) := isE1_max (upsilon_zero_or_eps _)
  have au : a < infOp (max (upsilon (l + n)) 1) := by rw [← upsilon_add_one]; exact hi
  obtain ⟨W', Q', hS', W0, tB, hTB, Bg, Eg, mb, _, _⟩ := gData hτ pa m w au
  obtain ⟨rfl, rfl⟩ := hS'.unique hS
  have pB : IsAddPrincipal (ω ^ W') := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have pb : IsAddPrincipal (ω ^ Q') := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have eB : upsilonSeg (ω ^ W') = (l, n) :=
    upsilonSeg_unique L ((le_max_left _ _).trans tB) (Bg.trans hi)
  have TA := tsExt_eq_base e (.inr w.le)
  have TB := tsExt_eq_base eB (.inr hTB)
  have E : tsExt a = tsExt (ω ^ W') ++ [ω ^ Q'] := by rw [TA, TB, J, List.append_assoc]
  -- `β` is at most the last entry of `tsτ(γ̄)`
  have Bu := Bg.trans au
  obtain ⟨_, _, C2, _, _⟩ := lemma_3_21_full hτ pB tB Bu
  have LB : log ω (ω ^ W') = W' := log_opow one_lt_omega0 W'
  have LW := lastSplit_spec W0
  obtain ⟨r', z', eS', _, qz, _, _⟩ := C2 _ _ (by rw [LB]; exact LW)
  have bz : ω ^ Q' ≤ z' := by
    have qd : Q' ∣ (lastSplit W').2 := by
      have k := hS.2.2.2
      rw [LW.1] at k
      exact (principal_dvd_add_iff hS.2.1 hS.2.2.1 LW.2.2.1).mp k
    exact (opow_le_opow_right omega0_pos (Ordinal.le_of_dvd LW.2.2.1 qd)).trans qz
  have bl : ω ^ Q' ≤ (tsExt (ω ^ W')).getLast?.getD 1 := by
    rw [TB, eS', ← List.append_assoc, List.getLast?_concat]; exact bz
  exact thm_3_36_join21 pB pb mb H E bl Eg.symm

/-- **Unconditional instances of Thm 3.36(1),(2)** proved so far (W16 + W17):
every multiplicative principal; every segment root `υ_{λ+n+1}`; the band `υ_{λ+n+1}·ξ`,
`ξ ∈ P ∩ (1, υ_{λ+n+1}]`; and everything below the first epsilon number. -/
theorem thm_3_36_instances :
    (∀ a, IsAddPrincipal a → IsMultPrincipal a →
      evalO (tsExt a) = a ∧ tsExt (evalO (tsExt a)) = tsExt a) ∧
    (∀ l, (l = 0 ∨ Order.IsSuccLimit l) → ∀ n : ℕ,
      evalO (tsExt (upsilon (l + ↑n + 1))) = upsilon (l + ↑n + 1) ∧
      tsExt (evalO (segPrefix l (n+1))) = segPrefix l (n+1)) ∧
    (∀ l, (l = 0 ∨ Order.IsSuccLimit l) → ∀ n : ℕ, ∀ x, IsAddPrincipal x → 1 < x →
      x ≤ upsilon (l + ↑n + 1) →
      evalO (tsExt (upsilon (l + ↑n + 1) * x)) = upsilon (l + ↑n + 1) * x ∧
      tsExt (evalO (segPrefix l (n+1) ++ [x])) = segPrefix l (n+1) ++ [x]) ∧
    (∀ a, IsAddPrincipal a → (∀ e, IsEps e → a < e) →
      evalO (tsExt a) = a ∧ tsExt (evalO [a]) = [a]) := by
  refine ⟨fun a pa ma => ⟨(thm_3_36_mult pa ma).1, (thm_3_36_mult pa ma).2.2⟩,
    fun l L n => ⟨(thm_3_36_root L n).2.1, (thm_3_36_root L n).2.2⟩,
    fun l L n x px gx le => ⟨(thm_3_36_quot L n px gx le).2.2.1, (thm_3_36_quot L n px gx le).2.2.2⟩,
    fun a pa no => ⟨(thm_3_36_below_eps pa no).2.2.1, (thm_3_36_below_eps pa no).2.2.2⟩⟩

#print axioms evalO_tsExt_iff
#print axioms thm_3_36_1_of_2
#print axioms thm_3_36_2_iff
#print axioms thm_3_36_3_mono_of_2
#print axioms thm_3_36_3_cont_of_2
#print axioms evalO_lex_iff_of
#print axioms tsExt_eq_base
#print axioms thm_3_36_join21_seg
#print axioms thm_3_36_instances
end LogicUnity.CrossRepo.Wilken2021

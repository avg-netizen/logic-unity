import LogicUnity.CrossRepo.RoadWeakBaseKcnSrc

/-!
# WEAK BASE, the case of Kruskal's theorem for canonical codes, part 2: the sentences, and derivations in RCA₀

`covcSent` (`RoadWeakBaseSocTree`): each sequence of canonical codes has U_i covered by U_j for some i < j. `gfSent`: each sequence of terms over one constant c, g (one place) and f (three places) has t_i embedded in t_j for some i < j.
* **`covc_gf_prv`: RCA₀ derives `covcSent ⟹ gfSent`**; `covc_cf_prv`: the same for the terms over c and f.
* `nt_covc_prv`, `fu_covc_prv`: from above RCA₀ derives `ntSent ⟹ covcSent` and `fuSent ⟹ covcSent`. `cov_covc_prv`: covSent ⟹ covcSent. **`covc_between`**: both sides in one statement. No implication back is stated.
* `gf_std`: what `gfSent` says in ℕ, with the terms and their embedding as inductive types. `gfSent_nat`: it is true in ℕ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {t : 𝔐.N}
theorem gf_fo (h : Tgf t) : Fou t := cx_mono sig_gf sig_all sig_noK sig_all (fun _ h => h.2) (fun _ h => h) h
theorem cf_gf (h : Cf t) : Tgf t := cx_mono sig_isF sig_all sig_gf sig_all (fun j (h : j = 1 + 1) => by rw [h]; exact two_ne) (fun _ h => h) h
end

def dGF : Df (n := 1) (k := 0) fun 𝔐 _ v _ => GF (v 0 : 𝔐.N) := by unfold GF; dff
def dTgf : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Tgf (v 0 : 𝔐.N) := dCx (fun _ _ => sig_gf) (fun _ _ => sig_all) dGF dAny
def dGgf : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Tgf t} Emb := .good (P := fun _ _ t => Tgf t) dTgf dEmb
/-- **Kruskal's theorem for the terms over one constant, one symbol with one place and one with three places.** -/
def gfSent : Sentence := dGgf.φ
/-- What `gfSent` says in a model of RCA₀. -/
theorem tru_gfSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 gfSent ↔ GoodPairs {t : 𝔐.N | Tgf t} Emb := dGgf.tru_iff 𝔐

/-- **RCA₀ derives: if each sequence of canonical codes has a covered pair, then Kruskal's theorem holds for the terms over one constant, one symbol with one place and one with three places.** -/
theorem covc_gf_prv : Prv RCA (covcSent ⟹ gfSent) := prv_imp dCovc dGgf fun _ _ => covc_good_tgf
/-- The same for one constant and one symbol with three places. -/
theorem covc_cf_prv : Prv RCA (covcSent ⟹ cfSent) := prv_imp dCovc dGcf fun _ _ w => good_sub (covc_good_tgf w) fun _ => cf_gf
/-- The covering principle for recognized tapes gives that for canonical codes. -/
theorem cov_covc_prv : Prv RCA (covSent ⟹ covcSent) := prv_imp dCovGood dCovc fun _ _ => covc_of_cov
/-- **RCA₀ derives: `ntSent` implies the covering principle for canonical codes.** -/
theorem nt_covc_prv : Prv RCA (ntSent ⟹ covcSent) := prv_imp dGnt dCovc fun _ _ w => covc_of_cov (good_cov w)
theorem fu_covc_prv : Prv RCA (fuSent ⟹ covcSent) := prv_imp dGfu dCovc fun _ _ w => covc_of_cov (good_cov (good_sub w fun _ => nt_fu))
/-- **The two sides for the canonical codes**: KT(Σ) ⟹ all terms over c, g, h, k, f ⟹ `ntSent` ⟹ covering of canonical codes ⟹ terms over c, g, f ⟹ terms over c, f. -/
theorem covc_between : Prv RCA (ktSent ⟹ fuSent) ∧ Prv RCA (fuSent ⟹ ntSent) ∧ Prv RCA (ntSent ⟹ covcSent) ∧ Prv RCA (covcSent ⟹ gfSent) ∧ Prv RCA (gfSent ⟹ cfSent) :=
  ⟨kt_fu_prv, prv_imp dGfu dGnt fun _ _ w => good_sub w fun _ => nt_fu, nt_covc_prv, covc_gf_prv, prv_imp dGgf dGcf fun _ _ w => good_sub w fun _ => cf_gf⟩

/-! ### On ℕ -/

/-- Neither h nor k occurs. -/
def KTm.NoHK : KTm → Prop
  | .c => True
  | .g x => NoHK x
  | .h _ _ => False
  | .k _ _ => False
  | .f x y z => NoHK x ∧ NoHK y ∧ NoHK z
theorem tgf_std (t : standard.N) : Tgf t ↔ ∃ s : KTm, s.NoHK ∧ s.cod = t := by
  constructor
  · intro h
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases tgf_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, d⟩
      · exact ⟨.c, trivial, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).2.2 a; exact ⟨.g s, p, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, q, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; obtain ⟨w, o, rfl⟩ := ih z (lt_node _ _ _ _).2.2 d; exact ⟨.f s r w, ⟨p, q, o⟩, rfl⟩
  · rintro ⟨s, p, rfl⟩
    induction s with
    | c => exact tgf_iff.mpr (.inl rfl)
    | g _ a => exact tgf_iff.mpr (.inr (.inl ⟨_, rfl, a p⟩))
    | h _ _ _ _ => exact p.elim
    | k _ _ _ _ => exact p.elim
    | f _ _ _ a b d => exact tgf_iff.mpr (.inr (.inr ⟨_, _, _, rfl, a p.1, b p.2.1, d p.2.2⟩))
/-- **What `gfSent` says in ℕ.** -/
theorem gf_std : Tru standard gfSent ↔ ∀ s : ℕ → KTm, (∀ n, (s n).NoHK) → ∃ i j, i < j ∧ KTm.Le (s i) (s j) := by
  rw [tru_gfSent]
  constructor
  · intro w s o
    have g : IsFun (𝔐 := standard) (relSet fun (n : ℕ) y => y = (s n).cod) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (n : ℕ) : g.val n = (s n).cod := g.val_eq.mpr (mem_relSet.mpr rfl)
    obtain ⟨i, j, l, e⟩ := w _ g fun n => by rw [v]; exact (tgf_std _).mpr ⟨_, o n, rfl⟩
    rw [v, v] at e
    exact ⟨i, j, l, le_std.mp e⟩
  · intro w G g d
    choose s o e using fun n => (tgf_std _).mp (d n)
    obtain ⟨i, j, l, k⟩ := w s o
    exact ⟨i, j, l, by rw [← e i, ← e j]; exact le_std.mpr k⟩
/-- `gfSent` is true in ℕ. -/
theorem gfSent_nat : Tru standard gfSent := (tru_gfSent _).mpr (good_sub ((tru_foSent _).mp ntSent_nat.2.2.1) fun _ => gf_fo)

end
end LogicUnity.CrossRepo.WeakBase.Uni

import LogicUnity.CrossRepo.RoadWeakBaseLinCod
import LogicUnity.CrossRepo.RoadWeakBaseRstStd

/-!
# WEAK BASE: the result in one theorem, and the check on ℕ

**`rca_main`.** RCA₀ derives `linSent`, and it derives `ktSent → codSent`; and in each model 𝔐 of RCA₀, nonstandard ones included,
* `ktSent` says KT(Σ): each sequence of trees of Σ has i < j such that the tree number i embeds in the tree number j;
* `linSent` says: the canonical codes are linearly ordered by `cLt`;
* `codSent` says the same and: no sequence of canonical codes descends.
"Sequence" means a set of the model that is a function. The three meanings are written out, so to read the theorem one does not need the definitions of the three sentences, nor `KT`, `Lin`, `WO`, `IsFun`. One needs: formulas, truth, derivations, `RCA` (`RoadWeakBaseSynDef`, `RoadWeakBaseDrvDef`), `Model`, `RCA0` and the pair (`RoadWeakBaseModel`), trees and embedding (`Tr`, `Emb`), and the canonical codes and their order (`Cod`, `cLt`).

**`nat_main`.** In the model ℕ these four notions are the ones of the library: up to a code that is written out (`cd` for trees, `ct` for tapes, both injective), `Tr` is the type `Four` of trees, `Emb` is `Four.Emb`, `Cod` is `QiCode`, `cLt` is `before`.
`nat_true`: on ℕ the three sentences say what they should in terms of the library, and they are true. Both sides of each equivalence there are theorems, so these equivalences alone prove nothing about the definitions; the information is in `nat_main`.

**What the comparison on ℕ does not say.** It says nothing on other models. Two definitions can agree on ℕ and differ at a nonstandard number, also if both are primitive recursive. That `Tr`, `Emb`, `Cod`, `cLt` are the intended notions in all models rests on their clauses, which hold there for all numbers, and these a reader has to read.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

theorem isFun_iff {F : Set 𝔐.N} : IsFun F ↔ F ∈ 𝔐.sets ∧ ∀ n, ∃! x, RCA0.pair n x ∈ F :=
  ⟨fun f => ⟨f.mem, fun n => ⟨_, f.pair_val n, fun _ h => (f.val_eq.mpr h).symm⟩⟩, fun h => ⟨h.1, fun n => (h.2 n).exists, fun n _ _ a b => (h.2 n).unique a b⟩⟩

theorem kt_open : KT 𝔐 sig4 sig4 ↔ ∀ G ∈ 𝔐.sets, (∀ n, ∃! t, RCA0.pair n t ∈ G) → (∀ n t, RCA0.pair n t ∈ G → Tr sig4 sig4 t) →
    ∃ i j s t, i < j ∧ RCA0.pair i s ∈ G ∧ RCA0.pair j t ∈ G ∧ Emb s t := by
  constructor
  · intro h G m u t
    have g : IsFun G := isFun_iff.mpr ⟨m, u⟩
    obtain ⟨i, j, l, e⟩ := h G g fun n => t n _ (g.pair_val n)
    exact ⟨i, j, _, _, l, g.pair_val i, g.pair_val j, e⟩
  · intro h G g t
    obtain ⟨i, j, a, b, l, ha, hb, e⟩ := h G g.mem (isFun_iff.mp g).2 fun n x k => by have := t n; rwa [g.val_eq.mpr k] at this
    exact ⟨i, j, l, by rwa [g.val_eq.mpr ha, g.val_eq.mpr hb]⟩

theorem lin_open : Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) ↔
    (∀ U : 𝔐.N, Cod U → ¬ cLt U U) ∧ (∀ U V W : 𝔐.N, Cod U → Cod V → Cod W → cLt U V → cLt V W → cLt U W) ∧ ∀ U V : 𝔐.N, Cod U → Cod V → cLt U V ∨ U = V ∨ cLt V U := by
  have l (U V : 𝔐.N) : Less (relSet fun U V : 𝔐.N => cLt U V) U V ↔ cLt U V := less_cod
  exact ⟨fun h => ⟨by simpa only [l, Set.mem_setOf_eq] using h.irr, by simpa only [l, Set.mem_setOf_eq] using h.tr, by simpa only [l, Set.mem_setOf_eq] using h.tot⟩, fun _ => cod_lin⟩

theorem nd_open : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) ↔
    ¬ ∃ F ∈ 𝔐.sets, (∀ n, ∃! U, RCA0.pair n U ∈ F) ∧ (∀ n U, RCA0.pair n U ∈ F → Cod U) ∧ ∀ n U V, RCA0.pair n U ∈ F → RCA0.pair (n + 1) V ∈ F → cLt V U := by
  refine not_congr ⟨fun ⟨F, f, d, h⟩ => ⟨F, f.mem, (isFun_iff.mp f).2, fun n U k => ?_, fun n U V a b => ?_⟩, fun ⟨F, m, u, d, h⟩ => ?_⟩
  · have := d n; rwa [f.val_eq.mpr k] at this
  · have := less_cod.mp (h n); rwa [f.val_eq.mpr a, f.val_eq.mpr b] at this
  · have f : IsFun F := isFun_iff.mpr ⟨m, u⟩
    exact ⟨F, f, fun n => d n _ (f.pair_val n), fun n => less_cod.mpr (h n _ _ (f.pair_val n) (f.pair_val (n + 1)))⟩
end

/-- **RCA₀ derives: the canonical codes are linearly ordered; and KT(Σ) implies that they are a well-order.** With the meaning of the three sentences in every model of RCA₀. -/
theorem rca_main :
    Prv RCA linSent ∧ Prv RCA (ktSent ⟹ codSent) ∧ ∀ (𝔐 : Model.{0}) [RCA0 𝔐],
      (Tru 𝔐 ktSent ↔ ∀ G ∈ 𝔐.sets, (∀ n, ∃! t, RCA0.pair n t ∈ G) → (∀ n t, RCA0.pair n t ∈ G → Tr sig4 sig4 t) →
        ∃ i j s t, i < j ∧ RCA0.pair i s ∈ G ∧ RCA0.pair j t ∈ G ∧ Emb s t) ∧
      (Tru 𝔐 linSent ↔ (∀ U : 𝔐.N, Cod U → ¬ cLt U U) ∧ (∀ U V W : 𝔐.N, Cod U → Cod V → Cod W → cLt U V → cLt V W → cLt U W) ∧
        ∀ U V : 𝔐.N, Cod U → Cod V → cLt U V ∨ U = V ∨ cLt V U) ∧
      (Tru 𝔐 codSent ↔ Tru 𝔐 linSent ∧
        ¬ ∃ F ∈ 𝔐.sets, (∀ n, ∃! U, RCA0.pair n U ∈ F) ∧ (∀ n U, RCA0.pair n U ∈ F → Cod U) ∧ ∀ n U V, RCA0.pair n U ∈ F → RCA0.pair (n + 1) V ∈ F → cLt V U) :=
  ⟨lin_prv, kt_cod_prv, fun 𝔐 _ => ⟨(tru_ktSent 𝔐).trans kt_open, (tru_linSent 𝔐).trans lin_open,
    (tru_codSent 𝔐).trans ⟨fun h => ⟨(tru_linSent 𝔐).mpr h.toLin, nd_open.mp h.nd⟩, fun h => ⟨(tru_linSent 𝔐).mp h.1, nd_open.mpr h.2⟩⟩⟩⟩

end LogicUnity.CrossRepo.WeakBase.Uni

/-! ### The model ℕ -/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

/-- **On ℕ the four notions of `rca_main` are the notions of the library**: trees, embedding, canonical codes, their order. -/
theorem nat_main :
    (Function.Injective cd ∧ (∀ x : standard.N, Tr sig4 sig4 x ↔ ∃ s : Four, cd s = x) ∧ ∀ s t : Four, WeakBase.Emb (cd s) (cd t) ↔ Four.Emb s t) ∧
    (Function.Injective ct ∧ (∀ u : standard.N, Cod u ↔ ∃ U : QiCode, ct U.val = u) ∧ ∀ U V : QiCode, cLt (ct U.val) (ct V.val) ↔ before U V) :=
  ⟨⟨fun _ _ => cd_inj, fun x => ⟨cd_onto x, fun ⟨s, h⟩ => h ▸ cd_tr s⟩, fun _ _ => emb_std⟩, fun _ _ => ct_inj, fun _ => cod_std, clt_std⟩

/-- On ℕ the three sentences are true, and they say in terms of the library what they should. (Both sides of each equivalence are theorems; see the head of the file.) -/
theorem nat_true :
    (Tru standard Uni.ktSent ∧ Tru standard Uni.linSent ∧ Tru standard Uni.codSent) ∧
    (Tru standard Uni.ktSent ↔ WellQuasiOrdered Four.Emb) ∧ (Tru standard Uni.codSent ↔ IsWellOrder QiCode before) := by
  have k : Tru standard Uni.ktSent := Uni.ktSent_nat
  have c : Tru standard Uni.codSent := Uni.codSent_nat
  exact ⟨⟨k, ((Uni.rca_main.2.2 standard).2.2.mp c).1, c⟩, (Uni.tru_ktSent standard).trans kt_std, iff_of_true c inferInstance⟩

end LogicUnity.CrossRepo.WeakBase.Std

import LogicUnity.CrossRepo.RoadWeakBaseKtcSen
/-! Second reading of `kruskal-case`. The class N by two forbidden terms; the sentences unfolded. -/
set_option autoImplicit false
namespace AudKtc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni LogicUnity.CrossRepo.WeakBase.Ktc RCA0 KTm
universe u

/-! ### In ℕ, in ordinary terms -/
theorem p2 {A B a b c d : Prop} (h : A ↔ ¬ a ∧ ¬ b) (k : B ↔ ¬ c ∧ ¬ d) : A ∧ B ↔ ¬ (a ∨ c) ∧ ¬ (b ∨ d) := by tauto
theorem pure_iff (t : KTm) : Pure t ↔ ¬ Le (.g .c) t ∧ ¬ Le (.f .c .c .c) t := by
  induction t with
  | c => exact ⟨fun _ => ⟨nofun, nofun⟩, fun _ => trivial⟩
  | g x _ => exact ⟨False.elim, fun h => h.1 (.g (c_le _))⟩
  | f x y z _ _ _ => exact ⟨False.elim, fun h => h.2 (.f (c_le _) (c_le _) (c_le _))⟩
  | h x y a b =>
    constructor
    · rintro ⟨p, q⟩
      exact ⟨fun h => by cases h with | h1 h => exact (a.mp p).1 h | h2 h => exact (b.mp q).1 h, fun h => by cases h with | h1 h => exact (a.mp p).2 h | h2 h => exact (b.mp q).2 h⟩
    · exact fun h => ⟨a.mpr ⟨fun k => h.1 (.h1 k), fun k => h.2 (.h1 k)⟩, b.mpr ⟨fun k => h.1 (.h2 k), fun k => h.2 (.h2 k)⟩⟩
  | k x y a b =>
    constructor
    · rintro ⟨p, q⟩
      exact ⟨fun h => by cases h with | k1 h => exact (a.mp p).1 h | k2 h => exact (b.mp q).1 h, fun h => by cases h with | k1 h => exact (a.mp p).2 h | k2 h => exact (b.mp q).2 h⟩
    · exact fun h => ⟨a.mpr ⟨fun k => h.1 (.k1 k), fun k => h.2 (.k1 k)⟩, b.mpr ⟨fun k => h.1 (.k2 k), fun k => h.2 (.k2 k)⟩⟩
/-- For a label q of the second place: k(c,q) goes into k(x,y) iff it goes into x or y, or q goes into y. -/
theorem k_in {q x y : KTm} : Le (.k .c q) (.k x y) ↔ Le (.k .c q) x ∨ Le (.k .c q) y ∨ Le q y :=
  ⟨fun h => by cases h with | k _ h => exact .inr (.inr h) | k1 h => exact .inl h | k2 h => exact .inr (.inl h), by rintro (h | h | h); exacts [.k1 h, .k2 h, .k (c_le _) h]⟩
theorem sub_k {q y : KTm} (h : Le (.k .c q) y) : Le q y := by
  generalize e : KTm.k .c q = s at h
  induction h with
  | k _ h _ _ => cases e; exact .k2 h
  | g1 _ a => exact .g1 (a e)
  | h1 _ a => exact .h1 (a e)
  | h2 _ a => exact .h2 (a e)
  | k1 _ a => exact .k1 (a e)
  | k2 _ a => exact .k2 (a e)
  | f1 _ a => exact .f1 (a e)
  | f2 _ a => exact .f2 (a e)
  | f3 _ a => exact .f3 (a e)
  | _ => cases e
/-- **The class N is given by two forbidden terms: neither k(c,g(c)) nor k(c,f(c,c,c)) is embedded in t.** -/
theorem ok_iff (t : KTm) : Ok t ↔ ¬ Le (.k .c (.g .c)) t ∧ ¬ Le (.k .c (.f .c .c .c)) t := by
  have H : ∀ {q x y : KTm}, Le (.k .c q) (.h x y) ↔ Le (.k .c q) x ∨ Le (.k .c q) y := fun {q x y} =>
    ⟨fun h => by cases h with | h1 h => exact .inl h | h2 h => exact .inr h, by rintro (h | h); exacts [.h1 h, .h2 h]⟩
  have F : ∀ {q x y z : KTm}, Le (.k .c q) (.f x y z) ↔ Le (.k .c q) x ∨ Le (.k .c q) y ∨ Le (.k .c q) z := fun {q x y z} =>
    ⟨fun h => by cases h with | f1 h => exact .inl h | f2 h => exact .inr (.inl h) | f3 h => exact .inr (.inr h), by rintro (h | h | h); exacts [.f1 h, .f2 h, .f3 h]⟩
  have G : ∀ {q x : KTm}, Le (.k .c q) (.g x) ↔ Le (.k .c q) x := fun {q x} => ⟨fun h => by cases h with | g1 h => exact h, .g1⟩
  induction t with
  | c => exact ⟨fun _ => ⟨nofun, nofun⟩, fun _ => trivial⟩
  | g x a => rw [G, G]; exact a
  | h x y a b => rw [H, H]; exact p2 a b
  | f x y z a b d => rw [F, F]; exact p2 a (p2 b d)
  | k x y a _ =>
    rw [k_in, k_in, or_iff_right_of_imp (sub_k (q := .g .c) (y := y)), or_iff_right_of_imp (sub_k (q := .f .c .c .c) (y := y))]
    exact p2 a (pure_iff y)

/-! ### The principle and the sentences -/
/-- `covSent`: all recognized tapes, `prs U ≠ 0`; covering is the embedding of the trees of the sources. -/
example (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 covSent ↔ ∀ G : Set 𝔐.N, ∀ g : IsFun G, (∀ n, prs (g.val n) ≠ 0) → ∃ i j, i < j ∧ prs (g.val i) ≠ 0 ∧ prs (g.val j) ≠ 0 ∧ Emb (sh (srcT (g.val i))) (sh (srcT (g.val j))) := tru_covSent 𝔐
example : (∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (covSent ⟺ ntSent)) ∧ (∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (fuSent ⟹ covSent)) ∧
    (∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (covSent ⟹ cfSent)) ∧ ∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (covSent ⟹ ∼mapSent) := ⟨cov_nt_prv, fu_cov_prv, cov_cf_prv, nomap_prv⟩
/-- All classes are trees of Σ with the embedding of KT(Σ), in every model of every universe. -/
example (𝔐 : Model.{0}) [RCA0 𝔐] : (∀ t : 𝔐.N, Nt t → Tr sig4 sig4 t) ∧ (Tru 𝔐 ktSent ↔ GoodPairs {t : 𝔐.N | Tr sig4 sig4 t} Emb) := ⟨fun _ h => fu_tr (nt_fu h), tru_ktSent 𝔐⟩
example (𝔐 : Model.{u}) [RCA0 𝔐] : GoodPairs {U : 𝔐.N | Rcg U} Cov ↔ GoodPairs {t : 𝔐.N | Nt t} Emb := cov_iff_nt
/-- `no_map_fu` is not empty: in ℕ the principle holds, so there no function at all has the property. -/
example : ¬ Tru standard mapSent := by
  have w := (tru_covSent standard).mpr (cov_iff_nt.mpr ((tru_ntSent _).mp ntSent_nat.2.1))
  exact fun m => no_map_fu ((tru_covSent _).mp w) ((tru_mapSent _).mp m)
end AudKtc
#print axioms AudKtc.ok_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Ktc.cov_iff_nt
#print axioms LogicUnity.CrossRepo.WeakBase.Ktc.no_map
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.cov_nt_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fu_cov_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.cov_cf_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_std
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.no_map_tr
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nomap_prv

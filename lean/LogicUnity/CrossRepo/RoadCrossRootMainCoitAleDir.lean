import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleRel

/-!
# The iterates of (L_δ[V], ∈, V) from the functions in L_δ[V], for each limit δ

`DIter hL H I`: the functions (I → κ) → L_δ[V] that depend on finitely many coordinates through a function in L_δ[V], up to equality almost everywhere for the filter of V.
`dS`: the same as a structure (M_I, E, P). The definitions are those of `CoitDirLos`, for any limit δ, with the structure `dm` of `CoitAleRel`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

section Names
variable (hL : Order.IsSuccLimit (typeLT A)) {I : Type u} [LinearOrder I]
include hL

/-- Finitely many functions have a common tuple of coordinates. -/
theorem common {k : ℕ} (F : Fin k → SName c V I) :
    ∃ (n : ℕ) (a : Fin n → I) (f : Fin k → (Fin n → Iio c) → ZFSet.{u}), (∀ i, SFun V (f i)) ∧ ∀ i, (F i).1 = fun s => f i (s ∘ a) := by
  choose n f a hf e using fun i => (F i).2
  obtain ⟨N, ⟨E⟩⟩ : ∃ N, Nonempty ((Σ k, Fin (n k)) ≃ Fin N) := ⟨_, ⟨finSigmaFinEquiv⟩⟩
  refine ⟨N, fun j => a (E.symm j).1 (E.symm j).2, fun k t => f k (t ∘ fun l => E ⟨k, l⟩), fun k => SFun.re hL (hf k) _, fun k => ?_⟩
  rw [e k]
  funext s
  refine congrArg _ (funext fun l => ?_)
  change s (a k l) = s (a (E.symm (E ⟨k, l⟩)).1 (E.symm (E ⟨k, l⟩)).2)
  rw [Equiv.symm_apply_apply]

theorem cst_mem_name {y : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) : (fun _ => y) ∈ SName c V I :=
  ⟨0, fun _ => y, Fin.elim0, sfun_cst hL hy, rfl⟩
theorem pt_mem_name (i : I) : (fun s : I → Iio c => (place (s i).1).toZFSet) ∈ SName c V I :=
  ⟨1, _, fun _ => i, sfun_co hL 0, rfl⟩
end Names

/-! ### The iterate -/

section Iterate
variable (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- For almost all s. -/
def Lg (T : Set (I → Iio c)) : Prop := (dm hL H).ae T

def dset : Setoid (SName c V I) where
  r F F' := Lg hL H I {s | F.1 s = F'.1 s}
  iseqv := ⟨fun _ => ae_of_forall _ fun _ => rfl, fun h => AE.mono h fun _ e => Eq.symm e, fun h k => AE.mono (AE.inter h k) fun _ e => Eq.trans e.1 e.2⟩

/-- **The iterate of (L_δ[V], ∈, V) along I.** -/
def DIter : Type (u+1) := Quotient (dset hL H I)

variable {I}
/-- The class of a function. -/
def cl (F : SName c V I) : DIter hL H I := Quotient.mk (dset hL H I) F

variable {hL H}
theorem cl_eq {F F' : SName c V I} : cl hL H F = cl hL H F' ↔ Lg hL H I {s | F.1 s = F'.1 s} := ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩
theorem exists_cl (p : DIter hL H I) : ∃ F, cl hL H F = p := Quotient.exists_rep p

variable (hL H I)
def mem (p q : DIter hL H I) : Prop := Quotient.liftOn₂ p q (fun F G => Lg hL H I {s | F.1 s ∈ G.1 s}) fun F G F' G' h k =>
  propext ⟨fun l => AE.mono (AE.inter l (AE.inter h k)) fun s hs => by
      have h1 : F.1 s = F'.1 s := hs.2.1
      have h2 : G.1 s = G'.1 s := hs.2.2
      change F'.1 s ∈ G'.1 s; rw [← h1, ← h2]; exact hs.1,
    fun l => AE.mono (AE.inter l (AE.inter h k)) fun s hs => by
      have h1 : F.1 s = F'.1 s := hs.2.1
      have h2 : G.1 s = G'.1 s := hs.2.2
      change F.1 s ∈ G.1 s; rw [h1, h2]; exact hs.1⟩
def big (p : DIter hL H I) : Prop := Quotient.liftOn p (fun F => Lg hL H I {s | F.1 s ∈ V}) fun F F' h =>
  propext ⟨fun l => AE.mono (AE.inter l h) fun s hs => by
      have h1 : F.1 s = F'.1 s := hs.2
      change F'.1 s ∈ V; rw [← h1]; exact hs.1,
    fun l => AE.mono (AE.inter l h) fun s hs => by
      have h1 : F.1 s = F'.1 s := hs.2
      change F.1 s ∈ V; rw [h1]; exact hs.1⟩

/-- **The iterate as a structure.** -/
def dS : Str.{u+1} := ⟨DIter hL H I, mem hL H I, big hL H I⟩

variable {I}

/-- The sets given by relations in `Bq` are decided. -/
theorem rel_tame {k : ℕ} (F : Fin k → SName c V I) {Q : (Fin k → ZFSet.{u}) → Prop} (hQ : Bq V (typeLT A) k Q) :
    (dm hL H).Tame {s : I → Iio c | Q fun i => (F i).1 s} := by
  obtain ⟨n, a, f, hf, e⟩ := common hL F
  refine ⟨n, _, a, rl_of hL hf hQ, ?_⟩
  ext s; simp only [e]; exact Iff.rfl
theorem fm_tame {k : ℕ} (φ : Fm k) (F : Fin k → SName c V I) : (dm hL H).Tame {s : I → Iio c | φ.Sat (ZV V) fun i => (F i).1 s} :=
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  rel_tame hL H F (.fm φ)
theorem lg_not {k : ℕ} (φ : Fm k) (F : Fin k → SName c V I) :
    Lg hL H I {s | ¬ φ.Sat (ZV V) fun i => (F i).1 s} ↔ ¬ Lg hL H I {s | φ.Sat (ZV V) fun i => (F i).1 s} := (dm hL H).ae_compl (fm_tame hL H φ F)
theorem lg_ne {T : Set (I → Iio c)} (h : Lg hL H I T) : T.Nonempty := (dm hL H).ae_ne h
theorem lg_const (P : Prop) : Lg hL H I {_s | P} ↔ P := ⟨fun h => by obtain ⟨s, hs⟩ := lg_ne hL H h; exact hs, fun h => ae_of_forall _ fun _ => h⟩

/-- Finitely many decided sets that cover almost everything: one of them is large. -/
theorem lg_cover {k : ℕ} {T : Fin k → Set (I → Iio c)} (hT : ∀ i, (dm hL H).Tame (T i)) (h : Lg hL H I {s | ∃ i, s ∈ T i}) : ∃ i, Lg hL H I (T i) := by
  by_contra k'
  push Not at k'
  have all : ∀ (m : ℕ) (hm : m ≤ k), Lg hL H I {s | ∀ i : Fin k, i.1 < m → s ∉ T i} := by
    intro m
    induction m with
    | zero => exact fun _ => ae_of_forall _ fun s i hi => absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      refine AE.mono (AE.inter (ih (Nat.le_of_succ_le hm)) (((dm hL H).ae_compl (hT ⟨m, hm⟩)).mpr (k' _))) fun s hs i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | l
      · exact hs.1 i l
      · obtain rfl : i = ⟨m, hm⟩ := Fin.ext l; exact hs.2
  obtain ⟨s, ⟨i, hi⟩, h2⟩ := lg_ne hL H (AE.inter h (all k le_rfl))
  exact h2 i i.2 hi

end Iterate


end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale

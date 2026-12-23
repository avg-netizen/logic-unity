import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirName

/-!
# The iterates of (L_δ[V], ∈, V) from the functions in L_δ[V], for closed limits δ of closed ordinals

δ need not be an epsilon number here. V is normal for the sets and functions in L_δ[V]. `DIter hL H I`: the functions (I → κ) → L_δ[V] that depend
on finitely many coordinates through a function in L_δ[V], up to equality almost everywhere for the filter of V (`dm`). `dS`: the same as a
structure (M_I, E, P). For the definition it is enough that δ is a limit of limit ordinals.

`los`: **Łoś's theorem for bounded formulas**, for δ a closed limit of closed ordinals. The hypothesis is used for choice (`sfun_choice`) only.
`map_sat`: the maps M_I → M_J keep the truth of bounded formulas in both directions. `cst_sat`: the same for x ↦ class of the constant x.
`cst_bijective`: along the empty order the iterate is (L_δ[V], ∈, V). `wf_of_common`: countably complete filters give well-founded iterates.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

section Names
variable (hL : Lims (typeLT A)) {I : Type u} [LinearOrder I]
include hL

/-- Finitely many functions have a common tuple of coordinates. -/
theorem common {k : ℕ} (F : Fin k → SName c V I) :
    ∃ (n : ℕ) (a : Fin n → I) (f : Fin k → (Fin n → Iio c) → ZFSet.{u}), (∀ i, SFun V (f i)) ∧ ∀ i, (F i).1 = fun s => f i (s ∘ a) := by
  choose n f a hf e using fun i => (F i).2
  obtain ⟨N, ⟨E⟩⟩ : ∃ N, Nonempty ((Σ k, Fin (n k)) ≃ Fin N) := ⟨_, ⟨finSigmaFinEquiv⟩⟩
  refine ⟨N, fun j => a (E.symm j).1 (E.symm j).2, fun k t => f k (t ∘ fun l => E ⟨k, l⟩), fun k => (hf k).re hL _, fun k => ?_⟩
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
variable (hL : Lims (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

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

/-- The sets given by relations that are definable over the levels are decided. -/
theorem rel_tame {k : ℕ} (F : Fin k → SName c V I) {Q : (Fin k → ZFSet.{u}) → Prop} (hQ : ∀ b, Dl V (Lev V b) k fun v => Q fun i => (v i).1) :
    (dm hL H).Tame {s : I → Iio c | Q fun i => (F i).1 s} := by
  obtain ⟨n, a, f, hf, e⟩ := common hL F
  refine ⟨n, _, a, rl_of hL hf hQ, ?_⟩
  ext s; simp only [e]; exact Iff.rfl
theorem fm_tame {k : ℕ} (φ : Fm k) (F : Fin k → SName c V I) : (dm hL H).Tame {s : I → Iio c | φ.Sat (ZV V) fun i => (F i).1 s} :=
  rel_tame hL H F (Q := φ.Sat (ZV V)) fun b => φ.dl b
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

/-! ### Łoś -/

section Los
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]

include hE H in
/-- **Choice of functions.** -/
theorem exists_sname {n : ℕ} (φ : Fm (n+1)) (F : Fin n → SName c V I) (j : Fin n) : ∃ G : SName c V I,
    ∀ s, (∃ y ∈ (F j).1 s, φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u})) →
      G.1 s ∈ (F j).1 s ∧ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u}) := by
  obtain ⟨k, a, f, hf, e⟩ := common hE.lims F
  obtain ⟨d, hd, bd⟩ := sfun_bounded hE.lims (hf j)
  obtain ⟨G, hG, kG⟩ := sfun_choice H.sub hE hf (R := fun x => x (Fin.last n) ∈ x j.castSucc ∧ φ.Sat (ZV V) x) (fun b => (Dl.mem _ _).and (φ.dl b)) hd
  refine ⟨⟨fun s => G (s ∘ a), k, G, a, hG, rfl⟩, fun s ⟨y, hy, h⟩ => ?_⟩
  have e' : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  have ej : (F j).1 s = f j (s ∘ a) := congrFun (e j) s
  rw [e'] at h ⊢
  rw [ej] at hy ⊢
  have := kG (s ∘ a) ⟨y, lev_transitive (V := V) d _ (bd _) _ hy, by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact ⟨hy, h⟩⟩
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at this
  exact this

/-- **Łoś's theorem for bounded formulas.** -/
theorem los {n : ℕ} (φ : Fm n) (F : Fin n → SName c V I) :
    φ.Sat (dS hE.lims H I) (fun i => cl hE.lims H (F i)) ↔ Lg hE.lims H I {s | φ.Sat (ZV V) fun i => (F i).1 s} := by
  have hL := hE.lims
  induction φ with
  | bot => exact ⟨False.elim, fun h => by obtain ⟨s, hs⟩ := lg_ne _ H h; exact hs⟩
  | mem i j => exact Iff.rfl
  | eq i j => exact cl_eq
  | big i => exact Iff.rfl
  | imp φ ψ h h' =>
    refine (imp_congr (h F) (h' F)).trans ⟨fun k => ?_, fun k l => AE.mono (AE.inter k l) fun s hs => hs.1 hs.2⟩
    by_cases l : Lg hE.lims H I {s | φ.Sat (ZV V) fun i => (F i).1 s}
    · exact AE.mono (k l) fun s hs _ => hs
    · exact AE.mono ((lg_not _ H φ F).mpr l) fun s hs l => absurd l hs
  | @all n j φ h =>
    have sn (G : SName c V I) : (Fin.snoc (fun i => cl hE.lims H (F i)) (cl hE.lims H G) : Fin (n+1) → DIter hE.lims H I) =
        fun i => cl hE.lims H ((Fin.snoc F G : Fin (n+1) → SName c V I) i) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have sv (G : SName c V I) (s : I → Iio c) : (fun i => ((Fin.snoc F G : Fin (n+1) → SName c V I) i).1 s) =
        (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have step (G : SName c V I) : φ.Sat (dS hE.lims H I) (Fin.snoc (fun i => cl hE.lims H (F i)) (cl hE.lims H G) : Fin (n+1) → DIter hE.lims H I) ↔
        Lg hE.lims H I {s | φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} := by
      have := h (Fin.snoc F G : Fin (n+1) → SName c V I)
      simp only [sv] at this
      rw [sn]; exact this
    constructor
    · intro k
      by_contra l
      have l := (lg_not _ H (.all j φ) F).mpr l
      obtain ⟨G, hG⟩ := exists_sname hE H (.imp φ .bot) F j
      have l2 : Lg hE.lims H I {s | G.1 s ∈ (F j).1 s ∧ ¬ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} :=
        AE.mono l fun s hs => hG s (by
          have hs : ¬ ∀ y, y ∈ (F j).1 s → φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u}) := hs
          push Not at hs
          exact hs)
      have k1 := (step G).mp (k (cl hE.lims H G) (AE.mono l2 fun s hs => hs.1))
      obtain ⟨s, hs⟩ := lg_ne _ H (AE.inter k1 l2)
      exact hs.2.2 hs.1
    · intro k y hy
      obtain ⟨G, rfl⟩ := exists_cl y
      exact (step G).mpr (AE.mono (AE.inter k (show Lg hE.lims H I {s | G.1 s ∈ (F j).1 s} from hy)) fun s hs => hs.1 _ hs.2)

theorem los_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (F : Fin n → SName c V I) :
    Q (dS hE.lims H I) (fun i => cl hE.lims H (F i)) ↔ Lg hE.lims H I {s | Q (ZV V) fun i => (F i).1 s} := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, los hE H]
  simp only [e]

/-- The iterate is extensional. -/
theorem ext_iter {p q : DIter hE.lims H I} (h : ∀ z, mem hE.lims H I z p ↔ mem hE.lims H I z q) : p = q := by
  obtain ⟨F, rfl⟩ := exists_cl p
  obtain ⟨G, rfl⟩ := exists_cl q
  have b : Bd.{u+1} 2 fun S x => (∀ z, S.E z (x 0) → S.E z (x 1)) ∧ (∀ z, S.E z (x 1) → S.E z (x 0)) := by bdf
  refine cl_eq.mpr (AE.mono ((los_bd hE H b ![F, G]).mp ⟨fun z => (h z).mp, fun z => (h z).mpr⟩) fun s hs => ?_)
  exact ZFSet.ext fun z => ⟨hs.1 z, hs.2 z⟩

/-! Maps -/

variable {σ : I → J} (hσ : StrictMono σ)

/-- **The map M_I → M_J.** -/
def map : DIter hE.lims H I → DIter hE.lims H J := Quotient.lift (fun F => cl hE.lims H (sname σ F)) fun _ _ e => cl_eq.mpr ((dm hE.lims H).ae_map hσ e)

theorem map_cl (F : SName c V I) : map hE H hσ (cl hE.lims H F) = cl hE.lims H (sname σ F) := rfl

/-- **The maps keep the truth of bounded formulas**, in both directions. -/
theorem map_sat {n : ℕ} (φ : Fm n) (x : Fin n → DIter hE.lims H I) :
    φ.Sat (dS hE.lims H J) (fun i => map hE H hσ (x i)) ↔ φ.Sat (dS hE.lims H I) x := by
  choose F hF using fun i => exists_cl (x i)
  obtain rfl : (fun i => cl hE.lims H (F i)) = x := funext hF
  exact (los hE H φ fun i => sname σ (F i)).trans (((dm hE.lims H).ae_map_iff hσ (fm_tame hE.lims H φ F)).trans (los hE H φ F).symm)

/-- The class of a constant function. -/
def cst (I : Type u) [LinearOrder I] (x : Lev V (typeLT A)) : DIter hE.lims H I := cl hE.lims H ⟨fun _ => x.1, cst_mem_name hE.lims x.2⟩

/-- **Bounded formulas about constants.** -/
theorem cst_sat {n : ℕ} (φ : Fm n) (x : Fin n → Lev V (typeLT A)) :
    φ.Sat (dS hE.lims H I) (fun i => cst hE H I (x i)) ↔ φ.Sat (ZV V) fun i => (x i).1 :=
  (los hE H φ _).trans (lg_const hE.lims H (φ.Sat (ZV V) fun i => (x i).1))

/-- **Along the empty order the iterate is (L_δ[V], ∈, V).** -/
theorem cst_bijective (I : Type u) [LinearOrder I] [IsEmpty I] : Function.Bijective (cst hE H I) := by
  constructor
  · intro x y e
    exact Subtype.ext ((lg_const hE.lims H (x.1 = y.1)).mp (cl_eq.mp e))
  · intro p
    obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
    have hn : n = 0 := by
      by_contra h; exact isEmptyElim (a ⟨0, Nat.pos_of_ne_zero h⟩)
    subst hn
    refine ⟨⟨f Fin.elim0, hf.into _⟩, cl_eq.mpr (ae_of_forall _ fun s => ?_)⟩
    exact congrArg f (Subsingleton.elim _ _)

/-- **Countably complete filters give well-founded iterates.** -/
theorem wf_of_common [WellFoundedLT I] (hc : Common (dfil hE.lims H)) : WellFounded (mem hE.lims H I) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  choose F hF using fun i => exists_cl (g i)
  have step (k : ℕ) : (dm hE.lims H).ae {s : I → Iio c | (F (k+1)).1 s ∈ (F k).1 s} := by
    have := hg k; rw [← hF, ← hF] at this; exact this
  obtain ⟨s, hs⟩ := fusion (fun _ : I => (dm hE.lims H).D) (fun _ => hc) _ step
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false ⟨fun k => (F k).1 s, hs⟩

end Los

end Dir
end LogicUnity.CrossRepo.MainCoitPart

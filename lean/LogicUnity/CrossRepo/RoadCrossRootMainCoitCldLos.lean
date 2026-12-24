import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldChoice

/-!
# Iterates of L_δ[V] and Łoś's theorem, for ω·δ = δ

The iterate `dS` is the one of `CoitDirLos`; there it is defined for each limit δ of limits. `exists_sname`: choice almost everywhere (`choice_ae`). `los`: **Łoś's theorem for bounded formulas**
if ω·δ = δ. The proofs are those of `CoitDirLos`, with this choice.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-! ### Łoś -/

section Los
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- **Choice of functions**, almost everywhere. -/
theorem exists_sname {n : ℕ} (φ : Fm (n+1)) (F : Fin n → SName c V I) (j : Fin n)
    (h : Lg hE.lims H I {s | ∃ y ∈ (F j).1 s, φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u})}) : ∃ G : SName c V I,
    Lg hE.lims H I {s | G.1 s ∈ (F j).1 s ∧ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} := by
  obtain ⟨k, f, a, hf, e⟩ := (F j).2
  obtain ⟨d, hd, bd⟩ := sfun_bounded hE.lims hf
  obtain ⟨G, hG⟩ := choice_ae hE H F (R := fun x => x (Fin.last n) ∈ x j.castSucc ∧ φ.Sat (ZV V) x) (fun b => (Dl.mem _ _).and (φ.dl b)) hd
    (AE.mono h fun s ⟨y, hy, h⟩ => ⟨y, lev_transitive (V := V) d _ (by rw [e]; exact bd _) _ hy, by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact ⟨hy, h⟩⟩)
  refine ⟨G, AE.mono hG fun s hs => ?_⟩
  simpa only [Set.mem_setOf_eq, Fin.snoc_last, Fin.snoc_castSucc] using hs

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
      obtain ⟨G, l2⟩ := exists_sname hE H (.imp φ .bot) F j (AE.mono l fun s hs => by
          have hs : ¬ ∀ y, y ∈ (F j).1 s → φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u}) := hs
          push Not at hs
          exact hs)
      have l2 : Lg hE.lims H I {s | G.1 s ∈ (F j).1 s ∧ ¬ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} := l2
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


end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld

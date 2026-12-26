-- Origin: logic-lineages, module Proofs.Dec8.IV6HigherBandCaps; 100 of 120 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6BandTransport
import Proofs.Dec8.IV6UnboundedClosure
import Proofs.N61.IV6LimitClosure

/-! # IV6HigherBandCaps

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`reach_level_raises`, `RowOneExactCap`, `RowOneExactCap.unique`, `insideCap`, `insideCap_spec`,
`HigherBandCapMap`, `level_succ_closed_at_of_cap_moves`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

theorem reach_level_raises {R : Rows} (hR : presents (· ≤ 1) true R) (n : ℕ)
    {x b : Ord} (hxb : x<b) (hB : b∈level R n) (hX : R 1 x b) :
    x∈level R (n+1) := by
  have hI : x∈level R n := by
    induction n with
    | zero =>
      have hx := positive_of_strict_rowOne hR le_rfl hxb hX
      have hP : IsPrincipal (· + ·) b :=
        (show (ω : Ord)^b=b from hB) ▸ isPrincipal_add_omega0_opow b
      exact (rowOne_double_iff hR hx).mp (rowOne_between hR le_rfl le_self_add (hP hxb hxb).le hX)
    | succ n ih =>
      have h := ih hB.1
      have hN := nextEpsLevel_isLeast hR x n
      exact ⟨h,nextEpsLevel hR x n,hN,rowOne_between hR le_rfl hN.1.2.le (hN.2 ⟨hB.1,hxb⟩) hX⟩
  have hN := nextEpsLevel_isLeast hR x n
  exact ⟨hI,nextEpsLevel hR x n,hN,rowOne_between hR le_rfl hN.1.2.le (hN.2 ⟨hB,hxb⟩) hX⟩

def RowOneExactCap (R : Rows) (x c : Ord) : Prop :=
  x≤c ∧ ∀ y≥x, R 1 x y ↔ y≤c

theorem RowOneExactCap.unique {R : Rows} {x c d : Ord}
    (hc : RowOneExactCap R x c) (hd : RowOneExactCap R x d) : c=d :=
  le_antisymm ((hd.2 c hc.1).mp ((hc.2 c hc.1).mpr le_rfl))
    ((hc.2 d hd.1).mp ((hd.2 d hd.1).mpr le_rfl))

theorem interior_has_cap {R : Rows} (hR : presents (· ≤ 1) true R)
    (a : Ord) (n : ℕ) {x : Ord} (hax : a<x) (hxb : x<nextEpsLevel hR a n) :
    ∃ c<nextEpsLevel hR a n, RowOneExactCap R x c := by
  have hN := nextEpsLevel_isLeast hR a n
  have hn : x∉level R n := fun h => hxb.not_ge (hN.2 ⟨h,hax⟩)
  have hBad : ¬ R 1 x (nextEpsLevel hR a n) :=
    fun h => hn ((reach_level_raises hR n hxb hN.1.1 h).1)
  have hF : ¬ OneBlockClosed R x :=
    fun h => hBad ((oneBlockClosed_iff_unbounded hR x).mp h _ hxb.le)
  obtain ⟨c,hxc,hC⟩ := oneBlock_failure_exact_cut hR hF
  exact ⟨c,lt_of_not_ge (fun H => hBad ((hC _ hxb.le).mpr H)),hxc,hC⟩

noncomputable def insideCap {R : Rows} (hR : presents (· ≤ 1) true R)
    (a : Ord) (n : ℕ) (x : Ord) : Ord :=
  if h : a<x ∧ x<nextEpsLevel hR a n then (interior_has_cap hR a n h.1 h.2).choose else x

theorem insideCap_spec {R : Rows} (hR : presents (· ≤ 1) true R)
    (a : Ord) (n : ℕ) {x : Ord} (hax : a<x) (hxb : x<nextEpsLevel hR a n) :
    insideCap hR a n x<nextEpsLevel hR a n ∧ RowOneExactCap R x (insideCap hR a n x) := by
  unfold insideCap
  rw [dif_pos ⟨hax,hxb⟩]
  exact (interior_has_cap hR a n hax hxb).choose_spec

/-- Finite moves between higher bands need only respect the endpoint
of each interior source, not its individual resemblance atoms. -/
structure HigherBandCapMap {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) (a d : Ord) (F : Finset Ord) (g : Ord → Ord) : Prop where
  old : ∀ x∈F, x<a → g x=x
  new : ∀ x∈F, a≤x → d≤g x ∧ g x<nextEpsLevel hR d n
  anchor : g a=d
  order : ∀ x∈F, ∀ y∈F, x≤y ↔ g x≤g y
  add : ∀ x∈F, ∀ y∈F, ∀ z∈F, x+y=z ↔ g x+g y=g z
  cap : ∀ x∈F, a<x → g (insideCap hR a n x)=insideCap hR d n (g x)

theorem level_succ_closed_at_of_cap_moves {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) {a : Ord} (ha : 0<a) (hn : a∈level R n)
    (hCof : ∀ p<a, ∃ d<a, p<d ∧ d∈level R (n+1))
    (hMove : ∀ F : Finset Ord, (∀ x∈F, x<nextEpsLevel hR a n) → ∀ p<a,
      ∃ d g, p<d ∧ d<a ∧ d∈level R (n+1) ∧ HigherBandCapMap hR n a d F g) :
    a∈level R (n+1) := by
  have hNext := nextEpsLevel_isLeast hR a n
  refine ⟨hn,nextEpsLevel hR a n,hNext,?_⟩
  have hE : (ω : Ord)^a=a := level_epsilon n hn
  apply epsilonBandTransport_closes hR hNext.1.2.le (epsilon_is_limit hE)
  intro F hF p hp
  let G := insert a (F ∪ F.image (insideCap hR a n))
  have haG : a∈G := Finset.mem_insert_self _ _
  have hFG : F⊆G := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hCG (x : Ord) (hx : x∈F) : insideCap hR a n x∈G :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have hG (x : Ord) (hx : x∈G) : x<nextEpsLevel hR a n := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hNext.1.2
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hF x hx
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      by_cases hY : a<y
      · exact (insideCap_spec hR a n hY (hF y hy)).1
      · simpa [insideCap,hY] using hF y hy
  obtain ⟨d,g,hpd,hda,hd,hM⟩ := hMove G hG p hp
  obtain ⟨e,hea,hde,he⟩ := hCof d hda
  have hD := nextEpsLevel_isLeast hR d n
  have hReach : R 1 d (nextEpsLevel hR d n) := by
    obtain ⟨_,q,hQ,hRq⟩ := hd
    exact (hQ.unique hD) ▸ hRq
  refine ⟨d,nextEpsLevel hR d n,g,hpd,hD.1.2.le,(hD.2 ⟨he.1,hde⟩).trans hea.le,hReach,
    ⟨fun x hx => hM.old x (hFG hx),fun x hx => hM.new x (hFG hx),hM.anchor,
      fun x hx y hy => hM.order x (hFG hx) y (hFG hy),
      fun x hx y hy z hz => hM.add x (hFG hx) y (hFG hy) z (hFG hz),?_⟩⟩
  intro x hx y hy hax _
  have hGX : d<g x := by
    rw [←hM.anchor]
    exact lt_of_not_ge (fun h => hax.not_ge ((hM.order x (hFG hx) a haG).mpr h))
  have hC := (insideCap_spec hR a n hax (hF x hx)).2
  have hD' := (insideCap_spec hR d n hGX (hM.new x (hFG hx) hax.le).2).2
  have cutForm {u v c : Ord} (h : RowOneExactCap R u c) :
      R 1 u v ↔ u≤v ∧ v≤c :=
    ⟨fun H => ⟨presented_row_le hR le_rfl H,(h.2 v (presented_row_le hR le_rfl H)).mp H⟩,
      fun ⟨hUV,hVC⟩ => (h.2 _ hUV).mpr hVC⟩
  rw [cutForm hC,cutForm hD',←hM.cap x (hFG hx) hax]
  exact and_congr (hM.order x (hFG hx) y (hFG hy))
    (hM.order y (hFG hy) _ (hCG x hx))

end Proofs.Dec8

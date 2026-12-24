import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondUnif
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageAdd

/-!
# No Łoś theorem, no elementary map

M = (L_δ[V], ∈, V), M_I = the iterate along I ≠ ∅.

`cofK_not_elem`: **if a nondecreasing unbounded function h : κ → δ is definable over M, then M → M_I is not elementary.** Proof: let M_I have a function with the same
definition. Its value at a point κ_i below the image of κ is below the image of some ordinal d < δ, since M is cofinal in M_I. But this value is at least the image of h(ξ)
for all ξ < κ.

`cst_elem_iff`: so, if `Acc V δ`, **M → M_I is elementary iff Łoś's theorem holds for all formulas**, iff there is no such h.

`stage_elem_iff`: the same for the map from a well-founded stage M_I to M_{I+J}: the condition is the one for the stage, (L_δ'[V'], ∈, V') ≅ M_I.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Two sentences on a definition χ of a function -/

section Sentences
variable {r : ℕ} (χ : F (r+2))

/-- "χ gives a value at each element of k." -/
noncomputable def totF : F (r+1) := all' fun _ => imp' (mem' (Fin.last (r+1)) (Fin.last r).castSucc)
  (ex' fun _ => sub.{v} χ (Fin.addCases (fun i => i.castSucc.castSucc.castSucc) ![(Fin.last (r+1)).castSucc, Fin.last (r+2)] : Fin (r+2) → Fin (r+1+1+1)))

/-- "The values of χ do not decrease." -/
noncomputable def monF : F r := all' fun _ => all' fun _ => all' fun _ => all' fun _ =>
  imp' (mem' (Fin.last r).castSucc.castSucc.castSucc (Fin.last (r+1)).castSucc.castSucc)
    (imp' (sub.{v} χ (Fin.addCases (fun i => i.castSucc.castSucc.castSucc.castSucc) ![(Fin.last r).castSucc.castSucc.castSucc, (Fin.last (r+2)).castSucc] : Fin (r+2) → Fin (r+1+1+1+1)))
      (imp' (sub.{v} χ (Fin.addCases (fun i => i.castSucc.castSucc.castSucc.castSucc) ![(Fin.last (r+1)).castSucc.castSucc, Fin.last (r+3)] : Fin (r+2) → Fin (r+1+1+1+1)))
        (or' (mem' (Fin.last (r+2)).castSucc (Fin.last (r+3))) (eq' (Fin.last (r+2)).castSucc (Fin.last (r+3))))))

variable {X : Type v} (E : X → X → Prop) (P : X → Prop) (p : Fin r → X)

theorem tr_totF (k : X) : Tr E P (totF.{v} χ) (Fin.snoc p k) ↔ ∀ a, E a k → ∃ y, Tr E P χ (Fin.append p ![a, y]) := by
  refine (tr_all _ _ _ _).trans (forall_congr' fun a => (tr_imp _ _ _ _ _).trans (imp_congr ?_ ((tr_ex _ _ _ _).trans (exists_congr fun y => (tr_sub _ _ _ _ _).trans (iff_of_eq (congrArg _ ?_))))))
  · rw [tr_mem, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · rw [Fin.append_right, Function.comp_apply, Fin.addCases_right]
      revert i; exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

theorem tr_monF : Tr E P (monF.{v} χ) p ↔ ∀ a b y z, E a b → Tr E P χ (Fin.append p ![a, y]) → Tr E P χ (Fin.append p ![b, z]) → E y z ∨ y = z := by
  refine (tr_all _ _ _ _).trans (forall_congr' fun a => (tr_all _ _ _ _).trans (forall_congr' fun b => (tr_all _ _ _ _).trans (forall_congr' fun y =>
    (tr_all _ _ _ _).trans (forall_congr' fun z => ?_))))
  refine (tr_imp _ _ _ _ _).trans (imp_congr ?_ ((tr_imp _ _ _ _ _).trans (imp_congr ((tr_sub _ _ _ _ _).trans (iff_of_eq (congrArg _ ?_)))
    ((tr_imp _ _ _ _ _).trans (imp_congr ((tr_sub _ _ _ _ _).trans (iff_of_eq (congrArg _ ?_))) ((tr_or _ _ _ _ _).trans (or_congr ?_ ?_)))))))
  · rw [tr_mem]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · rw [Fin.append_right, Function.comp_apply, Fin.addCases_right]
      revert i; exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · rw [Fin.append_right, Function.comp_apply, Fin.addCases_right]
      revert i; exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  · rw [tr_mem]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · rw [tr_eq]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Sentences

section Maps
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **M → M_I is elementary** for all formulas in ∈ and V. -/
def CstElem (I : Type u) [LinearOrder I] : Prop := ∀ (n : ℕ) (φ : F n) (x : Fin n → Lev V (typeLT A)), TrI hE H I φ (fun i => SIter.cst hE H I (x i)) ↔ TrM A V φ x

include hE H in
/-- **A definable nondecreasing unbounded function κ → δ makes M → M_I not elementary**, I ≠ ∅. -/
theorem cofK_not_elem (h : CofK c V) (I : Type u) [LinearOrder I] [Nonempty I] : ¬ CstElem hE H I := by
  intro L
  have hV := ((normalAt_iff hE).mp H).1
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  obtain ⟨g, g1, g2, g3, r, χ, p, e⟩ := h
  obtain ⟨i⟩ := ‹Nonempty I›
  let o {a : Ordinal.{u}} (h : a < typeLT A) : Lev V (typeLT A) := ⟨a.toZFSet, (ord_mem _ _).mpr h⟩
  let ps (x : Iio c) : Lev V (typeLT A) := o (typein_lt_type (α := A) (· < ·) x.1)
  have val (a y : Lev V (typeLT A)) : TrM A V (χ : F (r+2)) (Fin.append p ![a, y]) ↔ ∃ x : Iio c, a.1 = (place x.1).toZFSet ∧ y.1 = (g x).toZFSet := (e ![a, y]).symm
  have vec (a y : Lev V (typeLT A)) : (fun j => SIter.cst hE H I ((Fin.append p ![a, y] : Fin (r+2) → _) j)) =
      Fin.append (fun j => SIter.cst hE H I (p j)) ![SIter.cst hE H I a, SIter.cst hE H I y] := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
      revert j; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  -- the two sentences
  have T1 := (tr_totF (χ : F (r+2)) (SIter.mem hE H I) (SIter.big hE H I) (fun j => SIter.cst hE H I (p j)) (SIter.kap hE H I)).mp (by
    have := (L _ _ (Fin.snoc p (kapL c V hE))).mpr ((tr_totF (χ : F (r+2)) _ _ p (kapL c V hE)).mpr fun a ha => by
      obtain ⟨u, hu, e⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨x, rfl⟩ := below hu
      exact ⟨o (g1 x), (val a _).mpr ⟨x, e.symm, rfl⟩⟩)
    refine Eq.mp (congrArg (TrI hE H I (totF.{u+1} (χ : F (r+2)))) (funext fun j => ?_)) this
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]; rfl
    · simp only [Fin.snoc_castSucc])
  have T2 := (tr_monF (χ : F (r+2)) (SIter.mem hE H I) (SIter.big hE H I) (fun j => SIter.cst hE H I (p j))).mp ((L _ _ p).mpr
    ((tr_monF (χ : F (r+2)) _ _ p).mpr fun a b y z ab ha hb => by
      obtain ⟨x, e1, e2⟩ := (val _ _).mp ha
      obtain ⟨x', e3, e4⟩ := (val _ _).mp hb
      have ab : a.1 ∈ b.1 := ab
      rw [e1, e3, Ordinal.toZFSet_mem_toZFSet_iff] at ab
      rcases (g2 (show x ≤ x' from (place_lt.mp ab).le)).lt_or_eq with l | l
      · exact .inl (show y.1 ∈ z.1 by rw [e2, e4]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
      · exact .inr (Subtype.ext (by rw [e2, e4, l]))))
  -- the value at κ_i
  obtain ⟨y, hy⟩ := T1 _ (pt_kap hE H i)
  obtain ⟨G, rfl⟩ := exists_cl hE H y
  obtain ⟨n, f, a, hf, eF⟩ := id G.2
  obtain ⟨d, hd⟩ := hf.bounded hV hE
  obtain ⟨x, hx⟩ := g3 _ (typein_lt_type (α := A) (· < ·) d)
  have l : SIter.mem hE H I (SIter.cst hE H I (ps x)) (SIter.pt hE H i) :=
    AE.mono (M.ae_snoc (a := (Fin.elim0 : Fin 0 → I)) (i := i) (fun k => k.elim0) (fun _ => Ioi x) (ae_of_forall _ fun _ => M.tail _)) fun s hs =>
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (show x.1 < (s i).1 from hs))
  have h1 : TrI hE H I (χ : F (r+2)) (Fin.append (fun j => SIter.cst hE H I (p j)) ![SIter.cst hE H I (ps x), SIter.cst hE H I (o (g1 x))]) := by
    rw [← vec]; exact (L _ _ _).mpr ((val _ _).mpr ⟨x, rfl, rfl⟩)
  have hF (s) : G.1 s ∈ Lev V (place d) := by rw [eF]; exact hd _
  rcases T2 _ _ _ _ l h1 hy with k | k
  · have k : Lg hE H I {s | (g x).toZFSet ∈ G.1 s} := k
    obtain ⟨s, hs⟩ := M.ae_ne k
    exact absurd ((ord_mem _ _).mp (lev_transitive (V := V) _ _ (hF s) _ hs)) (not_lt.mpr hx)
  · obtain ⟨s, hs⟩ := M.ae_ne ((cl_eq hE H).mp k)
    have hs : (g x).toZFSet = G.1 s := hs
    exact absurd ((ord_mem _ _).mp (hs ▸ hF s)) (not_lt.mpr hx)

/-- **A formula that is true in M and false in M_I**, at the images of the same elements. -/
theorem cofK_formula (h : CofK c V) (I : Type u) [LinearOrder I] [Nonempty I] : ∃ (n : ℕ) (φ : F n) (x : Fin n → Lev V (typeLT A)),
    TrM A V φ x ∧ ¬ TrI hE H I φ fun i => SIter.cst hE H I (x i) := by
  by_contra no
  push Not at no
  refine cofK_not_elem hE H h I fun n φ x => ⟨fun k => ?_, no n φ x⟩
  by_contra k'
  exact (tr_not _ _ _ _).mp (no n (not' φ) x ((tr_not _ _ _ _).mpr k')) k

/-- **The map from M into an iterate is elementary iff Łoś's theorem holds for all formulas**, iff there is no definable nondecreasing unbounded function κ → δ. -/
theorem cst_elem_iff (acc : Acc V (typeLT A)) (I : Type u) [LinearOrder I] [Nonempty I] :
    (CstElem hE H I ↔ ¬ CofK c V) ∧ (LosAll hE H I ↔ ¬ CofK c V) :=
  ⟨⟨fun L h => cofK_not_elem hE H h I L, fun no _ φ x => cst_elem hE H (acc_unif hE H acc no I) φ x⟩, (los_all_iff hE H).trans (unif_iff hE H acc I)⟩

/-! ### From a stage to a later one -/

variable (I J : Type u) [LinearOrder I] [LinearOrder J] [WellFoundedLT J] [WellFoundedLT (OI hE H I)]

/-- **The map M_I → M_{I+J} is elementary iff N ≅ M_I has no definable nondecreasing unbounded function κ' → δ'.** N = (L_δ'[V'], ∈, V') is the well-founded stage. -/
theorem stage_elem_iff [Nonempty J] (acc : Acc (VI hE H I) (typeLT (OI hE H I))) :
    (∀ (n : ℕ) (φ : F n) (x : Fin n → SIter hE H I), TrI hE H (I ⊕ₗ J) φ (fun k => SIter.map hE H (il_mono I J) (x k)) ↔ TrI hE H I φ x) ↔
      ¬ CofK (cI hE H I) (VI hE H I) := by
  refine Iff.trans ?_ (cst_elem_iff (ampI hE H I) (norI hE H I) acc J).1
  obtain ⟨i, i1, -⟩ := stage_add hE H I J
  have key (n : ℕ) (φ : F n) (x : Fin n → SIter hE H I) : TrI hE H (I ⊕ₗ J) φ (fun k => SIter.map hE H (il_mono I J) (x k)) ↔
      TrI (ampI hE H I) (norI hE H I) J φ fun k => SIter.cst (ampI hE H I) (norI hE H I) J ((col hE H I).e (x k)) := by
    refine Iff.trans (iff_of_eq (congrArg _ (funext fun k => (i1 (x k)).symm))) (tr_equiv i.e i.mem i.big _ φ _).symm
  have key' (n : ℕ) (φ : F n) (x : Fin n → SIter hE H I) : TrI hE H I φ x ↔ TrM (OI hE H I) (VI hE H I) φ fun k => (col hE H I).e (x k) :=
    tr_equiv (col hE H I).e (col hE H I).mem (col hE H I).big _ φ x
  constructor
  · intro L n φ x
    choose y hy using fun k => (col hE H I).e.surjective (x k)
    obtain rfl : (fun k => (col hE H I).e (y k)) = x := funext hy
    exact (key n φ y).symm.trans ((L n φ y).trans (key' n φ y))
  · exact fun L n φ x => (key n φ x).trans ((L n φ _).trans (key' n φ x).symm)

end Maps
end LogicUnity.CrossRepo.MainCoitPart

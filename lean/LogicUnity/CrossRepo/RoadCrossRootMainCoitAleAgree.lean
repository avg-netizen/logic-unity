import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleTail

/-!
# Agreement of two structures whose maps agree, for each limit δ

`same_of_maps`: δ is a limit, δ' is a limit, j : L_δ[V] → T and j' : L_δ'[V'] → T' keep bounded formulas, with one predicate C for both images. **If j(o) = j'(o)
for all ordinals o below δ and δ', then L_a[V] = L_a[V'] for a ≤ δ, δ', V and V' agree on the sets that are in both structures, and j and j' agree on them.**

`agree`: the same for the maps into the iterates along θ. In `CoitStageComp` this is proved for ample δ, δ' and one κ; here κ = κ' is not a hypothesis.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert
open MainCoitPart.Stg (iso_id lev_common)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- A set that is defined over B by ψ goes to the set that is defined over j(B) by ψ. -/
theorem map_def {V V' T : Set ZFSet.{u}} {δ : Ordinal.{u}} {j : Lev V δ → T} (hj : Bdd V V' j) {m : ℕ} (ψ : Fm (m+2)) (p : Fin m → Lev V δ) (x B : Lev V δ)
    (h : ∀ z, z ∈ x.1 ↔ z ∈ B.1 ∧ ψ.Sat (ZV V) (Fin.snoc (Fin.snoc (fun i => (p i).1) z : Fin (m+1) → ZFSet.{u}) B.1 : Fin (m+2) → ZFSet.{u})) (z : ZFSet.{u}) :
    z ∈ (j x).1 ↔ z ∈ (j B).1 ∧ ψ.Sat (ZV V') (Fin.snoc (Fin.snoc (fun i => (j (p i)).1) z : Fin (m+1) → ZFSet.{u}) (j B).1 : Fin (m+2) → ZFSet.{u}) := by
  let ρ : Fin (m+2) → Fin (m+3) := Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last _) : Fin (m+1) → _) (Fin.last (m+1)).castSucc
  have hψ : Bd.{u+1} (m+2) fun S x => ψ.Sat S x := ⟨ψ, fun _ _ => Iff.rfl⟩
  have hr := hψ.rename ρ
  have hQ : Bd.{u+1} (m+2) fun S v => (∀ z, S.E z (v (Fin.last m).castSucc) → S.E z (v (Fin.last _)) ∧ ψ.Sat S ((Fin.snoc v z : Fin (m+3) → S.M) ∘ ρ)) ∧
      ∀ z, S.E z (v (Fin.last _)) → ψ.Sat S ((Fin.snoc v z : Fin (m+3) → S.M) ∘ ρ) → S.E z (v (Fin.last m).castSucc) := by
    refine Bd.and (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨Fin.last _, fun _ _ => ?_⟩ ⟨(Fin.last _).castSucc, fun _ _ => ?_⟩) (hr.congr fun _ _ => ?_)))
      (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (hr.congr fun _ _ => ?_) (Bd.mem ⟨Fin.last _, fun _ _ => ?_⟩ ⟨(Fin.last m).castSucc.castSucc, fun _ _ => ?_⟩)))
    all_goals first | rfl | simp
  have e {S : Set ZFSet.{u}} (q : Fin m → S) (x B : S) (z : ZFSet.{u}) : (Fin.snoc (fun i => ((Fin.snoc (Fin.snoc q x : Fin (m+1) → S) B : Fin (m+2) → S) i).1) z : Fin (m+3) → ZFSet.{u}) ∘ ρ =
      (Fin.snoc (Fin.snoc (fun i => (q i).1) z : Fin (m+1) → ZFSet.{u}) B.1 : Fin (m+2) → ZFSet.{u}) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ρ, Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [ρ, Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
      · simp only [ρ, Function.comp_apply, Fin.snoc_castSucc]
  have k := hj.bd hQ (Fin.snoc (Fin.snoc p x : Fin (m+1) → Lev V δ) B : Fin (m+2) → Lev V δ)
  have ej : (fun i => (j ((Fin.snoc (Fin.snoc p x : Fin (m+1) → Lev V δ) B : Fin (m+2) → Lev V δ) i)).1) =
      fun i => ((Fin.snoc (Fin.snoc (fun i => j (p i)) (j x) : Fin (m+1) → T) (j B) : Fin (m+2) → T) i).1 := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      · simp only [Fin.snoc_castSucc]
  rw [ej] at k
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at k
  have s1 (z) := iff_of_eq (congrArg (ψ.Sat (ZV V)) (e p x B z))
  have s2 (z) := iff_of_eq (congrArg (ψ.Sat (ZV V')) (e (fun i => j (p i)) (j x) (j B) z))
  obtain ⟨k1, k2⟩ := k.mp ⟨fun z hz => ⟨((h z).mp hz).1, (s1 z).mpr ((h z).mp hz).2⟩, fun z h1 h2 => (h z).mpr ⟨h1, (s1 z).mp h2⟩⟩
  exact ⟨fun hz => ⟨(k1 z hz).1, (s2 z).mp (k1 z hz).2⟩, fun hz => k2 z hz.1 ((s2 z).mpr hz.2)⟩

section Same
variable {V V' C T T' : Set ZFSet.{u}} {δ δ' : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (hδ' : Order.IsSuccLimit δ') (hω : ω < δ) (hω' : ω < δ')
variable {j : Lev V δ → T} (hj : Bdd V C j) {j' : Lev V' δ' → T'} (hj' : Bdd V' C j')
include hδ hδ' hω hω' hj hj'

/-- **The maps decide the structure.** -/
theorem same_of_maps (fix : ∀ o (h : o < δ) (h' : o < δ'), (j (od V h)).1 = (j' (od V' h')).1) :
    (∀ a ≤ δ, a ≤ δ' → Lev V a = Lev V' a) ∧ (∀ x ∈ Lev V δ, x ∈ Lev V' δ' → (x ∈ V ↔ x ∈ V')) ∧
      ∀ x (h : x ∈ Lev V δ) (h' : x ∈ Lev V' δ'), (j ⟨x, h⟩).1 = (j' ⟨x, h'⟩).1 := by
  have big (x) (h : x ∈ Lev V δ) (h' : x ∈ Lev V' δ') (e : (j ⟨x, h⟩).1 = (j' ⟨x, h'⟩).1) : x ∈ V ↔ x ∈ V' := by
    have b : Bd.{u+1} 1 fun S x => S.P (x 0) := Bd.big ⟨0, fun _ _ => rfl⟩
    have k1 := hj.bd b ![⟨x, h⟩]
    have k2 := hj'.bd b ![⟨x, h'⟩]
    have k1 : x ∈ V ↔ (j ⟨x, h⟩).1 ∈ C := k1
    have k2 : x ∈ V' ↔ (j' ⟨x, h'⟩).1 ∈ C := k2
    rw [k1, k2, e]
  have main (a : Ordinal.{u}) : a ≤ δ → a ≤ δ' → Lev V a = Lev V' a ∧ ∀ x (h : x ∈ Lev V δ) (h' : x ∈ Lev V' δ'), x ∈ Lev V a → (j ⟨x, h⟩).1 = (j' ⟨x, h'⟩).1 := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    intro ha ha'
    have agr (b) (hb : b < a) : ∀ y ∈ Lev V b, y ∈ V ↔ y ∈ V' := fun y hy => by
      obtain ⟨e, k⟩ := ih b hb (hb.le.trans ha) (hb.le.trans ha')
      have h1 := lev_mono (hb.le.trans ha) hy
      have h2 := lev_mono (hb.le.trans ha') (e ▸ hy)
      exact big y h1 h2 (k y h1 h2 hy)
    refine ⟨?_, fun x h h' hx => ?_⟩
    · ext y
      rw [mem_lev, mem_lev]
      refine exists_congr fun b => and_congr_right fun hb => ?_
      rw [← (ih b hb (hb.le.trans ha) (hb.le.trans ha')).1, def_congr (agr b hb)]
    · obtain ⟨b, hb, m, χ, p, k⟩ := mem_lev.mp hx
      have bδ := hb.trans_le ha
      have bδ' := hb.trans_le ha'
      obtain ⟨eb, kb⟩ := ih b hb bδ.le bδ'.le
      obtain ⟨ψ, hψ⟩ := exists_rel (m+1) χ (m+2) Fin.castSucc (Fin.last _)
      obtain ⟨B, hB, kB⟩ := lev_set V b
      obtain ⟨B', hB', kB'⟩ := lev_set V' b
      have eB : B' = B := ZFSet.ext fun z => (kB' z).trans ((iff_of_eq (congrArg (z ∈ ·) eb.symm)).trans (kB z).symm)
      subst eB
      let B₁ : Lev V δ := ⟨B', lev_mono (hδ.succ_lt bδ).le hB⟩
      let B₂ : Lev V' δ' := ⟨B', lev_mono (hδ'.succ_lt bδ').le hB'⟩
      have p1 (i) : (p i).1 ∈ Lev V δ := lev_mono bδ.le (p i).2
      have p2 (i) : (p i).1 ∈ Lev V' δ' := lev_mono bδ'.le (eb ▸ (p i).2)
      have inn : (@In' V (Lev V b) (m+1) χ) = @In' V' (Lev V b) (m+1) χ := by
        have e : (fun x : Lev V b => x.1 ∈ V) = fun x : Lev V b => x.1 ∈ V' := funext fun x => propext (agr b hb _ x.2)
        funext v; unfold In'; rw [e]
      have sat (V₁ : Set ZFSet.{u}) (q : ZFSet.{u}) (hq : q ∈ Lev V b) := hψ V₁ (Lev V b) (Fin.snoc (Fin.snoc (fun i => (p i).1) q : Fin (m+1) → ZFSet.{u}) B' : Fin (m+2) → ZFSet.{u})
        (Fin.snoc p ⟨q, hq⟩) (fun x => by rw [Fin.snoc_last]; exact kB x) (fun i => by
          rw [Fin.snoc_castSucc]
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc])
      have d1 := map_def hj ψ (fun i => ⟨(p i).1, p1 i⟩) ⟨x, h⟩ B₁ fun z => (k z).trans
        ⟨fun ⟨hq, i⟩ => ⟨(kB z).mpr hq, (sat V z hq).mpr i⟩, fun ⟨hq, i⟩ => ⟨(kB z).mp hq, (sat V z _).mp i⟩⟩
      have d2 := map_def hj' ψ (fun i => ⟨(p i).1, p2 i⟩) ⟨x, h'⟩ B₂ fun z => (k z).trans
        ⟨fun ⟨hq, i⟩ => ⟨(kB z).mpr hq, (sat V' z hq).mpr (inn ▸ i)⟩, fun ⟨hq, i⟩ => ⟨(kB z).mp hq, inn ▸ (sat V' z _).mp i⟩⟩
      -- the images of the levels are the same
      have jB : (j B₁).1 = (j' B₂).1 := by
        obtain ⟨β, e1, e2⟩ := image_lev hδ hω hj bδ
        obtain ⟨β', e1', e2'⟩ := image_lev hδ' hω' hj' bδ'
        have : β = β' := Ordinal.toZFSet_injective (e1.symm.trans ((fix b bδ bδ').trans e1'))
        subst this
        rw [show B₁ = bxe V hδ bδ from Subtype.ext (bx_eq kB), show B₂ = bxe V' hδ' bδ' from Subtype.ext (bx_eq kB'), e2, e2']
      have jp (i) : (j ⟨(p i).1, p1 i⟩).1 = (j' ⟨(p i).1, p2 i⟩).1 := kb _ _ _ (p i).2
      refine ZFSet.ext fun z => (d1 z).trans (Iff.trans ?_ (d2 z).symm)
      rw [jB]
      simp only [jp]
  have all : ∀ x (h : x ∈ Lev V δ) (h' : x ∈ Lev V' δ'), (j ⟨x, h⟩).1 = (j' ⟨x, h'⟩).1 := fun x h h' => by
    rcases le_total δ δ' with l | l
    · exact (main δ le_rfl l).2 x h h' h
    · have := main δ' l le_rfl
      exact this.2 x h h' (this.1 ▸ h')
  exact ⟨fun a h h' => (main a h h').1, fun x h h' => big x h h' (all x h h'), all⟩
end Same

/-! ### The maps into the iterates along θ -/

section Theta
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- A map of L_δ[V] into a level that comes from M_I keeps bounded formulas. -/
theorem cst_bdd {I : Type u} [LinearOrder I] {V' : Set ZFSet.{u}} {E : Ordinal.{u}} (i : Iso (dS hE H I) (levZ V' E)) :
    Bdd V V' fun x : Lev V (typeLT A) => i.e (cst hE H I x) := fun _ φ x =>
  (cst_sat hE H (I := I) φ x).symm.trans ((i.sat φ _).trans (MainCoitPart.lev_sat V' E φ _))

variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {d : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place d) (typeLT B))

/-- **Agreement.** Let i and i' be isomorphisms of the iterates along θ with levels over the club filter (they exist by `theta_level`, and are unique). If the images of each ordinal o < δ, δ'
are the same, then the levels L_a[V] and L_a[V'] are the same for a ≤ δ, δ', and V and V' agree on the common sets. -/
theorem agree {θ : Cardinal.{u}} {E E' : Ordinal.{u}} (i : Iso (dS hE H (Stage θ)) (levZ (clubZ θ) E)) (i' : Iso (dS hE' H' (Stage θ)) (levZ (clubZ θ) E'))
    (fix : ∀ o (h : o < typeLT A) (h' : o < typeLT B), (i.e (cst hE H (Stage θ) (od V h))).1 = (i'.e (cst hE' H' (Stage θ) (od V' h'))).1) :
    (∀ a ≤ typeLT A, a ≤ typeLT B → Lev V a = Lev V' a) ∧ ∀ x ∈ Lev V (typeLT A), x ∈ Lev V' (typeLT B) → (x ∈ V ↔ x ∈ V') :=
  have h := same_of_maps hE hE' ((omega_lt hE H).trans (typein_lt_type _ c)) ((omega_lt hE' H').trans (typein_lt_type _ d)) (cst_bdd hE H i) (cst_bdd hE' H' i') fix
  ⟨h.1, h.2.1⟩
end Theta

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale

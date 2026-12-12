import LogicUnity.Lanes.AstraC4.StrictTernaryGeometry
import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! Images of ambient words with a binary digit followed by one or two trits. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module
noncomputable section

local notation "V" => Fin 4 → ℝ
local notation "Block" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Space" => Submodule ℝ V
local notation "im" M:arg => LinearMap.range (Matrix.mulVecLin M)
local notation "ker" M:arg => LinearMap.ker (Matrix.mulVecLin M)
local notation:75 M:76 " ▷ " U:76 => Submodule.map (Matrix.mulVecLin M) U

/-- The two successive images of the binary hyperplane and the effect of a
single binary digit on each ambient flag. -/
structure TernaryFlags (G : Sym → Block) (U K W Z : Space) : Prop where
  complement : IsCompl K U
  binaryImage : im (G .t) = U
  tritImageW : ∀ c : Fin 3, (G (tritSym c)) ▷ W = Z
  binaryImageZ : ∀ b : Bool, (G (if b then .t else .f)) ▷ Z = Z
  tritRange : ∀ c : Fin 3, im (G (tritSym c)) ≤ K ⊔ W
  binaryFlag : ∀ b : Bool, (G (if b then .t else .f)) ▷ (K ⊔ W) ≤ W
  tritFlag : ∀ c : Fin 3, (G (tritSym c)) ▷ (K ⊔ W) ≤ K ⊔ Z
  binaryDeepFlag : ∀ b : Bool, (G (if b then .t else .f)) ▷ (K ⊔ Z) ≤ Z

namespace TernaryFlags
variable {G : Sym → Block} {U K W Z : Space} (h : TernaryFlags G U K W Z)
include h

theorem binaryTrit (b : Bool) (c : Fin 3) :
    im (G (if b then .t else .f) * G (tritSym c)) ≤ W := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.map_mono (h.tritRange c)).trans (h.binaryFlag b)

theorem tritTrit (c d : Fin 3) :
    im (G (tritSym c) * G (tritSym d)) ≤ K ⊔ Z := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.map_mono (h.tritRange d)).trans (h.tritFlag c)

theorem binaryTritTrit (b : Bool) (c d : Fin 3) :
    im (G (if b then .t else .f) * (G (tritSym c) * G (tritSym d))) ≤ Z := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.map_mono (h.tritTrit c d)).trans (h.binaryDeepFlag b)

end TernaryFlags

private theorem map_radix {X Y P Q : Block} (h : X * Y = P * Q) (S : Space) :
    X ▷ (Y ▷ S) = P ▷ (Q ▷ S) := by
  simpa only [Matrix.mulVecLin_mul, Submodule.map_comp] using
    congrArg (fun M : Block => M ▷ S) h

private theorem cancel_on {F : Block} {U P Q : Space} (disj : Disjoint U (ker F))
    (hp : P ≤ U) (hq : Q ≤ U) (eq : F ▷ P = F ▷ Q) : P = Q := by
  have cancel {S R : Space} (hs : S ≤ U) (hr : R ≤ U) (le : F ▷ S ≤ F ▷ R) : S ≤ R := by
    intro x hx
    obtain ⟨y,hy,he⟩ := le (Submodule.mem_map_of_mem hx)
    exact LinearMap.disjoint_ker_iff_injOn.mp disj (hr hy) (hs hx) he ▸ hy
  exact le_antisymm (cancel hp hq eq.le) (cancel hq hp eq.ge)

private theorem maps_ker_onto {F C : Block} (h : C ▷ (ker F) ≤ ker F)
    (disj : Disjoint (ker F) (ker C)) : C ▷ (ker F) = ker F := by
  have inv : ∀ x ∈ ker F, C.mulVecLin x ∈ ker F :=
    fun _ hx => h (Submodule.mem_map_of_mem hx)
  have onto := LinearMap.surjective_of_injective
    ((LinearMap.injective_restrict_iff_disjoint inv).mpr disj)
  apply le_antisymm h
  intro x hx
  obtain ⟨y,he⟩ := onto ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val he⟩

/-- Each binary–trit prefix lands in the common image W, and each
binary–trit–trit prefix lands in its next ternary image Z. -/
theorem strict_exact_ternary_flags (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    let G := leading I
    let U := im (G .f)
    let K := ker (G .f)
    let W := (G .d0) ▷ U
    let Z := (G .d0) ▷ W
    TernaryFlags G U K W Z := by
  let G := leading I
  let F := G .f
  let T := G .t
  let A := G .d0
  let B := G .d1
  let C := G .d2
  let U := im F
  let K := ker F
  obtain ⟨_,tU,fU,_,_,_,_,_,_,_⟩ := strict_exact_common_binary_image I h00 hw hs rel
  obtain ⟨L,W,_,_,lU,wU,_,_,kC,aU,bU,cU,_,_,fW,tW,_,_⟩ :=
    strict_exact_common_ternary_geometry I h00 hw hs rel
  let Z := A ▷ W
  change TernaryFlags G U K (A ▷ U) (A ▷ (A ▷ U))
  rw [show A ▷ U = W from aU]
  have dj : Disjoint U K := Submodule.disjoint_ker_of_finrank_le F.mulVecLin (by rw [show F ▷ U = U from fU])
  have all : U ⊔ K = ⊤ := by
    apply top_unique
    apply (LinearMap.map_le_map_iff F.mulVecLin).mp
    rw [Submodule.map_top, show F ▷ U = U from fU]
  have compl : IsCompl K U := ⟨dj.symm,codisjoint_iff.mpr ((sup_comm K U).trans all)⟩
  have fk : F ▷ K = ⊥ := LinearMap.le_ker_iff_map.mp le_rfl
  have into_ker {D E : Block} (h : F * D = E * F) : D ▷ K ≤ K := by
    apply LinearMap.le_ker_iff_map.mpr
    rw [map_radix h, fk, Submodule.map_bot]
  have ak := into_ker rel.f0
  have ck : C ▷ K = K := maps_ker_onto (into_ker rel.f2) (dj.symm.mono_right (kC.le.trans lU))
  have tkFixed : T ▷ K = C ▷ (T ▷ K) := by
    calc T ▷ K = T ▷ (C ▷ K) := congrArg (fun S : Space => T ▷ S) ck.symm
         _ = _ := map_radix rel.t2 K
  have tkW : T ▷ K ≤ W := by
    calc T ▷ K = C ▷ (T ▷ K) := tkFixed
         _ ≤ C ▷ U := Submodule.map_mono ((show T ▷ K ≤ im T from LinearMap.map_le_range).trans tU.le)
         _ = W := cU
  have zW : Z ≤ W := (Submodule.map_mono wU).trans aU.le
  have bwW : B ▷ W ≤ W := (Submodule.map_mono wU).trans bU.le
  have cwW : C ▷ W ≤ W := (Submodule.map_mono wU).trans cU.le
  have fZ : F ▷ Z = Z := (map_radix rel.f0 W).trans (congrArg (fun S : Space => A ▷ S) fW)
  have bZ : B ▷ W = Z := by
    apply cancel_on dj (bwW.trans wU) (zW.trans wU)
    rw [map_radix (show F * B = A * T from rel.f1), show T ▷ W = W from tW, fZ]
  have cZ : C ▷ W = Z := by
    apply cancel_on dj (cwW.trans wU) (zW.trans wU)
    rw [map_radix (show F * C = B * F from rel.f2), show F ▷ W = W from fW, bZ, fZ]
  have tZ : T ▷ Z = Z := (map_radix rel.t0 W).trans
    ((congrArg (fun S : Space => B ▷ S) tW).trans bZ)
  have tkZ : T ▷ K ≤ Z := tkFixed.le.trans ((Submodule.map_mono tkW).trans cZ.le)
  have bkZ : B ▷ K ≤ K ⊔ Z := by
    rw [sup_comm]
    apply (LinearMap.map_le_map_iff F.mulVecLin).mp
    rw [map_radix (show F * B = A * T from rel.f1), fZ]
    exact Submodule.map_mono tkW
  have tritK (c : Fin 3) : G (tritSym c) ▷ K ≤ K ⊔ Z := by
    fin_cases c
    · exact ak.trans le_sup_left
    · exact bkZ
    · exact ck.le.trans le_sup_left
  have tritU (c : Fin 3) : G (tritSym c) ▷ U = W := by
    fin_cases c
    · exact aU
    · exact bU
    · exact cU
  have tritW (c : Fin 3) : G (tritSym c) ▷ W = Z := by
    fin_cases c
    · rfl
    · exact bZ
    · exact cZ
  refine ⟨compl,tU,tritW,?_,?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact fZ
    · exact tZ
  · intro c
    rw [← Submodule.map_top, ← compl.sup_eq_top, Submodule.map_sup, tritU]
    exact sup_le ((tritK c).trans (sup_le_sup_left zW K)) le_sup_right
  · intro b
    cases b
    · change F ▷ (K ⊔ W) ≤ W
      rw [Submodule.map_sup, fk, bot_sup_eq]
      exact fW.le
    · change T ▷ (K ⊔ W) ≤ W
      rw [Submodule.map_sup]
      exact sup_le tkW tW.le
  · intro c
    rw [Submodule.map_sup, tritW]
    exact sup_le (tritK c) le_sup_right
  · intro b
    cases b
    · change F ▷ (K ⊔ Z) ≤ Z
      rw [Submodule.map_sup, fk, bot_sup_eq, fZ]
    · change T ▷ (K ⊔ Z) ≤ Z
      rw [Submodule.map_sup]
      exact sup_le tkZ tZ.le

end
end LogicUnity.Lanes.AstraC4

import LogicUnity.CrossRepo.RoadWeakBaseOmrSys

/-!
# WEAK BASE: recovery and the restriction theorem on ℕ, against `rep S`, for ω·ξ and for ξ ↦ β + ξ

On the model ℕ, for well-orders Y = (D, L) on sets of numbers with rank function φ and order type κ. The world is ω^(ω + κ) for ω·ξ and ω^κ for ξ ↦ β + ξ.

* **`keepM_true`, `keepB_true`**: if g on names names the function f of the ordinals, then g keeps all patterns (`KeepM`, `KeepB`) iff f carries copies to copies (`Carries`): the hypothesis of `rep_recover`. **`keepM_emb`, `keepB_emb`**: g keeps all patterns iff it names an embedding of the level (`Emb`).
* **`typM_true`, `typB_true`**: two lists of points, in two worlds, have the same type (`TypM`, `TypB`) iff they have a common type of the level (`HasType`).
* **`leaM_true`, `leaT_true`**: "least list of its type" is "the places σ of the least copy of P", as in the conclusion of `closed_parts`.
* **`partsM_true`, `partsB_true`**: on these worlds the properties in the hypothesis of `closed_parts` are the sets Θ of types in `ResM` and `RebAt`, with the same minimal lists. For β = 0 this is `ResB`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Omr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Std Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS HasType)

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem mul_strict : StrictMono fun x : Ordinal.{0} => ω * x := MainBenchMrp.Shift.strict (.inr rfl)
theorem add_strict (β : Ordinal.{0}) : StrictMono fun x : Ordinal.{0} => β + x := MainBenchMrp.Shift.strict (.inl ⟨β, rfl⟩)

/-- The worlds ω^(ω + κ) with ω·ξ. -/
noncomputable def sysM : Sys fun x => ω * x where
  I := {w : (Set ℕ × Set ℕ) × ((ℕ → Ordinal.{0}) × Ordinal.{0}) // Lin (𝔐 := standard) w.1.1 w.1.2 ∧ Rk w.1.1 w.1.2 w.2.1 w.2.2}
  D i := FD (𝔐 := standard) i.1.1.1
  L i := FL (𝔐 := standard) i.1.1.2
  φ i := rks i.1.2.1
  κ i := ω + i.1.2.2
  l i := sum_lin i.2.1
  R i := sum_rk i.2.2
  Cl i := ClosedM (𝔐 := standard) i.1.1.1 i.1.1.2
  Dat i := DatM (𝔐 := standard) i.1.1.1 i.1.1.2
  tup h := h.1.tup
  cl {i _} h := closedM_true i.2.1 i.2.2 h
  ex {i _} h := datM_ex (𝔐 := standard) i.2.1 h.1.tup.dom
  uq h h' := datM_uniq (𝔐 := standard) h h'
  tw {i j _ _ _} h d t d' := two_closed (𝔐 := standard) i.2.1 j.2.1 h d t d'
  iso {i j _ _} h h' := isoM_true i.2.1 i.2.2 j.2.1 j.2.2 h h'

/-- The worlds ω^κ with ξ ↦ β + ξ, for β < ω^κ. -/
noncomputable def sysB (β : Ordinal.{0}) : Sys fun x => β + x where
  I := {w : (Set ℕ × Set ℕ) × ((ℕ → Ordinal.{0}) × Ordinal.{0}) × ℕ // Lin (𝔐 := standard) w.1.1 w.1.2 ∧ Rk w.1.1 w.1.2 w.2.1.1 w.2.1.2 ∧ w.2.2 ∈ Pw (𝔐 := standard) w.1.1 w.1.2 ∧ ev w.2.1.1 w.2.2 = β}
  D i := i.1.1.1
  L i := i.1.1.2
  φ i := i.1.2.1.1
  κ i := i.1.2.1.2
  l i := i.2.1
  R i := i.2.2.1
  Cl i := ClosedB (𝔐 := standard) i.1.1.1 i.1.1.2 i.1.2.2
  Dat i := DatB (𝔐 := standard) i.1.1.1 i.1.1.2 i.1.2.2
  tup h := h.tup
  cl {i _} h := by have := closedB_true i.2.1 i.2.2.1 i.2.2.2.1 h; rwa [i.2.2.2.2] at this
  ex {i _} h := datB_ex (𝔐 := standard) i.2.1 i.2.2.2.1 h.tup.dom
  uq h h' := datB_uniq (𝔐 := standard) h h'
  tw {i j _ _ _} h d t d' := two_closedB (𝔐 := standard) i.2.1 j.2.1 j.2.2.2.1 h d t d'
  iso {i j _ _} h h' := by have := isoB_true i.2.1 i.2.2.1 j.2.1 j.2.2.1 i.2.2.2.1 j.2.2.2.1 (j.2.2.2.2.trans i.2.2.2.2.symm) h h'; rwa [i.2.2.2.2] at this

section
variable {D L D' L' : Set ℕ} {φ φ' : ℕ → Ordinal.{0}} {κ κ' : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) (l' : Lin (𝔐 := standard) D' L') (R' : Rk D' L' φ' κ')
include l R

/-- s lists names of the points ρ. -/
def Nam (D L : Set ℕ) (φ : ℕ → Ordinal.{0}) {α : Ordinal.{0}} {m : ℕ} (s : ℕ) (ρ : Fin m → Iio α) : Prop := Pts (𝔐 := standard) D L m s ∧ ∀ a : Fin m, ev φ (en s a) = ρ a

/-! ### Types and least lists -/

/-- **Least lists of a type for ω·ξ**: s is the least list of its type t iff its points are the places σ of the least copy of P, where (P, σ) is the type of the points in the level. -/
theorem leaM_true {m s t : ℕ} {ρ : Fin m → Iio (ω ^ (ω + κ))} (hm : 0 < m) (n : Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) s ρ) (h : TypM (𝔐 := standard) D L s t)
    {P : (rep fun x : Ordinal.{0} => ω * x).Pat} {σ : Fin m → Fin ((rep fun x : Ordinal.{0} => ω * x).size P)} (H : HasType (fun x => ω * x) P σ (ω ^ (ω + κ)) ρ) :
    LeaM (𝔐 := standard) D L m t s ↔ ∃ c, (rep fun x : Ordinal.{0} => ω * x).LeastCopy P (ω ^ (ω + κ) : Ordinal.{0}) c ∧ ρ = c ∘ σ :=
  sysM.lea_core mul_strict (i := ⟨((D, L), (φ, κ)), l, R⟩) hm (MainBenchMrp.Shift.least (.inr rfl) _) n h (fun _ hs => typM_ex (𝔐 := standard) l hs) H

/-- **Least lists of a type for ξ ↦ β + ξ.** -/
theorem leaT_true {m s t B : ℕ} {ρ : Fin m → Iio (ω ^ κ)} (hB : B ∈ Pw (𝔐 := standard) D L) (hm : 0 < m) (n : Nam D L φ s ρ) (h : TypB (𝔐 := standard) D L B s t)
    {P : (rep fun x => ev φ B + x).Pat} {σ : Fin m → Fin ((rep fun x => ev φ B + x).size P)} (H : HasType (fun x => ev φ B + x) P σ (ω ^ κ) ρ) :
    LeaT (𝔐 := standard) D L B m t s ↔ ∃ c, (rep fun x => ev φ B + x).LeastCopy P (ω ^ κ : Ordinal.{0}) c ∧ ρ = c ∘ σ :=
  (sysB (ev φ B)).lea_core (add_strict _) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) hm (MainBenchMrp.Shift.least (.inl ⟨_, rfl⟩) _) n h (fun _ hs => typB_ex (𝔐 := standard) l hB hs) H

include l' R'

/-! ### Recovery -/

/-- **`KeepM` is the hypothesis of `rep_recover`** for S = ω·ξ. -/
theorem keepM_true {g : ℕ → ℕ} {f : Iio (ω ^ (ω + κ)) → Iio (ω ^ (ω + κ'))}
    (N : ∀ x (hx : x ∈ Pw (𝔐 := standard) (FD D) (FL L)), g x ∈ Pw (𝔐 := standard) (FD D') (FL L') ∧ ev (rks φ') (g x) = f (pt (sum_lin l) (sum_rk R) hx)) :
    KeepM (𝔐 := standard) D L D' L' g ↔ (rep fun x : Ordinal.{0} => ω * x).Carries (ω ^ (ω + κ) : Ordinal.{0}) (ω ^ (ω + κ') : Ordinal.{0}) f :=
  sysM.keep_core mul_strict (i := ⟨((D, L), (φ, κ)), l, R⟩) (j := ⟨((D', L'), (φ', κ')), l', R'⟩) N

/-- **Recovery on ℕ for ω·ξ**: g keeps all patterns iff it names an embedding of the level `rep (ω · ·)`. -/
theorem keepM_emb {g : ℕ → ℕ} : KeepM (𝔐 := standard) D L D' L' g ↔ ∃ f : Iio (ω ^ (ω + κ)) → Iio (ω ^ (ω + κ')),
    (∀ x (hx : x ∈ Pw (𝔐 := standard) (FD D) (FL L)), g x ∈ Pw (𝔐 := standard) (FD D') (FL L') ∧ ev (rks φ') (g x) = f (pt (sum_lin l) (sum_rk R) hx)) ∧
    (rep fun x : Ordinal.{0} => ω * x).Emb (ω ^ (ω + κ) : Ordinal.{0}) (ω ^ (ω + κ') : Ordinal.{0}) f := by
  constructor
  · intro K
    obtain ⟨f, N⟩ := sysM.keep_fun mul_strict (i := ⟨((D, L), (φ, κ)), l, R⟩) (j := ⟨((D', L'), (φ', κ')), l', R'⟩) K
    exact ⟨f, N, (MainBenchMrp.rep_recover mul_strict _ _ f).mp ((keepM_true l R l' R' N).mp K)⟩
  · rintro ⟨f, N, H⟩; exact (keepM_true l R l' R' N).mpr ((MainBenchMrp.rep_recover mul_strict _ _ f).mpr H)

/-- **`KeepB` is the hypothesis of `rep_recover`** for S = (β + ·), if B and B′ are the names of β in the two worlds. -/
theorem keepB_true {B B' : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hB' : B' ∈ Pw (𝔐 := standard) D' L') (β : ev φ' B' = ev φ B) {g : ℕ → ℕ} {f : Iio (ω ^ κ) → Iio (ω ^ κ')}
    (N : ∀ x (hx : x ∈ Pw (𝔐 := standard) D L), g x ∈ Pw (𝔐 := standard) D' L' ∧ ev φ' (g x) = f (pt l R hx)) :
    KeepB (𝔐 := standard) D L B D' L' B' g ↔ (rep fun x => ev φ B + x).Carries (ω ^ κ : Ordinal.{0}) (ω ^ κ' : Ordinal.{0}) f :=
  (sysB (ev φ B)).keep_core (add_strict _) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) (j := ⟨((D', L'), ((φ', κ'), B')), l', R', hB', β⟩) N

/-- **Recovery on ℕ for ξ ↦ β + ξ.** -/
theorem keepB_emb {B B' : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hB' : B' ∈ Pw (𝔐 := standard) D' L') (β : ev φ' B' = ev φ B) {g : ℕ → ℕ} : KeepB (𝔐 := standard) D L B D' L' B' g ↔ ∃ f : Iio (ω ^ κ) → Iio (ω ^ κ'),
    (∀ x (hx : x ∈ Pw (𝔐 := standard) D L), g x ∈ Pw (𝔐 := standard) D' L' ∧ ev φ' (g x) = f (pt l R hx)) ∧ (rep fun x => ev φ B + x).Emb (ω ^ κ : Ordinal.{0}) (ω ^ κ' : Ordinal.{0}) f := by
  constructor
  · intro K
    obtain ⟨f, N⟩ := (sysB (ev φ B)).keep_fun (add_strict _) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) (j := ⟨((D', L'), ((φ', κ'), B')), l', R', hB', β⟩) K
    exact ⟨f, N, (MainBenchMrp.rep_recover (add_strict _) _ _ f).mp ((keepB_true l R l' R' hB hB' β N).mp K)⟩
  · rintro ⟨f, N, H⟩; exact (keepB_true l R l' R' hB hB' β N).mpr ((MainBenchMrp.rep_recover (add_strict _) _ _ f).mpr H)

/-- **Types for ω·ξ**: the same number iff a common type of the level. -/
theorem typM_true {m s s' t t' : ℕ} {ρ : Fin m → Iio (ω ^ (ω + κ))} {ρ' : Fin m → Iio (ω ^ (ω + κ'))} (hm : 0 < m) (n : Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) s ρ) (n' : Nam (FD (𝔐 := standard) D') (FL (𝔐 := standard) L') (rks φ') s' ρ')
    (h : TypM (𝔐 := standard) D L s t) (h' : TypM (𝔐 := standard) D' L' s' t') :
    t = t' ↔ ∃ (P : (rep fun x : Ordinal.{0} => ω * x).Pat) (σ : Fin m → Fin ((rep fun x : Ordinal.{0} => ω * x).size P)), HasType (fun x => ω * x) P σ (ω ^ (ω + κ)) ρ ∧ HasType (fun x => ω * x) P σ (ω ^ (ω + κ')) ρ' :=
  sysM.type_core mul_strict (i := ⟨((D, L), (φ, κ)), l, R⟩) (j := ⟨((D', L'), (φ', κ')), l', R'⟩) hm n n' h h'

/-- **Types for ξ ↦ β + ξ.** -/
theorem typB_true {m s s' t t' B B' : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hB' : B' ∈ Pw (𝔐 := standard) D' L') (β : ev φ' B' = ev φ B) {ρ : Fin m → Iio (ω ^ κ)} {ρ' : Fin m → Iio (ω ^ κ')} (hm : 0 < m) (n : Nam D L φ s ρ) (n' : Nam D' L' φ' s' ρ')
    (h : TypB (𝔐 := standard) D L B s t) (h' : TypB (𝔐 := standard) D' L' B' s' t') :
    t = t' ↔ ∃ (P : (rep fun x => ev φ B + x).Pat) (σ : Fin m → Fin ((rep fun x => ev φ B + x).size P)), HasType (fun x => ev φ B + x) P σ (ω ^ κ) ρ ∧ HasType (fun x => ev φ B + x) P σ (ω ^ κ') ρ' :=
  (sysB (ev φ B)).type_core (add_strict _) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) (j := ⟨((D', L'), ((φ', κ'), B')), l', R', hB', β⟩) hm n n' h h'
end

/-! ### The hypothesis of `closed_parts` -/

/-- **ω·ξ: the properties of m points in the hypothesis of `closed_parts` are, on the worlds ω^(ω + κ) with κ countable, the sets Θ of types in `ResM`**, with the same minimal lists. -/
theorem partsM_true {m : ℕ} (hm : 0 < m) :
    (∀ Φ, Sys.InvS (fun x => ω * x) m Φ → ∃ Θ : Set ℕ, ∀ D L φ κ, Lin (𝔐 := standard) D L → Rk D L φ κ → ∀ s (ρ : Fin m → Iio (ω ^ (ω + κ))), Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) s ρ →
      (Φ (ω ^ (ω + κ)) ρ ↔ TypInM (𝔐 := standard) D L Θ s) ∧ (Minimal (Φ (ω ^ (ω + κ))) ρ ↔ MinPM (𝔐 := standard) D L m Θ s)) ∧
    ∀ Θ : Set ℕ, ∃ Φ, Sys.InvS (fun x => ω * x) m Φ ∧ ∀ D L φ κ, Lin (𝔐 := standard) D L → Rk D L φ κ → ∀ s (ρ : Fin m → Iio (ω ^ (ω + κ))), Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) s ρ →
      (Φ (ω ^ (ω + κ)) ρ ↔ TypInM (𝔐 := standard) D L Θ s) ∧ (Minimal (Φ (ω ^ (ω + κ))) ρ ↔ MinPM (𝔐 := standard) D L m Θ s) := by
  obtain ⟨a, b⟩ := sysM.parts_core mul_strict hm fun i _ hs => typM_ex (𝔐 := standard) i.2.1 hs
  exact ⟨fun Φ inv => by obtain ⟨Θ, h⟩ := a Φ inv; exact ⟨Θ, fun D L φ κ l R s ρ n => h ⟨((D, L), (φ, κ)), l, R⟩ s ρ n⟩,
    fun Θ => by obtain ⟨Φ, inv, h⟩ := b Θ; exact ⟨Φ, inv, fun D L φ κ l R s ρ n => h ⟨((D, L), (φ, κ)), l, R⟩ s ρ n⟩⟩

/-- **ξ ↦ β + ξ: the same for the sets Θ of types in `RebAt`**, on the worlds ω^κ with κ countable in which β has a name. -/
theorem partsB_true (β : Ordinal.{0}) {m : ℕ} (hm : 0 < m) :
    (∀ Φ, Sys.InvS (fun x => β + x) m Φ → ∃ Θ : Set ℕ, ∀ D L φ κ B, Lin (𝔐 := standard) D L → Rk D L φ κ → B ∈ Pw (𝔐 := standard) D L → ev φ B = β → ∀ s (ρ : Fin m → Iio (ω ^ κ)), Nam D L φ s ρ →
      (Φ (ω ^ κ) ρ ↔ TypInB (𝔐 := standard) D L B Θ s) ∧ (Minimal (Φ (ω ^ κ)) ρ ↔ MinB (𝔐 := standard) D L B m Θ s)) ∧
    ∀ Θ : Set ℕ, ∃ Φ, Sys.InvS (fun x => β + x) m Φ ∧ ∀ D L φ κ B, Lin (𝔐 := standard) D L → Rk D L φ κ → B ∈ Pw (𝔐 := standard) D L → ev φ B = β → ∀ s (ρ : Fin m → Iio (ω ^ κ)), Nam D L φ s ρ →
      (Φ (ω ^ κ) ρ ↔ TypInB (𝔐 := standard) D L B Θ s) ∧ (Minimal (Φ (ω ^ κ)) ρ ↔ MinB (𝔐 := standard) D L B m Θ s) := by
  obtain ⟨a, b⟩ := (sysB β).parts_core (add_strict β) hm fun i _ hs => typB_ex (𝔐 := standard) i.2.1 i.2.2.2.1 hs
  exact ⟨fun Φ inv => by obtain ⟨Θ, h⟩ := a Φ inv; exact ⟨Θ, fun D L φ κ B l R hB e s ρ n => h ⟨((D, L), ((φ, κ), B)), l, R, hB, e⟩ s ρ n⟩,
    fun Θ => by obtain ⟨Φ, inv, h⟩ := b Θ; exact ⟨Φ, inv, fun D L φ κ B l R hB e s ρ n => h ⟨((D, L), ((φ, κ), B)), l, R, hB, e⟩ s ρ n⟩⟩

end LogicUnity.CrossRepo.WeakBase.Omr

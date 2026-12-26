import LogicUnity.CrossRepo.RoadFoothillNest
import LogicUnity.CrossRepo.RoadFootRankNest

/-!
# F nested n times

`Fn n` is F, nested n times more: `Fn 0` is F, the system with one constructor of two arguments that compares the smaller one first, and
`Fn (n + 1)` the collapse of `Fn n`, read as a system (`nest`). So a collapse of `Fn n` has n + 1 levels. `Lev`: a collapse of `Fn (n + 1)`
over X, taken apart: the bottom level E and a collapse of `Fn n` over E.
-/

namespace LogicUnity.FoothillSystems
open Set

/-- A system that keeps well-orders. -/
structure WSys where
  T : Type
  ar : T → ℕ
  D : Sys ar
  wf : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y
/-- Its collapse as a system. -/
def WSys.next (G : WSys) : WSys := ⟨NT G.D G.wf, nar G.D G.wf, nest G.D G.wf, fun Y _ _ => nest_wf G.D G.wf Y⟩
/-- **F nested n times more.** -/
def Fn : ℕ → WSys
  | 0 => ⟨Unit, First.ar, First.D, CrossRepo.RoadFootRankNest.first_wf⟩
  | n + 1 => (Fn n).next

/-- The bottom level of a nested collapse. -/
structure Lev {G : WSys} {X E : Type} [LinearOrder X] [LinearOrder E] (K : Col G.next.D X E) (E' : Type) [LinearOrder E'] where
  C : Col G.D E E'
  th : E' → E
  pt_th : ∀ x q, K.at' x < th q
  arg : ∀ q e, C.Par e q → e < th q
  th_lt : ∀ q q', q < q' → (∀ e, C.Par e q → e < th q') → th q < th q'
  gen : ∀ S : Set E, (∀ x, K.at' x ∈ S) → (∀ q, (∀ e, C.Par e q → e ∈ S) → th q ∈ S) → ∀ e, e ∈ S
  par : ∀ x q, K.Par x (th q) ↔ ∃ e, C.Par e q ∧ K.Par x e

theorem Col.par_at {T : Type} {ar : T → ℕ} {D : Sys ar} {X E : Type} [LinearOrder X] [LinearOrder E] (C : Col D X E) {x y} :
    C.Par y (C.at' x) ↔ y = x := by
  constructor
  · intro k
    generalize q : C.at' x = b at k
    cases k with
    | pt => exact (C.at_lt.injective q).symm
    | th p i k => exact absurd q C.at_ne
  · rintro rfl; exact .pt
theorem Col.par_th {T : Type} {ar : T → ℕ} {D : Sys ar} {X E : Type} [LinearOrder X] [LinearOrder E] (C : Col D X E) {p y} :
    C.Par y (C.th p) ↔ ∃ i, C.Par y (p.v i) := by
  constructor
  · intro k
    generalize q : C.th p = b at k
    cases k with
    | pt => exact absurd q.symm C.at_ne
    | th p' i k => cases C.th_inj q; exact ⟨i, k⟩
  · rintro ⟨i, h⟩; exact .th p i h

theorem ex_lev {G : WSys} {X E : Type} [LinearOrder X] [LinearOrder E] [WellFoundedLT E] (K : Col G.next.D X E) :
    ∃ (E' : Type) (_ : LinearOrder E') (_ : WellFoundedLT E'), Nonempty (Lev K E') := by
  obtain ⟨T, ar, D, hD⟩ := G
  obtain ⟨E₁, _, ⟨C⟩⟩ := exists_col D hD E
  haveI := C.wf hD
  have ex : ∀ q : E₁, ∃ p : Tm (nar D hD) E, Is C p.t p.v q ∧ ∀ e, C.Par e q ↔ e ∈ range p.v := fun q => by
    obtain ⟨N, f, hf, hr⟩ := fin_cover {e | C.Par e q} (C.par_fin q)
    obtain ⟨e, he⟩ := (fc D hD N).pull C hf q fun y hy => by rw [hr]; exact hy
    refine ⟨⟨⟨N, e, fun i => ?_⟩, f, hf⟩, he, fun e => by change _ ↔ e ∈ range f; rw [hr]; rfl⟩
    have : C.Par (f i) q := by have : f i ∈ range f := ⟨i, rfl⟩; rw [hr] at this; exact this
    obtain ⟨j, h1, h2⟩ := he.par this
    exact hf.injective h2 ▸ h1
  choose g hg gr using ex
  refine ⟨E₁, inferInstance, inferInstance, ⟨{
    C := C
    th := fun q => K.th (g q)
    pt_th := fun x q => K.at_th x _
    arg := fun q e h => by obtain ⟨i, rfl⟩ := (gr q e).1 h; exact K.arg _ i
    th_lt := fun q q' l h => K.th_lt _ _ ((nlt_iff C (g q).sm (g q').sm (pat_self D hD _ _) (hg q) (hg q')).2 l) fun i => h _ ((gr q _).2 ⟨i, rfl⟩)
    gen := fun S h1 h2 => K.gen S h1 fun p hp => ?_
    par := fun x q => K.par_th.trans ⟨fun ⟨i, h⟩ => ⟨_, (gr q _).2 ⟨i, rfl⟩, h⟩, fun ⟨e, h, h'⟩ => by
      obtain ⟨i, rfl⟩ := (gr q e).1 h; exact ⟨i, h'⟩⟩ }⟩⟩
  obtain ⟨q, hq⟩ := ex_is C p.t p.sm
  obtain rfl : g q = p := is_inj C (g q).sm p.sm (pat_self D hD _ _) (hg q) hq
  exact h2 q fun e he => by obtain ⟨i, rfl⟩ := (gr q e).1 he; exact hp i

/-- Collapses of `Fn n` exist over every well-order. -/
theorem ex_fn (n : ℕ) (X : Type) [LinearOrder X] [WellFoundedLT X] : ∃ (E : Type) (_ : LinearOrder E) (_ : WellFoundedLT E), Nonempty (Col (Fn n).D X E) := by
  obtain ⟨E, _, ⟨K⟩⟩ := exists_col (Fn n).D (Fn n).wf X
  exact ⟨E, inferInstance, K.wf (Fn n).wf, ⟨K⟩⟩
end LogicUnity.FoothillSystems

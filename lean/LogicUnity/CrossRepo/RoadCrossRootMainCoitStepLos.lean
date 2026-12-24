import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitWf

/-!
# Łoś's theorem for bounded formulas, and the maps between the iterates

`siterS hE H I`: the iterate along I as a structure (M_I, E, P). `los`: **a bounded formula holds in M_I of the classes of F₁, …, Fₙ iff
it holds of F₁(s), …, Fₙ(s) for almost all s.**

`SIter.map hσ : M_I → M_J` for a strictly increasing σ : I → J. `map_sat`: it keeps the truth of all bounded formulas, in both directions;
so it keeps membership, equality, inclusion and the predicate. `map_id`, `map_comp`. `SIter.pt i`: the class of the coordinate i, the point
κ_i. `SIter.cst x`: the class of a constant function. `cst_bijective`: along the empty order the iterate is (L_δ[V], ∈, V) (proof from audit 27).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **The iterate along I as a structure.** -/
def siterS (I : Type u) [LinearOrder I] : Str.{u+1} := ⟨SIter hE H I, SIter.mem hE H I, SIter.big hE H I⟩

variable (A V) in
/-- The structure (L_δ[V], ∈, V). -/
def levS : Str.{u+1} := ⟨Lev V (typeLT A), fun x y => x.1 ∈ y.1, fun x => x.1 ∈ V⟩

section Los
variable {I : Type u} [LinearOrder I]

/-- The class of a function. -/
def SIter.cl (F : SName c V I) : SIter hE H I := Quotient.mk (sset hE H I) F

theorem cl_eq {F F' : SName c V I} : SIter.cl hE H F = SIter.cl hE H F' ↔ Lg hE H I {s | F.1 s = F'.1 s} :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem exists_cl (p : SIter hE H I) : ∃ F, SIter.cl hE H F = p := Quotient.exists_rep p

/-- The sets given by bounded formulas are decided. -/
theorem fm_tame {n : ℕ} (φ : Fm n) (F : Fin n → SName c V I) :
    (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).Tame {s : I → Iio c | φ.Sat (ZV V) fun i => (F i).1 s} :=
  srel_tame ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 (fun i => (F i).1) (fun i => (F i).2) (Q := φ.Sat (ZV V)) fun b => φ.dl b

theorem lg_not {n : ℕ} (φ : Fm n) (F : Fin n → SName c V I) :
    Lg hE H I {s | ¬ φ.Sat (ZV V) fun i => (F i).1 s} ↔ ¬ Lg hE H I {s | φ.Sat (ZV V) fun i => (F i).1 s} :=
  (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_compl (fm_tame hE H φ F)

include hE H in
/-- **Choice of functions.** -/
theorem exists_sname {n : ℕ} (φ : Fm (n+1)) (F : Fin n → SName c V I) (j : Fin n) : ∃ G : SName c V I,
    ∀ s, (∃ y ∈ (F j).1 s, φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u})) →
      G.1 s ∈ (F j).1 s ∧ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u}) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  obtain ⟨k, a, f, hf, e⟩ := sname_common hV hE m (fun i => (F i).1) fun i => (F i).2
  obtain ⟨d, hd⟩ := (hf j).bounded hV hE
  obtain ⟨G, hG, kG⟩ := sfun_skolem hV hE m hf d (R := fun S x => S.E (x (Fin.last n)) (x j.castSucc) ∧ φ.Sat S x)
    (Bd.and (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ⟨φ, fun _ _ => Iff.rfl⟩)
  refine ⟨⟨fun s => G (s ∘ a), k, G, a, hG, rfl⟩, fun s ⟨y, hy, h⟩ => ?_⟩
  have e' : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  have ej : (F j).1 s = f j (s ∘ a) := congrFun (e j) s
  rw [e'] at h ⊢
  rw [ej] at hy ⊢
  have := kG (s ∘ a) ⟨y, lev_transitive (V := V) (place d) _ (hd _) _ hy, by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact ⟨hy, h⟩⟩
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at this
  exact this

/-- **Łoś's theorem for bounded formulas.** -/
theorem los {n : ℕ} (φ : Fm n) (F : Fin n → SName c V I) :
    φ.Sat (siterS hE H I) (fun i => SIter.cl hE H (F i)) ↔ Lg hE H I {s | φ.Sat (ZV V) fun i => (F i).1 s} := by
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  induction φ with
  | bot => exact ⟨False.elim, fun h => by obtain ⟨s, hs⟩ := M.ae_ne h; exact hs⟩
  | mem i j => exact Iff.rfl
  | eq i j => exact cl_eq hE H
  | big i => exact Iff.rfl
  | imp φ ψ h h' =>
    refine (imp_congr (h F) (h' F)).trans ⟨fun k => ?_, fun k l => AE.mono (AE.inter k l) fun s hs => hs.1 hs.2⟩
    by_cases l : Lg hE H I {s | φ.Sat (ZV V) fun i => (F i).1 s}
    · exact AE.mono (k l) fun s hs _ => hs
    · exact AE.mono ((lg_not hE H φ F).mpr l) fun s hs l => absurd l hs
  | @all n j φ h =>
    have sn (G : SName c V I) : (Fin.snoc (fun i => SIter.cl hE H (F i)) (SIter.cl hE H G) : Fin (n+1) → SIter hE H I) =
        fun i => SIter.cl hE H ((Fin.snoc F G : Fin (n+1) → SName c V I) i) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have sv (G : SName c V I) (s : I → Iio c) : (fun i => ((Fin.snoc F G : Fin (n+1) → SName c V I) i).1 s) =
        (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have step (G : SName c V I) : φ.Sat (siterS hE H I) (Fin.snoc (fun i => SIter.cl hE H (F i)) (SIter.cl hE H G) : Fin (n+1) → SIter hE H I) ↔
        Lg hE H I {s | φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} := by
      have := h (Fin.snoc F G : Fin (n+1) → SName c V I)
      simp only [sv] at this
      rw [sn]; exact this
    constructor
    · intro k
      by_contra l
      have l := (lg_not hE H (.all j φ) F).mpr l
      obtain ⟨G, hG⟩ := exists_sname hE H (.imp φ .bot) F j
      have l2 : Lg hE H I {s | G.1 s ∈ (F j).1 s ∧ ¬ φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) (G.1 s) : Fin (n+1) → ZFSet.{u})} :=
        AE.mono l fun s hs => hG s (by
          have hs : ¬ ∀ y, y ∈ (F j).1 s → φ.Sat (ZV V) (Fin.snoc (fun i => (F i).1 s) y : Fin (n+1) → ZFSet.{u}) := hs
          push Not at hs
          exact hs)
      have k1 := (step G).mp (k (SIter.cl hE H G) (AE.mono l2 fun s hs => hs.1))
      obtain ⟨s, hs⟩ := M.ae_ne (AE.inter k1 l2)
      exact hs.2.2 hs.1
    · intro k y hy
      obtain ⟨G, rfl⟩ := exists_cl hE H y
      exact (step G).mpr (AE.mono (AE.inter k (show Lg hE H I {s | G.1 s ∈ (F j).1 s} from hy)) fun s hs => hs.1 _ hs.2)

/-- The same for a relation given by a bounded formula. -/
theorem los_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (F : Fin n → SName c V I) :
    Q (siterS hE H I) (fun i => SIter.cl hE H (F i)) ↔ Lg hE H I {s | Q (ZV V) fun i => (F i).1 s} := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, los]
  simp only [e]

end Los

/-! ### Maps -/

section Maps
variable {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- The function F of the coordinates σ(i). -/
def sname (σ : I → J) (F : SName c V I) : SName c V J :=
  ⟨fun s => F.1 (s ∘ σ), by obtain ⟨n, f, a, hf, e⟩ := F.2; exact ⟨n, f, σ ∘ a, hf, by rw [e]; rfl⟩⟩

variable {σ : I → J} (hσ : StrictMono σ)

/-- **The map M_I → M_J.** -/
def SIter.map : SIter hE H I → SIter hE H J := Quotient.lift (fun F => SIter.cl hE H (sname σ F)) fun _ _ e =>
  (cl_eq hE H).mpr ((inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_map hσ e)

theorem map_cl (F : SName c V I) : SIter.map hE H hσ (SIter.cl hE H F) = SIter.cl hE H (sname σ F) := rfl

/-- **The maps keep the truth of bounded formulas**, in both directions. -/
theorem map_sat {n : ℕ} (φ : Fm n) (x : Fin n → SIter hE H I) :
    φ.Sat (siterS hE H J) (fun i => SIter.map hE H hσ (x i)) ↔ φ.Sat (siterS hE H I) x := by
  choose F hF using fun i => exists_cl hE H (x i)
  obtain rfl : (fun i => SIter.cl hE H (F i)) = x := funext hF
  exact (los hE H φ fun i => sname σ (F i)).trans
    (((inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_map_iff hσ (fm_tame hE H φ F)).trans (los hE H φ F).symm)

theorem map_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → SIter hE H I) :
    Q (siterS hE H J) (fun i => SIter.map hE H hσ (x i)) ↔ Q (siterS hE H I) x := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, map_sat, ← e]

theorem map_mem (x y : SIter hE H I) : SIter.mem hE H J (SIter.map hE H hσ x) (SIter.map hE H hσ y) ↔ SIter.mem hE H I x y :=
  (map_sat hE H hσ (.mem 0 1 : Fm 2) ![x, y])
theorem map_big (x : SIter hE H I) : SIter.big hE H J (SIter.map hE H hσ x) ↔ SIter.big hE H I x :=
  (map_sat hE H hσ (.big 0 : Fm 1) ![x])
theorem map_inj : Function.Injective (SIter.map hE H hσ) := fun x y e => (map_sat hE H hσ (.eq 0 1 : Fm 2) ![x, y]).mp e
/-- Inclusion, said inside the structures. -/
theorem map_sub (x y : SIter hE H I) : (∀ z, SIter.mem hE H J z (SIter.map hE H hσ x) → SIter.mem hE H J z (SIter.map hE H hσ y)) ↔
    ∀ z, SIter.mem hE H I z x → SIter.mem hE H I z y :=
  map_bd hE H hσ (Q := fun S x => ∀ z, S.E z (x 0) → S.E z (x 1)) (Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)) ![x, y]

theorem map_id (x : SIter hE H I) : SIter.map hE H (strictMono_id : StrictMono (id : I → I)) x = x := by
  obtain ⟨F, rfl⟩ := exists_cl hE H x; rfl
theorem map_comp {τ : J → K} (hτ : StrictMono τ) (x : SIter hE H I) :
    SIter.map hE H hτ (SIter.map hE H hσ x) = SIter.map hE H (hτ.comp hσ) x := by
  obtain ⟨F, rfl⟩ := exists_cl hE H x; rfl

/-- **The point κ_i**: the class of the coordinate i. -/
noncomputable def SIter.pt (i : I) : SIter hE H I := SIter.cl hE H ⟨fun s => (place (s i).1).toZFSet, 1, _, fun _ => i,
  sfun_coord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0, rfl⟩

/-- The class of a constant function. -/
def SIter.cst (I : Type u) [LinearOrder I] (x : Lev V (typeLT A)) : SIter hE H I :=
  SIter.cl hE H ⟨fun _ => x.1, 0, fun _ => x.1, Fin.elim0, sfun_const₀ hE x.2, rfl⟩

/-- The image of κ. -/
noncomputable def SIter.kap (I : Type u) [LinearOrder I] : SIter hE H I := SIter.cst hE H I ⟨(place c).toZFSet, lev_kap (c := c) hE⟩

theorem map_pt (i : I) : SIter.map hE H hσ (SIter.pt hE H i) = SIter.pt hE H (σ i) := rfl
theorem map_cst (x : Lev V (typeLT A)) : SIter.map hE H hσ (SIter.cst hE H I x) = SIter.cst hE H J x := rfl
theorem map_kap : SIter.map hE H hσ (SIter.kap hE H I) = SIter.kap hE H J := rfl

variable (I) in
theorem lg_const (P : Prop) : Lg hE H I {_s | P} ↔ P :=
  ⟨fun h => by obtain ⟨s, hs⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne h; exact hs, fun h => ae_of_forall _ fun _ => h⟩

/-- κ_i is an element of the image of κ. -/
theorem pt_kap (i : I) : SIter.mem hE H I (SIter.pt hE H i) (SIter.kap hE H I) := by
  change Lg hE H I {s | (place (s i).1).toZFSet ∈ (place c).toZFSet}
  exact ae_of_forall _ fun s => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (s i).2)

/-- **The points increase.** -/
theorem pt_lt {i j : I} (h : i < j) : SIter.mem hE H I (SIter.pt hE H i) (SIter.pt hE H j) := by
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  refine AE.mono (M.ae_snoc (a := fun _ : Fin 1 => i) (i := j) (fun _ => h) (fun t => Ioi (t 0)) (ae_of_forall _ fun s => M.tail _)) fun s hs => ?_
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hs)

/-- **Bounded formulas about constants**: x ↦ class of the constant x keeps their truth. -/
theorem cst_sat {n : ℕ} (φ : Fm n) (x : Fin n → Lev V (typeLT A)) :
    φ.Sat (siterS hE H I) (fun i => SIter.cst hE H I (x i)) ↔ φ.Sat (ZV V) fun i => (x i).1 :=
  (los hE H φ _).trans (lg_const hE H I (φ.Sat (ZV V) fun i => (x i).1))

/-- **Along the empty order the iterate is (L_δ[V], ∈, V).** -/
theorem cst_bijective (I : Type u) [LinearOrder I] [IsEmpty I] : Function.Bijective (SIter.cst hE H I) := by
  constructor
  · intro x y e
    exact Subtype.ext ((lg_const hE H I (x.1 = y.1)).mp ((cl_eq hE H).mp e))
  · intro p
    obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl hE H p
    have hn : n = 0 := by
      by_contra h; exact isEmptyElim (a ⟨0, Nat.pos_of_ne_zero h⟩)
    subst hn
    refine ⟨⟨f Fin.elim0, hf.into _⟩, (cl_eq hE H).mpr (ae_of_forall _ fun s => ?_)⟩
    exact congrArg f (Subsingleton.elim _ _)

theorem cst_mem (x y : Lev V (typeLT A)) : SIter.mem hE H I (SIter.cst hE H I x) (SIter.cst hE H I y) ↔ x.1 ∈ y.1 := lg_const hE H I (x.1 ∈ y.1)
theorem cst_big (x : Lev V (typeLT A)) : SIter.big hE H I (SIter.cst hE H I x) ↔ x.1 ∈ V := lg_const hE H I (x.1 ∈ V)

end Maps
end LogicUnity.CrossRepo.MainCoitPart

import LogicUnity.CrossRepo.RealizeQiUniversality

/-!
# Simultaneous least critical-point charts of named tapes

Minimality ranges over all choices of a pointed model of Laver's
laws on ℕ, with the same expressions. A tape may admit other choices
of expressions. We do not minimize over that additional freedom here.
-/

namespace LogicUnity.CrossRepo.RealizeQiLeast

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppDyadicCritical AppRibbonCopy
open RawBLPWellFormed RawCallOrder RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open CompletionLos ReflectionCertificates TriplesMeasureSeeds

variable (H : Leveled)

def numbers (D : Deck) (i : ℕ) := index H (D.1 i)

def image (w : Code) (n : ℕ) := index H (.app w (numeral n))

theorem attained (D : Deck) :
    (RealizeQiTrace.interpret (ops H) (root H) D).1 = numbers H D :=
  funext fun i => computes_initial H (D.1 i)

theorem initial_gamma (n : ℕ) : gamma (initial H) (root H) n = n := by
  have e := computes_initial H (numeral n)
  rw [index_numeral,numeral,build,eval_pure] at e
  exact e

theorem image_eq (a : Code) (n : ℕ) : (initial H).act (build H a) n = image H a n := by
  have l : Laver (initial H) (ops H) := laver _
  have e := RealizeQiUniversality.action H (root H) l a n
  rw [initial_gamma,initial_gamma] at e
  exact e

theorem image_mono (a : Code) : StrictMono (image H a) := by
  rw [← show (initial H).act (build H a) = image H a from funext (image_eq H a)]
  exact (initial H).act_strictMono _

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)

include L in
theorem factors (D : Deck) :
    (RealizeQiTrace.interpret C j D).1 = gamma E j ∘ numbers H D :=
  funext fun i => critical H j L (D.1 i)

theorem words (D : Deck) :
    (RealizeQiTrace.interpret C j D).2 =
      ((RealizeQiTrace.interpret (ops H) (root H) D).2).map (realize H j L) := by
  simp only [RealizeQiTrace.interpret,List.map_map]
  exact List.map_congr_left fun w _ => (eval_realize H j L w).symm

theorem least {A : EmbeddingAlgebra ℕ} {B : ComposeLaws A} (a : A.A) (l : Laver A B) (D : Deck) :
    numbers H D ≤ (RealizeQiTrace.interpret B a D).1 := by
  rw [factors H a l]
  exact fun i => (strict A a).le_apply

def Possible (D : Deck) (θ : ℕ → ℕ) :=
  ∃ (A : EmbeddingAlgebra.{0,0} ℕ) (B : ComposeLaws A) (a : A.A), Laver A B ∧
    (RealizeQiTrace.interpret B a D).1 = θ

theorem isLeast (D : Deck) : IsLeast {θ | Possible D θ} (numbers H D) := by
  refine ⟨⟨initial H,ops H,root H,laver _,attained H D⟩,?_⟩
  rintro _ ⟨A,B,a,l,rfl⟩
  exact least H a l D

private theorem expand (B : ComposeLaws E) (j₀ : E.A) (P : Pat) (D : Deck) :
    Realized B j₀ P D ↔ Valid P ∧ StrictMono (RealizeQiTrace.interpret B j₀ D).1 ∧
      AppMixedSuffix.Rows E (RealizeQiTrace.interpret B j₀ D).1 P (RealizeQiTrace.interpret B j₀ D).2 :=
  ⟨fun h => ⟨h.valid,h.mono,h.rows⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

include L in
theorem realized (P : Pat) (D : Deck) :
    Realized C j P D ↔ Realized (ops H) (root H) P D := by
  have t := factors H j L D
  have s := attained H D
  have q := words H j L D
  have a (w : (initial H).A) : E.crit (realize H j L w) = gamma E j ((initial H).crit w) :=
    crit_realize H j L w
  have b (w : (initial H).A) (n : ℕ) :
      E.act (realize H j L w) (gamma E j n) = gamma E j ((initial H).act w n) :=
    act_realize H j L w n
  have r (xs : List ℕ) (w : (initial H).A) (k : ℕ) :
      RowActs E (realize H j L w) (xs.map (gamma E j ∘ numbers H D)) k ↔
        RowActs (initial H) w (xs.map (numbers H D)) k := by
    simp only [RowActs,List.length_map,List.getElem_map,Function.comp_apply,a,b,
      (strict E j).injective.eq_iff]
  have rows (T : Pat) (ws : List (initial H).A) :
      AppMixedSuffix.Rows E (gamma E j ∘ numbers H D) T (ws.map (realize H j L)) ↔
      AppMixedSuffix.Rows (initial H) (numbers H D) T ws := by
    induction T generalizing ws with
    | nil => cases ws <;> simp [AppMixedSuffix.Rows]
    | cons x ts ih =>
      cases ws with
      | nil => simp [AppMixedSuffix.Rows]
      | cons w ws =>
        unfold AppMixedSuffix.Rows at ih ⊢
        rw [List.map_cons,List.forall₂_cons,List.forall₂_cons,r,ih]
  have m : StrictMono (gamma E j ∘ numbers H D) ↔ StrictMono (numbers H D) :=
    ⟨fun h _ _ l => (strict E j).lt_iff_lt.mp (h l),fun h => (strict E j).comp h⟩
  rw [expand,expand,t,q,m,rows,← s]

variable {P Q : Pat} {ms : List ℕ}

theorem walk_least (v : Valid P) (u : walk rawStep P ms = some Q) :
    let D := trace P (source P) ms
    Realized (ops H) (root H) Q D ∧ StrictMono (numbers H D) ∧
      IsLeast {θ | Possible D θ} (numbers H D) := by
  have h := walk_all (ops H) (root H) v u
  exact ⟨h,attained H _ ▸ h.mono,isLeast H _⟩

theorem walk_envelope (v : Valid P) (u : walk rawStep P ms = some Q) :
    Realized (composition E) (single E j) Q (trace P (source P) ms) :=
  walk_all _ _ v u

theorem walk_top (v : Valid P) (u : walk rawStep P ms = some Q) (b : ℕ) (l : ∀ m ∈ ms, m ≤ b) :
    numbers H (trace P (line P b) ms) (Q.length+1) ≤ numbers H (line P b) (P.length+1) := by
  have h := (walk_bounded (ops H) (root H) v u b l).2
  rwa [top,top,attained,attained] at h

end LogicUnity.CrossRepo.RealizeQiLeast

#print axioms LogicUnity.CrossRepo.RealizeQiLeast.isLeast
#print axioms LogicUnity.CrossRepo.RealizeQiLeast.realized
#print axioms LogicUnity.CrossRepo.RealizeQiLeast.walk_least
#print axioms LogicUnity.CrossRepo.RealizeQiLeast.walk_envelope
#print axioms LogicUnity.CrossRepo.RealizeQiLeast.walk_top

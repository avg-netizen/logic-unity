import LogicUnity.CrossRepo.JointPinsWellorderPieceObject
import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Elementary witness bounds at every critical level
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀
local notation "pin" => Limit.axis («D»:=LS) gen₀
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}
variable {r r' a₀ y₀ : Space o} {j : ℕ}
local notation "Self₁" => Self ho
local notation "J" => fun i => Subtype.val (Subtype.val (D i))
local notation "M₀" => Direct.system z X
open CardinalGap.Ground.Segment.Rank
open scoped Classical
variable {σ τ : ℕ → ℕ}
local notation "embedBy" => fun {f : ℕ → ℕ} (h : StrictMono f) => OrderEmbedding.ofStrictMono f h
local notation "seq₀" => Direct.place z
local notation "mem₀" => Stage z ℕ
variable {F₀ : Finset ℕ}
variable {I : Type}
local notation "test₀" => membership.BoundedFormula Empty
local notation "pt" => Direct.point z

theorem transfer_test (e : M ↪ₑ[membership] N) (φ : test₀ n) (x : Fin n → M) :
    φ.Realize default (e ∘ x) ↔ φ.Realize default x := by
  have t := e.map_boundedFormula φ (default : Empty → M) x
  rwa [Unique.eq_default (e ∘ (default : Empty → M))] at t

theorem exists_test (e : M ↪ₑ[membership] N) (φ : test₀ (n+1)) (x : Fin n → M) :
    (∃ a, φ.Realize default (Fin.snoc (e ∘ x) a : Fin (n+1) → N)) ↔
    (∃ a, φ.Realize default (Fin.snoc x a : Fin (n+1) → M)) := by
  simpa only [BoundedFormula.realize_ex] using transfer_test e φ.ex x

theorem speaks (φ : test₀ (n+1)) (p : Fin n → I) (d : I) :
    Form (o:=o) («J»:=Unit) (fun v _ => ∃ y, objMem y (v d) ∧
      φ.Realize default (Fin.snoc (v ∘ p) y : Fin (n+1) → Space o)) := by
  apply Form.exObj
  refine Form.conj (Form.member (Sum.inr () : I ⊕ Unit) (.inl d)) ?_
  let q : Fin (n+1) → I ⊕ Unit := Fin.snoc (Sum.inl ∘ p) (.inr ())
  apply (Form.boundedFormula φ (Empty.elim : Empty → I ⊕ Unit) q).congr
  intro v _
  rw [Unique.eq_default (v ∘ (Empty.elim : Empty → I ⊕ Unit))]
  unfold q
  rw [Fin.comp_snoc]
  rfl

theorem witness_transfer (g : Self₁) (φ : test₀ (n+1)) (x : Fin n → Space o) (c : Space o) :
    (∃ y, objMem y c ∧ φ.Realize default (Fin.snoc x y : Fin (n+1) → Space o)) ↔
    (∃ y, objMem y (g.val.val c) ∧
      φ.Realize default (Fin.snoc (g.val.val ∘ x) y : Fin (n+1) → Space o)) :=
  Strong.form g.prop (speaks φ (Sum.inl : Fin n → Fin n ⊕ Unit) (.inr ()))
    (Sum.elim x (fun _ => c))

theorem fixes_small (k : ℕ) (l : ht a₀ < κ k) : (J) k a₀ = a₀ := by
  apply Strong.below_obj (a:=(D k).val) (D k).prop
  change objMem a₀ (V ((A).crit (D k)))
  rw [crit_uWord]
  exact ht_lt.mp l

theorem witness_low (φ : test₀ (n+1)) (x : Fin n → Space o) (u : ∀ i, ht (x i) < κ k)
    (p : ∃ y, φ.Realize default (Fin.snoc x y : Fin (n+1) → Space o)) :
    ∃ y, ht y < κ k ∧ φ.Realize default (Fin.snoc x y : Fin (n+1) → Space o) := by
  let S (m : ℕ) := ∃ y, ht y < κ m ∧ φ.Realize default (Fin.snoc x y : Fin (n+1) → Space o)
  have down (m) (l : k ≤ m) : S (m+1) → S m := by
    have t := witness_transfer (D k) φ x (V (κ m))
    have d : (D k).val.val ∘ x = x := funext fun i => fixes_small z k (u i)
    have q : (D k).val.val (V (κ m)) = V (κ (m+1)) := by
      rw [← show V ((A).act (D k) (κ m)) = (D k).val.val (V (κ m)) from jump_point z k (κ m)]
      rw [orbit_shift,if_neg l.not_gt]
    rw [d,q] at t
    rintro ⟨a,b,v⟩
    obtain ⟨y,m,q⟩ := t.mpr ⟨a,ht_lt.mp b,v⟩
    exact ⟨y,ht_lt.mpr m,q⟩
  obtain ⟨a,v⟩ := p
  obtain ⟨m,t⟩ := orbit_cofinal z (ht a)
  have f (j) : S (k+j) → S k := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun h => ih (down _ (Nat.le_add_right ..) h)
  exact f m ⟨a,t.trans_le ((kappa_strictMono A z).monotone (Nat.le_add_left ..)),v⟩

#print axioms transfer_test
#print axioms exists_test
#print axioms speaks
#print axioms witness_transfer
#print axioms fixes_small
#print axioms witness_low

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

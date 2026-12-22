import LogicUnity.CrossRepo.JointPinsWellorderPieceDivide

/-!
# Every external mover has infinitely many essential positions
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
variable {W₀ : Type} [LinearOrder W₀]
local notation "Ω₀" => FirstUncountable
local notation "B" => movers z
local notation "mv" => motions («B»:=universeAlgebra ho) z
local notation "C" => universeComp ho
local notation "ap" => EmbeddingAlgebra.app (universeAlgebra ho)
local notation "ac" => EmbeddingAlgebra.act (universeAlgebra ho)
local notation "ev" => fun a : Self ho => Subtype.val (Subtype.val a)
variable {g v u' : Self ho}
local notation "sh" => Reindex.arrow z
local notation "imageAt" => Reindex.elementary z
local notation "gr" => fun (v : Self ho) (n : ℕ) => graphAt (Subtype.val v) (κ n)
local notation "K" => kappa (universeAlgebra ho)

/-- Essential positions of an external mover under the omission action. -/
def spectrum (v : Self₁) : Set ℕ := {i | (ap) (D i) v ≠ (ap) (D (i+1)) v}

theorem spectrum_iff (v : Self₁) (i : ℕ) :
    i ∈ spectrum z v ↔ v ∉ Set.range ((ap) (D i)) := by
  change (ap) (D i) v ≠ (ap) (D (i+1)) v ↔ _
  rw [← Products.Abstract.jj z (le_refl i),ne_eq,divides_iff]
  refine not_congr ⟨ExistsUnique.exists,?_⟩
  rintro ⟨a,e⟩
  exact ⟨a,e,fun b t => left_cancel _ (t.trans e.symm)⟩

theorem orbit_image (u v : Self₁) (n : ℕ) :
    K ((ap) u v) n = (ac) u (K v n) := by
  induction n with
  | zero => exact (A).crit_app u v
  | succ n ih => rw [kappa,ih,(A).act_app]; rfl

theorem spectrum_orbit (v : Self₁) (n : ℕ) :
    ∀ i ∈ sites z (K v n), i ∈ spectrum z v := by
  intro i t e
  change (ap) (D i) v = (ap) (D (i+1)) v at e
  rw [site_test] at t
  apply t
  apply (demand_eq_zero z _ _).mpr
  exact (orbit_image (D i) v n).symm.trans
    ((congrArg (fun a => K a n) e).trans (orbit_image (D (i+1)) v n))

theorem top_site (l : κ i ≤ a) (r : a < κ (i+1)) : i ∈ sites z a := by
  rw [site_test]
  intro e
  have t := (demand_eq_zero z _ _).mp e
  have g : κ (i+1) ≤ (U) i a := by
    have p := (A).act_strictMono (D i) |>.monotone l
    rw [orbit_shift,if_neg (lt_irrefl i)] at p
    exact p
  have b : (U) (i+1) a = a := (A).crit_fix _ _ (by rw [crit_uWord];exact r)
  exact r.not_ge ((t.trans b) ▸ g)

theorem high_site (l : κ k ≤ a) : ∃ i ≥ k, i ∈ sites z a := by
  let h := orbit_cofinal z a
  have t := Nat.find_spec h
  have r : k < Nat.find h := (kappa_strictMono A z).lt_iff_lt.mp (l.trans_lt t)
  refine ⟨Nat.find h - 1,by omega,top_site z (not_lt.mp (Nat.find_min h (by omega))) ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]

theorem spectrum_unbounded (v : Self₁) (k : ℕ) : ∃ i ≥ k, i ∈ spectrum z v := by
  obtain ⟨n,l⟩ := orbit_cofinal v (κ k)
  obtain ⟨i,b,t⟩ := high_site z l.le
  exact ⟨i,b,spectrum_orbit z v n i t⟩

theorem spectrum_infinite (v : Self₁) : (spectrum z v).Infinite := by
  intro h
  obtain ⟨k,b⟩ := h.bddAbove
  obtain ⟨i,l,m⟩ := spectrum_unbounded z v (k+1)
  exact l.not_gt (Nat.lt_succ_of_le (b m))

theorem spectrum_shift (n : ℕ) : spectrum z (D n) = Set.Ici n := by
  ext i
  constructor
  · intro h
    by_contra t
    have u : i+1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge (show ¬n ≤ i from t))
    exact h ((Products.Abstract.jj z (Nat.le_of_succ_le u)).trans
      (Products.Abstract.jj z u).symm)
  intro h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i from h)
  apply spectrum_orbit z _ j
  rw [orbit_shifted]
  exact top_site z le_rfl (kappa_lt_succ A z _)

#print axioms spectrum_iff
#print axioms orbit_image
#print axioms spectrum_orbit
#print axioms top_site
#print axioms high_site
#print axioms spectrum_unbounded
#print axioms spectrum_infinite
#print axioms spectrum_shift

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

import LogicUnity.CrossRepo.RealizeProductLimit

/-!
# Recurring cuts and escape to the identity profile

For compiler words, finite edges occur exactly at indices which
recur arbitrarily late. The identity occurs exactly for an unbounded
sequence of indices.
-/

namespace LogicUnity.CrossRepo.RealizeProducts

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

open Filter Topology Hindman RealizeObservers
attribute [local instance] Ultrafilter.semigroup

variable {A B : Stream' Stack} {P Q : Ultrafilter Stack} {p q : Point} {t r : Stack}


theorem admits_edge (A : Stream' Stack) (k : ℕ) :
    Admits A (edge k) ↔ ∀ n, ∃ i ≥ n, At (profile (A.get i)) k := by
  rw [spectrum,and_iff_right (idem_edge k)]
  constructor
  · intro h n
    obtain ⟨i,b,u⟩ := h (max n (k+1))
    refine ⟨i,(le_max_left _ _).trans b,(test_at _ _).mpr ?_⟩
    rw [u k (by omega),ne_eq,u (k+1) (by omega),edge_at,edge_at]
    omega
  intro h n
  obtain ⟨i,b,u⟩ := h n
  exact ⟨i,b,fun m _ => (u m).trans ((edge_at k m).symm)⟩

theorem admits_top (A : Stream' Stack) :
    Admits A top ↔ ∀ n, ∃ i ≥ n, (profile (A.get i)).val n = 2^n := by
  rw [spectrum,and_iff_right (show Idem top by rw [Idem,top_comp])]
  refine ⟨fun h n => ?_,fun h n => ?_⟩
  · obtain ⟨i,b,u⟩ := h n
    exact ⟨i,b,(u n le_rfl).mpr rfl⟩
  obtain ⟨i,b,u⟩ := h n
  exact ⟨i,b,fun m l => iff_of_true (earlier _ top l u) rfl⟩

def packet (c : Code) : Stack :=
  ⟨(RealizeQiFactors.factors c).head (RealizeQiFactors.nonempty c),
    (RealizeQiFactors.factors c).tail⟩

theorem letters_packet (c : Code) : letters (packet c) = RealizeQiFactors.factors c :=
  List.cons_head_tail (RealizeQiFactors.nonempty c)

theorem profile_packet (c : Code) : profile (packet c) = codePoint c := by
  rw [profile,letters_packet,combine_code]

def packets (f : ℕ → Code) : Stream' Stack := fun i => packet (f i)

theorem record (f : ℕ → Code) (i : ℕ) :
    At (profile ((packets f).get i)) (index H (f i)) := by
  intro n
  change (profile (packet (f i))).val n = _ ↔ _
  rw [profile_packet,read_point,zero_iff H]

theorem finite_spectrum (f : ℕ → Code) (k : ℕ) :
    Admits (packets f) (edge k) ↔ ∀ n, ∃ i ≥ n, index H (f i) = k := by
  rw [admits_edge]
  exact forall_congr' fun n => exists_congr fun i => and_congr_right fun _ =>
    ⟨(record H f i).unique,fun e => e ▸ record H f i⟩

theorem full_spectrum (f : ℕ → Code) :
    Admits (packets f) top ↔ ¬ BddAbove (Set.range (index H ∘ f)) := by
  rw [admits_top,not_bddAbove_iff]
  constructor
  · intro h n
    obtain ⟨i,_,t⟩ := h (n+1)
    exact ⟨_,⟨i,rfl⟩,(record H f i _).mp t⟩
  intro h n
  let b := (Finset.range n).sup (index H ∘ f)
  obtain ⟨k,⟨i,rfl⟩,d⟩ := h (max b n)
  have t : n ≤ i := le_of_not_gt fun l =>
    d.not_ge ((Finset.le_sup (f:=index H ∘ f) (Finset.mem_range.mpr l)).trans
      (le_max_left b n))
  exact ⟨i,t,(record H f i _).mpr ((le_max_right b n).trans d.le)⟩

theorem Tails.growing {f : ℕ → Code} (a : Tails (packets f) P)
    (b : StrictMono (index H ∘ f)) : lim P profile = top := by
  apply RealizeLaverLimit.ext
  intro n
  obtain ⟨t,m,e⟩ := ((a n).and (stable P n)).exists
  obtain ⟨_,r⟩ := block_of_fp m
  obtain ⟨k,l,_,u⟩ := r.read
  exact e.symm.trans ((u _).mpr ((record H f k _).mpr (l.trans b.le_apply)))

theorem at_infinity {f : ℕ → Code} (b : StrictMono (index H ∘ f)) :
    ∃ P, FreeIdem P ∧ Tails (packets f) P ∧ lim P profile = top := by
  apply (full_spectrum H f).mpr
  rw [not_bddAbove_iff]
  intro n
  exact ⟨_,⟨n+1,rfl⟩,(Nat.lt_succ_self n).trans_le b.le_apply⟩

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.admits_edge
#print axioms LogicUnity.CrossRepo.RealizeProducts.admits_top
#print axioms LogicUnity.CrossRepo.RealizeProducts.profile_packet
#print axioms LogicUnity.CrossRepo.RealizeProducts.record
#print axioms LogicUnity.CrossRepo.RealizeProducts.finite_spectrum
#print axioms LogicUnity.CrossRepo.RealizeProducts.full_spectrum
#print axioms LogicUnity.CrossRepo.RealizeProducts.Tails.growing
#print axioms LogicUnity.CrossRepo.RealizeProducts.at_infinity

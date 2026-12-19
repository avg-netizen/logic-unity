import LogicUnity.CrossRepo.RealizeProductBlock

/-!
# Idempotents made from all tails of a prescribed stream

An idempotent profile can come from a witness concentrating on the
ordered products of every tail exactly when its finite critical tests
are matched arbitrarily late by single entries of the stream.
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


def MatchTo (p q : Point) (n : ℕ) := ∀ i ≤ n, p.val i = 2^i ↔ q.val i = 2^i

def Recurrent (A : Stream' Stack) (p : Point) :=
  ∀ n, ∃ i ≥ n, MatchTo (profile (A.get i)) p n

def Admits (A : Stream' Stack) (p : Point) :=
  ∃ P, FreeIdem P ∧ Tails A P ∧ lim P profile = p

def pool (A : Stream' Stack) (p : Point) (n : ℕ) : Set (Ultrafilter Stack) :=
  {P | FP (A.drop n) ∈ P} ∩
    ⋂ i ∈ Set.Iic n, {P | (lim P profile).val i = 2^i ↔ p.val i = 2^i}

theorem mem_pool : P ∈ pool A p n ↔ FP (A.drop n) ∈ P ∧ MatchTo (lim P profile) p n := by
  simp only [pool,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_Iic,MatchTo]

theorem closed_pool (A : Stream' Stack) (p : Point) (n : ℕ) : IsClosed (pool A p n) := by
  refine (ultrafilter_isClosed_basic _).inter (isClosed_biInter fun i _ => ?_)
  exact ((isClopen_discrete {w : ℕ | w = 2^i ↔ p.val i = 2^i}).preimage
    ((cont_read i).comp (lim_continuous profile))).isClosed

theorem nested_pool (A : Stream' Stack) (p : Point) (n : ℕ) :
    pool A p (n+1) ⊆ pool A p n := by
  intro P h
  obtain ⟨e,b⟩ := mem_pool.mp h
  exact mem_pool.mpr ⟨Filter.mem_of_superset (f:=(P : Filter Stack)) e (fp_drop (Nat.le_succ _)),
    fun i l => b i (Nat.le_succ_of_le l)⟩

theorem exists_witness (h : Recurrent A p) :
    ∃ P, FreeIdem P ∧ Tails A P ∧ (∀ n, (lim P profile).val n = 2^n ↔ p.val n = 2^n) := by
  have ne (n : ℕ) : (pool A p n).Nonempty := by
    obtain ⟨i,e,b⟩ := h n
    have m : A.get i ∈ FP (A.drop n) := (Block.last (A:=A) e (Nat.lt_succ_self _)).fp
    refine ⟨pure (A.get i),mem_pool.mpr ⟨m,?_⟩⟩
    rw [lim_pure];exact b
  let S := ⋂ n, pool A p n
  have c : IsCompact S := (isClosed_iInter (closed_pool A p)).isCompact
  have z : S.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ (nested_pool A p) ne (closed_pool A p 0).isCompact (closed_pool A p)
  have all {P : Ultrafilter Stack} (e : P ∈ S) :
      Tails A P ∧ (∀ n, (lim P profile).val n = 2^n ↔ p.val n = 2^n) :=
    ⟨fun n => (mem_pool.mp (Set.mem_iInter.mp e n)).1,
      fun n => (mem_pool.mp (Set.mem_iInter.mp e n)).2 n le_rfl⟩
  have mul (P) (a : P ∈ S) (Q) (b : Q ∈ S) : P*Q ∈ S := by
    refine Set.mem_iInter.mpr fun n => mem_pool.mpr ⟨(all a).1.mul (all b).1 n,fun i _ => ?_⟩
    rw [lim_mul profile profile_mul,comp_at_top,(all a).2,(all b).2,and_self]
  obtain ⟨P,d,e⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S z c mul
  exact ⟨P,⟨stack_free e,e⟩,all d⟩

theorem idem_tests (u : Idem p) (v : Idem q)
    (e : ∀ n, p.val n = 2^n ↔ q.val n = 2^n) : p = q := by
  by_cases l : q = top
  · subst q
    exact RealizeLaverLimit.ext _ _ fun n => (e n).mpr rfl
  obtain ⟨k,h⟩ := at_of_ne l
  exact finite_unique (fun n => (e n).trans (h n)) h u v

theorem comp_reads (p q : Point) :
    (∀ i, (comp p q).val i = 2^i ↔ p.val i = 2^i) ∨
    (∀ i, (comp p q).val i = 2^i ↔ q.val i = 2^i) := by
  by_cases h : ∀ i, p.val i = 2^i → q.val i = 2^i
  · exact .inl fun i => (comp_at_top _ _ _).trans (and_iff_left_of_imp (h i))
  push Not at h
  obtain ⟨k,e,l⟩ := h
  right
  intro i
  rw [comp_at_top]
  refine and_iff_right_of_imp fun b => earlier p top ?_ e
  exact le_of_not_ge fun a => l (earlier q top a b)

theorem Block.read (u : Block A n i t) :
    ∃ k, i ≤ k ∧ k < n ∧ ∀ m, (profile t).val m = 2^m ↔ (profile (A.get k)).val m = 2^m := by
  induction u with
  | last l h => exact ⟨_,l,h,fun _ => Iff.rfl⟩
  | @cons i k r l u ih =>
    rw [profile_mul]
    rcases comp_reads (profile (A.get k)) (profile r) with e|e
    · exact ⟨k,l,lt_trans (Nat.lt_succ_self _) u.lt,e⟩
    obtain ⟨m,g,b,z⟩ := ih
    exact ⟨m,by omega,b,fun i => (e i).trans (z i)⟩

theorem Tails.recurrent (a : Tails A P) : Recurrent A (lim P profile) := by
  intro n
  have f : ∀ᶠ t in (P : Filter Stack), ∀ m ∈ Set.Iic n,
      (profile t).val m = (lim P profile).val m :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun m _ => stable _ _
  obtain ⟨t,h,e⟩ := ((a n).and f).exists
  obtain ⟨_,b⟩ := block_of_fp h
  obtain ⟨k,l,_,d⟩ := b.read
  refine ⟨k,l,fun m u => ?_⟩
  rw [←d m,e m u]

theorem spectrum (A : Stream' Stack) (p : Point) :
    Admits A p ↔ Idem p ∧ Recurrent A p := by
  constructor
  · rintro ⟨P,f,a,rfl⟩
    exact ⟨idem_of f,a.recurrent⟩
  rintro ⟨i,h⟩
  obtain ⟨P,f,a,e⟩ := exists_witness h
  exact ⟨P,f,a,idem_tests (idem_of f) i e⟩

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.closed_pool
#print axioms LogicUnity.CrossRepo.RealizeProducts.nested_pool
#print axioms LogicUnity.CrossRepo.RealizeProducts.exists_witness
#print axioms LogicUnity.CrossRepo.RealizeProducts.idem_tests
#print axioms LogicUnity.CrossRepo.RealizeProducts.Block.read
#print axioms LogicUnity.CrossRepo.RealizeProducts.Tails.recurrent
#print axioms LogicUnity.CrossRepo.RealizeProducts.spectrum

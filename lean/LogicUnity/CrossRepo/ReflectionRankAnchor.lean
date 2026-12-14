import LogicUnity.CrossRepo.ReflectionFlatCodeRanks
import Mathlib.SetTheory.ZFC.VonNeumann

/-! The rank-anchor witness used in G31 is a bounded check of one
transitive domain and one set of labelled pairs. We check its
soundness and the rank bound of a complete witness as actual ZF sets. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RankAnchor

open Ordinal Order ZFSet
universe u

def label (G x : ZFSet.{u}) (a : Ordinal.{u}) : Prop :=
  pair x a.toZFSet ∈ G

/-- All quantified ordinal labels can be represented as elements of
the indicated ordinal set. Neither test mentions the true rank of x. -/
structure Certificate (d : Ordinal.{u}) (B G : ZFSet.{u}) : Prop where
  downward : B.IsTransitive
  total : ∀ x ∈ B, ∃ a < d, label G x a
  strict : ∀ x ∈ B, ∀ y ∈ x, ∀ a < d, ∀ b < d,
    label G x a → label G y b → b < a
  cofinal : ∀ x ∈ B, ∀ a < d, label G x a → ∀ r < a,
    ∃ y ∈ x, ∃ b < d, label G y b ∧ r ≤ b

/-- Any label in the prescribed range equals the true rank.
Uniqueness doesn't need to be part of the certificate. -/
theorem Certificate.exact {d : Ordinal.{u}} {B G : ZFSet.{u}}
    (C : Certificate d B G) :
    ∀ x ∈ B, ∀ a < d, label G x a → x.rank = a := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx a ha h
    apply le_antisymm
    · apply rank_le_iff.mpr
      intro y hy
      have inB := C.downward.mem_trans hy hx
      obtain ⟨b,hb,lb⟩ := C.total y inB
      exact (ih y hy inB b hb lb).trans_lt (C.strict x hx y hy a ha b hb h lb)
    · apply le_of_forall_lt
      intro r hr
      obtain ⟨y,hy,b,hb,lb,rb⟩ := C.cofinal x hx a ha h r hr
      have e := ih y hy (C.downward.mem_trans hy hx) b hb lb
      exact (rb.trans_eq e.symm).trans_lt (rank_lt_of_mem hy)

noncomputable def rankGraph (B : ZFSet.{u}) : ZFSet.{u} :=
  range fun x : B => pair x.val x.val.rank.toZFSet

theorem label_rankGraph {B x : ZFSet.{u}} {a : Ordinal.{u}} :
    label (rankGraph B) x a ↔ x ∈ B ∧ x.rank = a := by
  rw [label, rankGraph, mem_range]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨eq,rk⟩ := pair_inj.mp hy
    exact ⟨eq ▸ y.prop, eq ▸ toZFSet_injective rk⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem hierarchy_certificate (d : Ordinal.{u}) :
    Certificate d (V_ d) (rankGraph (V_ d)) where
  downward := isTransitive_vonNeumann d
  total x hx := ⟨x.rank,mem_vonNeumann.mp hx,label_rankGraph.mpr ⟨hx,rfl⟩⟩
  strict x _ y hy a _ b _ lx ly := by
    rw [← (label_rankGraph.mp lx).2, ← (label_rankGraph.mp ly).2]
    exact rank_lt_of_mem hy
  cofinal x hx a _ lx r hr := by
    rw [← (label_rankGraph.mp lx).2] at hr
    obtain ⟨y,hy,yr⟩ := lt_rank_iff.mp hr
    have yD := (isTransitive_vonNeumann d).mem_trans hy hx
    exact ⟨y,hy,y.rank,mem_vonNeumann.mp yD,label_rankGraph.mpr ⟨yD,rfl⟩,yr⟩

/-- Witnesses characterize the true rank cut in the outer universe. -/
theorem mem_hierarchy_iff_certificate {d : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ V_ d ↔ ∃ B G, Certificate d B G ∧ x ∈ B := by
  constructor
  · intro hx
    exact ⟨V_ d,rankGraph (V_ d),hierarchy_certificate d,hx⟩
  · rintro ⟨B,G,C,hx⟩
    obtain ⟨a,ha,lh⟩ := C.total x hx
    exact mem_vonNeumann.mpr ((C.exact x hx a ha lh).trans_lt ha)

theorem hierarchy_graph_rank_bound (d : Ordinal.{u}) :
    (rankGraph (V_ d)).rank ≤ succ (succ (succ d)) := by
  apply rank_le_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := mem_range.mp hy
  have xd := (mem_vonNeumann.mp x.prop).le
  exact (FlatCode.pair_rank_bound xd (by simpa using xd)).trans_lt (lt_succ _)

theorem hierarchy_graph_at_limit {d : Ordinal.{u}}
    (close : ∀ a < d, succ a < d) : (rankGraph (V_ d)).rank ≤ d := by
  apply rank_le_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := mem_range.mp hy
  have xd := mem_vonNeumann.mp x.prop
  exact FlatCode.pair_below close xd (by simpa using xd)

end LogicUnity.CrossRepo.ReflectionCertificates.RankAnchor

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RankAnchor.Certificate.exact
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RankAnchor.mem_hierarchy_iff_certificate
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RankAnchor.hierarchy_graph_rank_bound
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RankAnchor.hierarchy_graph_at_limit

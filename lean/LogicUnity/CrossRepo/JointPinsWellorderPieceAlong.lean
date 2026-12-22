import LogicUnity.CrossRepo.JointPinsWellorderPieceImages
import LogicUnity.CrossRepo.JointPinsRankReindexPrograms

/-!
# The reindexing action on all movers, including the identity reindexing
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
local notation "pick" => ℕ ↪o ℕ
local notation "oneₙ" => idEmb ℕ
variable {p₁ p₂ : ℕ ↪o ℕ}

theorem same_id (p : pick) : (p : ℕ → ℕ) = id ↔ p = oneₙ :=
  ⟨fun h => by ext i; exact congrFun h i,fun h => by rw [h]; rfl⟩

noncomputable def along (p : pick) (v : Self₁) : Self₁ :=
  if e : (p : ℕ → ℕ) = id then v else (ap) ((sh) p.strictMono e) v

theorem along_id (v : Self₁) : along z oneₙ v = v := dif_pos rfl

theorem along_ne (p : pick) (e : (p : ℕ → ℕ) ≠ id) (v : Self₁) :
    along z p v = (ap) ((sh) p.strictMono e) v := dif_neg e

theorem along_inj (p : pick) : Function.Injective (along z p) := by
  by_cases e : (p : ℕ → ℕ) = id
  · rw [(same_id p).mp e,show along z oneₙ = id from funext (along_id z)]
    exact Function.injective_id
  intro v w t
  rw [along_ne z p e,along_ne z p e] at t
  exact left_cancel _ t

theorem along_support (p : pick) (v : Self₁) :
    spectrum z (along z p v) = p '' spectrum z v := by
  by_cases e : (p : ℕ → ℕ) = id
  · rw [(same_id p).mp e,along_id]
    exact (Set.image_id _).symm
  rw [along_ne z p e,spectrum_image]

theorem along_range (p : pick) (v : Self₁) :
    v ∈ Set.range (along z p) ↔ spectrum z v ⊆ Set.range p := by
  by_cases e : (p : ℕ → ℕ) = id
  · rw [(same_id p).mp e]
    exact iff_of_true ⟨v,along_id z _⟩ (fun i _ => ⟨i,rfl⟩)
  rw [show along z p = (ap) ((sh) p.strictMono e) from funext (along_ne z p e)]
  exact spectrum_division z _ _ v

theorem along_graph (p : pick) (v : Self₁) (n : ℕ) :
    (imageAt) p.strictMono ((gr) v n) = (gr) (along z p v) (p n) := by
  by_cases e : (p : ℕ → ℕ) = id
  · rw [(same_id p).mp e,along_id]
    exact congrFun (Reindex.identity z) _
  rw [along_ne z p e]
  exact graph_of_shift z _ _ _ _

theorem by_sections (v w : Self₁) (h : ∀ k, ∃ n ≥ k, (gr) v n = (gr) w n) :
    v = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨k,l⟩ := orbit_cofinal z (ht x)
  obtain ⟨n,d,m⟩ := h k
  exact graph_agrees v w (a:=κ n) (b:=κ n) m (l.trans_le ((kappa_strictMono A z).monotone d))

theorem along_comp (p q : pick) (v : Self₁) :
    along z q (along z p v) = along z (p.trans q) v := by
  apply by_sections z
  intro k
  refine ⟨(p.trans q) k,(q.strictMono.comp p.strictMono).le_apply,?_⟩
  change (gr) _ (q (p k)) = (gr) (along z (p.trans q) v) ((p.trans q) k)
  rw [← along_graph,← along_graph,← along_graph]
  exact congrFun (Reindex.compose z q.strictMono p.strictMono).symm _

theorem along_iff (p q : pick) (v : Self₁) :
    along z p v = along z q v ↔ ∀ i ∈ spectrum z v, p i = q i := by
  constructor
  · intro t
    apply same_on_subset p.strictMono q.strictMono
    rw [← along_support,← along_support,t]
  intro h
  apply by_sections z
  intro k
  obtain ⟨n,l,m⟩ := spectrum_unbounded z v k
  refine ⟨p n,l.trans p.strictMono.le_apply,?_⟩
  rw [← along_graph,h n m,← along_graph]
  apply (object_agreement z _ _ _).mpr
  intro i d
  exact h i ((graph_spectrum z v i n d).elim id (fun a => a.symm ▸ m))

theorem along_skip (i : ℕ) (v : Self₁) : along z (skipEmb i) v = (ap) (D i) v := by
  rw [along_ne z _ (Reindex.omit_ne i)]
  exact congrArg (fun a => (ap) a v) (Reindex.arrow_skip z i)

#print axioms same_id
#print axioms along_id
#print axioms along_ne
#print axioms along_inj
#print axioms along_support
#print axioms along_range
#print axioms along_graph
#print axioms by_sections
#print axioms along_comp
#print axioms along_iff
#print axioms along_skip

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

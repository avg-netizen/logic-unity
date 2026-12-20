import LogicUnity.CrossRepo.BOPathMarkerEndpoint
import LogicUnity.CrossRepo.BOPathWordSpectrum

/-!
# Substituting a block for the first root of a connected tape

Rows after the initial leaf are links or high rows. Each high row
has at least one entry before its copy interval. In particular the
copy can never include the first owner, whose address stays at 3.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


def stem : Pat := base ++ leaf
def put (U V : Pat) := (stem++U)++liftAt 4 U.length V
def product (U V : Pat) := U++liftAt 4 U.length V

def Powered (U : Pat) (a : O) := Solid (leaf++U) a

def Upper (r : Row×ℕ) := High r.1 ∧ r.2+3 ≤ r.1.length

inductive Form : Row×ℕ → Prop
  | upper {r : Row×ℕ} : Upper r → Form r
  | link {w : Row} : w.length=3 → High w → Form ([0,1,2]++w,3)

def Linked (U : Pat) := ∀ r∈U, Form r

structure Block (U : Pat) (a : O) : Prop where
  linked : Linked U
  root : Root (stem++U)
  rank : HasRankRaw (stem++U) a

theorem Form.shell (h : Form r) : Shell r := by
  cases h with
  | upper t => exact .high t.1
  | link w z => exact .node w z

theorem Upper.cut (h : Upper t) (v : RowAt i t) : 4 ≤ cutLo t := by
  have len := h.2
  have l : 0 < t.1.length - (t.2+2) := by omega
  have f : t.1.length - (t.2+2) < t.1.length := by omega
  have b := List.pairwise_iff_getElem.mp v.increasing 0 _ (l.trans f) f l
  have a := h.1 _ (List.getElem_mem (l:=t.1) (l.trans f))
  rw [cutLo,fromEnd,List.getD_eq_getElem _ _ f]
  omega

theorem Form.map (h : Form r) {f : ℕ → ℕ} (v : ∀ x, 3 ≤ x → 3 ≤ f x)
    (l : [0,1,2].map f=[0,1,2]) : Form (mapRow f r) := by
  have hi {w : Row} (k : High w) : High (w.map f) := by
    intro i m
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
    exact v _ (k _ j)
  cases h with
  | upper t => exact .upper ⟨hi t.1,by simpa [mapRow] using t.2⟩
  | @link w z k =>
    simp only [mapRow,List.map_append,l]
    exact .link (by simpa using z) (hi k)

theorem Linked.cat : Linked (U++V) ↔ Linked U ∧ Linked V := by
  simp [Linked,or_imp,forall_and]

theorem Linked.lift (h : Linked V) (l : 3 ≤ c) (d : ℕ) : Linked (liftAt c d V) := by
  intro r m
  obtain ⟨t,j,rfl⟩ := List.mem_map.mp m
  exact (h _ j).map (by intro x b;unfold sh;split <;>omega)
    (by simp [sh,show 0<c by omega,show 1<c by omega,show 2<c by omega])

theorem Block.powered (h : Block U a) : Powered U a := by
  have e : base++(leaf++U)=stem++U := (List.append_assoc ..).symm
  refine ⟨⟨by simp [leaf],e.symm ▸ h.root.valid,e.symm ▸ h.root.stable,
    isolated_append leaf_solid.iso (fun t m => (h.linked t m).shell),e.symm ▸ h.rank⟩,?_⟩
  rw [e]; exact h.root.free


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Form.shell
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Upper.cut
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Form.map
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Linked.cat
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Linked.lift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.powered

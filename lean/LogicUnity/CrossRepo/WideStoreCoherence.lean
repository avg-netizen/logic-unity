import LogicUnity.CrossRepo.WideArchiveStore

/-! In the literal active archive, every stored packet
word is nonempty and every cell lies over a linked
base. The native leaf is only reached through a seed. -/
namespace LogicUnity.CrossRepo.WideArchiveStore

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideArchiveFrame WideBareRibbon WideXDrain WidePackedWord

def Store.good {k P u v p d} : Store k P u v p d → Prop
  | .native _ _ => True
  | .seed _ _ _ D => D.good
  | .cell _ C D => D.good ∧ D.linked ∧ C.packed.word≠[]

theorem Store.good_cast {k : ℕ} {P Q : Pat} {u v p q d : ℕ}
    (N : Store k P u v p d) (hp : P=Q) (hq : p=q) :
    (Eq.mp (congrArg₂ (fun T e=>Store k T u v e d) hp hq) N).good ↔ N.good := by
  cases hp
  cases hq
  rfl

theorem archive_good {s t u v n k d : ℕ} (F : XFrame s t n)
    (K : Packed F.older F.window u v F.owner k d)
    (D : Store k F.older u v F.owner d)
    (reader : t+1<u ∨ (s=u ∧ t=v)) (old : n=0 ∨ t+1<u)
    (ok : D.good) (linked : D.linked) (nonempty : K.word≠[]) :
    ∀ m,(archiveBlocks F K D reader old m).good
  | 0 =>
    (Store.good_cast (Q:=F.older++F.layout.blocks F.owner 0)
      (q:=F.owner+F.layout.width*0) D (by simp [Layout.blocks]) (by simp)).mpr ok
  | m+1 => ⟨archive_good F K D reader old ok linked nonempty m,
      archive_linked F K D reader old linked m,nonempty⟩

end LogicUnity.CrossRepo.WideArchiveStore

#print axioms LogicUnity.CrossRepo.WideArchiveStore.archive_good

import LogicUnity.CrossRepo.DotRecoverFullAnchorUniform
import LogicUnity.CrossRepo.DotRecoverFullPriorityTail
import LogicUnity.CrossRepo.DotRecoverFullFamily
namespace LogicUnity.CrossRepo.DotRecoverFullSplitData
open Function DotRecoverFullWindowTypes DotRecoverFullRefine DotRecoverFullAnchor
open DotRecoverFullAnchorTransport DotRecoverFullAnchorUniform DotRecoverFullPriorityTail
open DotRecoverFullFamily DotRecoverFullPriority

/-- Uniform package for removing the first priority coordinate
of a nonempty type. The rest of the family need not know its
original arity or the dependent index cast induced by deletion. -/
structure Split {n : ℕ} (w : Fin n→ℕ) (l : List (Fin n)) where
  m : ℕ
  smaller : m<n
  head : Fin n
  starts : ∃ t,l=head::t
  newWindow : Fin m→ℕ
  newPriority : List (Fin m)
  newAll : ∀ j,j∈newPriority
  newNodup : newPriority.Nodup
  back : Fin m→Fin n
  back_window : ∀ j,newWindow j/2=w (back j)
  expand : ℚ→Tuple newWindow→Tuple w
  expand_head : ∀ r b,(expand r b).val head=r
  expand_back : ∀ r b j,(expand r b).val (back j)=decode (w head) r (newWindow j) (b.val j)
  expand_inj : ∀ r,Injective (expand r)
  expand_surj : ∀ r a,a.val head=r → ∃ b,expand r b=a
  expand_lex : ∀ r a b,
    lexG (l.map (expand r a).val) (l.map (expand r b).val) ↔
      lexG (newPriority.map a.val) (newPriority.map b.val)
  expand_move : ∀ r b f (F : ∀ j,StrictMono (f j)),
    expand r ⟨move newWindow f b.val,valid_move b.prop F⟩ =
      ⟨move w (liftFamily (w head) r f) (expand r b).val,
        valid_move (expand r b).prop (liftFamily_mono (w head) r F)⟩
  expand_translate : ∀ r b,
    expand r b =
      ⟨move w (translate (w head) r) (expand 0 b).val,
        valid_move (expand 0 b).prop (translate_mono (w head) r)⟩

noncomputable def make {n : ℕ} (w : Fin n→ℕ) (l : List (Fin n))
    (A : ∀ j,j∈l) (N : l.Nodup) (H : l≠[]) : Split w l := by
  cases n with
  | zero =>
    cases l with
    | nil => exact (H rfl).elim
    | cons p t => exact Fin.elim0 p
  | succ n =>
    cases l with
    | nil => exact (H rfl).elim
    | cons p t =>
      exact {
        m := n
        smaller := Nat.lt_succ_self _
        head := p
        starts := ⟨t,rfl⟩
        newWindow := field w p
        newPriority := drop p t
        newAll := drop_all p t N A
        newNodup := drop_nodup p t N
        back := p.succAbove
        back_window := by
          intro j
          unfold field
          split
          · rename_i W;omega
          · omega
        expand := fun r b=>⟨DotRecoverFullAnchor.expand w p r b.val,expand_valid b.prop r⟩
        expand_head := fun r b=>DotRecoverFullAnchor.expand_self w p r b.val
        expand_back := fun r b j=>by
          change DotRecoverFullAnchor.expand w p r b.val (p.succAbove j)=_
          rw [DotRecoverFullAnchor.expand_other,coordinate_decode]
        expand_inj := fun r a b E=>Subtype.ext (DotRecoverFullAnchorUniform.expand_inj w p r (congrArg Subtype.val E))
        expand_surj := fun r a E=>⟨⟨collapse w p r a.val a.prop E,collapse_valid w p r a.val a.prop E⟩,
          Subtype.ext (expand_collapse w p r a.val a.prop E)⟩
        expand_lex := fun r a b=>DotRecoverFullPriorityTail.expand_lex w p r t N a.val b.val
        expand_move := fun r b f F=>Subtype.ext (expand_equiv w p r f b.val).symm
        expand_translate := fun r b=>Subtype.ext (translate_expand w p r b.val).symm }

#print axioms make
end LogicUnity.CrossRepo.DotRecoverFullSplitData

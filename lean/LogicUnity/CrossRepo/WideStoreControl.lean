import LogicUnity.CrossRepo.WideStoreRead
import LogicUnity.CrossRepo.WideStoreDrain
import LogicUnity.CrossRepo.WidePackedChildStep

/-! The full archive controller keeps the target raw
pattern separate from the finite typed tape that pays
for its outstanding operations. -/
namespace LogicUnity.CrossRepo.WideStoreControl

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideArchiveStore WideArchiveBudget WideReadChart WideArchiveFrame
open LogicUnity.CrossRepo.WideXDrain WidePackedWord WidePackedX WidePackedChildStep WideNormalizationTrace

inductive State (k : ℕ) where
  | x {s t u v n d : ℕ} (F : XFrame s t n) (K : Packed F.older F.window u v F.owner k d)
      (D : Store k F.older u v F.owner d) (ok : D.linked) (nonempty : K.word≠[])
      (reader : n=0 ∨ t+1<u) : State k
  | opened {Q : Pat} {d : ℕ} {V : ColdWord Q k d} (F : Opened V)
      (D : Store k F.older V.u V.v F.owner d) (ok : D.linked) (nonempty : F.packed.word≠[]) : State k
  | read {P : Pat} {d : ℕ} (C : Chart P)
      (D : Store k C.source C.u C.v C.parent d) : State k

def State.code {k : ℕ} : State k→Pat
  | .x F _ _ _ _ _ => F.pattern
  | .opened F _ _ _ => F.pattern
  | @State.read _ P _ _ _ => P

def State.tokens {k : ℕ} : State k→List WideArchiveBudget.Cell
  | @State.x _ _ _ _ _ n _ _ K D _ _ _ => D.tokens++[⟨K.word,.liveX n⟩]
  | .opened F D _ _ => D.tokens++[⟨F.packed.word,.opened⟩]
  | .read _ D => D.tokens

def State.links {k : ℕ} : State k→ℕ
  | .x _ _ D _ _ _ => D.links
  | .opened _ D _ _ => D.links
  | .read _ D => D.links

noncomputable def State.budget {k : ℕ} (S : State k) : Ordinal.{0} :=
  ω*tape S.tokens+S.links

theorem budget_lower {k : ℕ} {A B : State k} (h : tape A.tokens<tape B.tokens) :
    A.budget<B.budget := pay_link (Or.inl h)

def State.good {k : ℕ} : State k→Prop
  | .x _ _ D _ _ _ => D.good
  | .opened _ D _ _ => D.good
  | .read _ D => D.good

structure Fan {k : ℕ} (S : State k) where
  I : Type
  child : I→State k
  smaller : ∀ i,(child i).budget<S.budget
  preserves : ∀ i,S.good→(child i).good
  ranks : ∀ α : Ordinal.{0},HasRankRaw S.code α ↔
    ∃ f : I→Ordinal.{0},(∀ i,HasRankRaw (child i).code (f i)) ∧ α=⨆ i,f i
  path : ∀ i,RawLiteralReach.Reaches S.code (child i).code

def one {k : ℕ} (S T : State k) (smaller : T.budget<S.budget)
    (keep : S.good→T.good) (reach : RawLiteralReach.Reaches S.code T.code) (rule : ∀ α : Ordinal.{0},HasRankRaw S.code α ↔ HasRankRaw T.code α) : Fan S where
  I := PUnit
  child := fun _=>T
  smaller := fun _=>smaller
  preserves := fun _=>keep
  path := fun _=>reach
  ranks := by
    intro α
    rw [rule α]
    refine ⟨fun h=>⟨fun _=>α,fun _=>h,by simp⟩,?_⟩
    rintro ⟨f,h,rfl⟩
    have eq : (⨆ i,f i)=f PUnit.unit := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun i=>by cases i; exact le_rfl)
      · exact Ordinal.le_iSup f PUnit.unit
    rw [eq]
    exact h PUnit.unit

theorem Fan.exists_rank {k : ℕ} {S : State k} (F : Fan S) :
    (∃ a,HasRankRaw S.code a) ↔ ∀ i,∃ a,HasRankRaw (F.child i).code a := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨f,h,_⟩ := (F.ranks a).mp ha
    exact fun i=>⟨f i,h i⟩
  · intro all
    classical
    choose f hs using all
    exact ⟨⨆ i,f i,(F.ranks _).mpr ⟨f,hs,rfl⟩⟩

noncomputable def xFan {s t u v n k d : ℕ} (F : XFrame s t (n+1))
    (K : Packed F.older F.window u v F.owner k d) (D : Store k F.older u v F.owner d)
    (ok : D.linked) (row : K.word≠[]) (old : t+1<u) :
    Fan (State.x F K D ok row (Or.inr old)) := by
  let next (m : ℕ) := F.next m
  let G (m : ℕ) := K.shift (Q:=(F.next m).older) (List.prefix_append ..) (F.shiftBy m)
  let N (m : ℕ) := archiveBlocks F K D (Or.inl old) (Or.inr old) (XFrame.cutCount m)
  have link (m : ℕ) := archive_linked F K D (Or.inl old) (Or.inr old) ok (XFrame.cutCount m)
  let child (m : ℕ) : State k := .x (next m) (G m) (N m) (link m) row (Or.inr old)
  refine ⟨ℕ,child,?_,?_,?_,?_⟩
  · intro m
    apply budget_lower
    change tape ((N m).tokens++[⟨K.word,.liveX n⟩])<tape (D.tokens++[⟨K.word,.liveX (n+1)⟩])
    rw [archive_tokens F K D (Or.inl old) (Or.inr old)]
    simpa only [Nat.succ_ne_zero,if_false] using X_E D.tokens K.word n (XFrame.cutCount m)
  · intro m h
    exact archive_good F K D (Or.inl old) (Or.inr old) h ok row (XFrame.cutCount m)
  · intro α
    classical
    choose B exp step using F.E_then_M
    exact limit_rank_iff_replay F.is_limit exp step
  · intro m
    obtain ⟨Q,exp,run⟩ := F.E_then_M m
    exact (RawLiteralReach.Reaches.openAt F.is_limit exp).trans (RawLiteralReach.replay_reaches run)

end LogicUnity.CrossRepo.WideStoreControl

#print axioms LogicUnity.CrossRepo.WideStoreControl.xFan

import LogicUnity.CrossRepo.WidePackedWord
import LogicUnity.CrossRepo.WideXDrain

/-! The word's head and the X-reader head need not be the
same. Shifts preserve the word behind the latter anyway. -/
namespace LogicUnity.CrossRepo.WidePackedX

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WidePackedWord WideXDrain WideMixedLimit WideCompletionWord
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def packDrain {u v s t k depth : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n),
      Packed F.older F.window s t F.owner k depth → (x : Choices n) →
        Packed (xDrain n F x).older (xDrain n F x).window s t (xDrain n F x).owner k depth
  | 0,_,K,_ => K
  | n+1,F,K,x => packDrain n (F.next x.1)
      (K.shift (List.prefix_append ..) (F.shiftBy x.1)) x.2

theorem packDrain_word {u v s t k depth : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (K : Packed F.older F.window s t F.owner k depth) (x : Choices n),
      (packDrain n F K x).word=K.word
  | 0,_,_,_ => rfl
  | n+1,F,K,x => packDrain_word n (F.next x.1)
      (K.shift (List.prefix_append ..) (F.shiftBy x.1)) x.2

structure ColdWord (Q : Pat) (k depth : ℕ) where
  older : Pat
  window : Pat
  u : ℕ
  v : ℕ
  owner : ℕ
  start : ℕ
  packed : Packed older window u v owner k depth
  base_in_older : base<+:older
  owner_at : older.length+1=owner
  start_at : owner+window.length=start
  bounded : ∀ r∈window,∀ z∈r.1,z≤start
  stableOlder : Stable older
  localWindow : ∀ r∈window,suitable r.1=true → Local (older++window) r
  shape : Q=(older++window)++[nodeRow owner start]

def coldOfFrame {u v s t k depth : ℕ} (F : XFrame u v 0)
    (K : Packed F.older F.window s t F.owner k depth) : ColdWord F.pattern k depth where
  older := F.older
  window := F.window
  u := s
  v := t
  owner := F.owner
  start := F.start
  packed := K
  base_in_older := F.base_in_older
  owner_at := F.owner_at
  start_at := F.start_at
  bounded := F.bounded
  stableOlder := F.stableOlder
  localWindow := F.localWindow
  shape := by simp [XFrame.pattern,XFrame.prefixRows,xRows]

end LogicUnity.CrossRepo.WidePackedX

#print axioms LogicUnity.CrossRepo.WidePackedX.packDrain_word

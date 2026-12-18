import LogicUnity.CrossRepo.DotConeOwnerCompositionCopy
import LogicUnity.CrossRepo.DotConeForestClosure
import LogicUnity.CrossRepo.DeepRequestsLimit

namespace LogicUnity.CrossRepo.DotConeCompactRank
open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (emptyRegs)
open DotConeForest (Term Form Cap Items Roots Cursor Placed Shaped Top)
private abbrev O := Ordinal.{0}
abbrev Kids := Term .kids

def rootCursor (R : Pat) : Cursor := ⟨R,emptyRegs,[]⟩

theorem rootPlaced (R : Pat) : Placed .roots [] none Top (rootCursor R) := by
  let c := rootCursor R
  have hb : c.Bounded := by
    have h := c.start_ge
    refine ⟨?_,by simp [c,rootCursor]⟩
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  exact ⟨⟨hb,by simp [c,rootCursor],by simp [c,rootCursor],fun _=>rfl,
      by simp [c,rootCursor],by simp [c,rootCursor],by simp [c,rootCursor]⟩,
      rfl,fun r h=>by simp at h,fun r h=>h.elim,
      by simp,
      by simp [c,rootCursor],by simp [c,rootCursor]⟩

abbrev box (k : Kids) : Roots := .node .nil k

def RankAppend (t : Roots) (γ : O) : Prop :=
  ∀ (R : Pat) (α : O), Stable (base++R) → HasRankRaw (base++R) α →
    HasRankRaw ((rootCursor R).read t) (α+γ)

theorem appendRows (R : Pat) (t : Roots) (k : Kids) :
    (rootCursor R).read (.node t k) =
      (rootCursor ((rootCursor R).extra t.word)).read (box k) := by
  rw [Cursor.read_node,Cursor.read_node]
  congr 1
  have e : (rootCursor ((rootCursor R).extra t.word)).start = (rootCursor R).addr t.word :=
    (rootCursor R).length_extra t.word
  simp only [rootCursor,Cursor.extra,Cursor.addr] at e
  simp [Cursor.enter,Cursor.extra,Cursor.addr,Term.word,DotConeForest.FWord.empty,e,rootCursor]

theorem RankAppend.node {t : Roots} {k : Kids} {β γ : O}
    (ok : t.Ok Top 0) (T : RankAppend t β) (K : RankAppend (box k) γ) :
    RankAppend (.node t k) (β+γ) := by
  intro R α S H
  rw [appendRows,←add_assoc]
  apply K
  · exact t.stable (Shaped.of_zoned (rootPlaced R).zoned) S
  · exact T R α S H

theorem RankAppend.nil : RankAppend .nil 0 := by
  intro R α _ H
  rwa [Cursor.read_nil,add_zero]

theorem RankAppend.leaf {t : Roots} {β : O} (H : RankAppend t β) :
    RankAppend (.node t .nil) (β+1) := by
  intro R α S hr
  rw [←add_assoc,Cursor.read_leaf]
  apply HasRankRaw.succ
  · change Raw.case (base ++ (rootCursor R).extra t.word ++ [nodeRow 0 ((rootCursor R).addr t.word)]) = _
    rw [case_node]; rfl
  · rw [List.dropLast_concat]; exact H R α S hr

theorem RankAppend.move {t u : Roots} {β : O} (m : Term.Move [] none t u)
    (ok : t.Ok Top 0) (H : RankAppend u β) : RankAppend t β := by
  intro R α S hr
  obtain ⟨n,_,h⟩ := m.raw (rootPlaced R) ok S
  exact rank_of_moves h (H R α S hr)

theorem normal_iSup (G : O→O) (N : IsNormal G) (f : ℕ→O) :
    G (⨆ n, f n) = ⨆ n, G (f n) := by
  apply le_antisymm (DeepRequestsLimit.push N le_rfl)
  exact Ordinal.iSup_le fun n=>N.monotone (Ordinal.le_iSup f n)

theorem RankAppend.lim {t : Roots} {f : ℕ → Roots} {v : ℕ → O}
    (l : Term.Lim t f) (H : ∀ n, RankAppend (f (n+1)) (v n)) :
    RankAppend t (⨆ n, v n) := by
  intro R α S hr
  obtain ⟨tag,E⟩ := l.raw (rootCursor R) (rootPlaced R).zoned.bound
  rw [normal_iSup _ (isNormal_add_right α)]
  exact HasRankRaw.lim _ _ tag (fun n=>E (n+1)) (fun n=>H n R α S hr)

#print axioms RankAppend.node
#print axioms RankAppend.move
#print axioms RankAppend.lim
end LogicUnity.CrossRepo.DotConeCompactRank

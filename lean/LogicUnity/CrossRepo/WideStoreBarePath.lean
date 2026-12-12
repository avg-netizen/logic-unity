import LogicUnity.CrossRepo.WideBareX
import LogicUnity.CrossRepo.RawLiteralReach

/-! The zero-payload branch of the stored-packet grammar
reaches its older bare body by actual calls, not only by
the numerical rank identity. -/
namespace LogicUnity.CrossRepo.WideStoreBarePath

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareX WidePackedWord WideCoreDeletion WidePackedLocal
open LogicUnity.CrossRepo.WideXDrain WideWindowX WideHeadHistory WideWarmExit WideWarmBottom WideMixedLimit
open LogicUnity.CrossRepo.WideNormalizationTrace RawLiteralReach

theorem lone_core_reaches {P : Pat} {p q u v a : ℕ}
    (read : SeamRead P p q) (pre : P.length+1=a)
    (pq : p<q) (qu : q<u) (uv : u<v) (av : v+2<a) (b : base<+:P) :
    Reaches (loneCoreLimit P p q u v a) P := by
  have lim : case (loneCoreLimit P p q u v a)=.limit := by
    obtain ⟨D,e⟩ := b.trans (List.prefix_append P [core p q u v a])
    change case ((P++[core p q u v a])++[nodeRow a (a+1)])=.limit
    rw [←e,case_node]
    simp [show a≠0 by omega]
  exact (Reaches.openAt (m:=0) lim (lone_core_E P p q u v a 1 pre pq qu uv av)).trans
    (replay_reaches (erase_cores read pq qu uv av b (2^1)))

theorem bare_X_reaches {u v s t k depth : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (K : Packed F.older F.window s t F.owner k depth),
      K.word=[] → Reaches F.pattern F.older
  | 0,F,K,empty => by
    have one : F.window.length=1 := by rw [K.empty_word empty,List.length_singleton]
    have endPt : F.start=F.owner+1 := by have := F.start_at; omega
    change Reaches ((F.older++F.window++xRows u v F.owner F.start 0)++[nodeRow F.owner (F.start+0)]) F.older
    rw [xRows,List.append_nil,Nat.add_zero,endPt,K.empty_word empty]
    exact lone_core_reaches K.head.read F.owner_at K.head.ordered K.head.older K.history.addresses.2
      K.before F.base_in_older
  | n+1,F,K,empty => by
    have archive (q : ℕ) : Reaches (F.older++F.layout.blocks F.owner q) F.older := by
      induction q with
      | zero => simpa only [Layout.blocks,List.append_nil] using Reaches.refl F.older
      | succ q ih =>
        let G := freeze F q
        let H := K.shift (Q:=(F.older++F.layout.blocks F.owner q)) (List.prefix_append ..)
          (F.layout.width*q)
        have pp : G.older<+:G.prefixRows := List.prefix_append ..
        have run := (G.history.extend pp).mixed_child G.owner G.start n
          (by have := G.owner_lo; omega) (G.base_in_older.trans pp) G.stablePrefix
        have out : Replay (G.headDepth+1)
            (F.older++F.layout.blocks F.owner (q+1)) G.pattern := by
          rw [freeze_band F q]
          exact run
        exact ((replay_reaches out).trans (bare_X_reaches n G H empty)).trans ih
    obtain ⟨B,e,replay⟩ := F.E_then_M 0
    let q := XFrame.cutCount 0
    let G := freeze F q
    let H := K.shift (Q:=(F.older++F.layout.blocks F.owner q)) (List.prefix_append ..)
      (F.layout.width*q)
    have pre := (Reaches.openAt F.is_limit e).trans (replay_reaches replay)
    rw [←freeze_choice] at pre
    exact (pre.trans (bare_X_reaches n G H empty)).trans (archive q)

theorem mixed_bare_reaches {P : Pat} {u v a c d : ℕ} (K : BottomWindow P a c)
    (old : History K.older u v d) (older : v+2<a) (baseOld : base<+:K.older)
    {s t k depth : ℕ} (pack : Packed K.older K.window s t a k depth) (empty : pack.word=[]) :
    Reaches (mixedLimit P u v a c) K.older := by
  have ep : K.older<+:P := ⟨K.window,K.shape.symm⟩
  have lim : case (mixedLimit P u v a c)=.limit := by
    obtain ⟨D,e⟩ := (baseOld.trans ep).trans (List.prefix_append P [firstRow u v a c])
    change case ((P++[firstRow u v a c])++[nodeRow c (c+1)])=.limit
    rw [←e,case_node]
    have := K.nonempty
    simp [show c≠0 by omega]
  obtain ⟨B,e,run⟩ := frame_open K old older baseOld 0
  exact ((Reaches.openAt lim e).trans (replay_reaches run)).trans (bare_X_reaches _ _ pack empty)

end LogicUnity.CrossRepo.WideStoreBarePath

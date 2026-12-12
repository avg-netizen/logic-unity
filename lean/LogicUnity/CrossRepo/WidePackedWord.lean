import LogicUnity.CrossRepo.WideArchiveMap
import LogicUnity.CrossRepo.WideHeadHistory

/-! A typed archived word with its core's older seam and
its actual earlier head chain, independent of X-frame data. -/
namespace LogicUnity.CrossRepo.WidePackedWord

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideArchiveMap WideCoreDeletion WideHeadHistory
open LogicUnity.CrossRepo.WidePacketWord (rows span)

structure Packed (P W : Pat) (u v p k depth : ℕ) where
  history : History P u v depth
  before : v+2<p
  head : CoreHead P u
  word : List ℕ
  ordered : word.Pairwise (·≥·)
  shape : W=[core head.p head.q u v p]++rows u v p k (p+1) word

def Packed.extend {P Q W : Pat} {u v p k depth : ℕ} (K : Packed P W u v p k depth)
    (pq : P<+:Q) : Packed Q W u v p k depth where
  history := K.history.extend pq
  before := K.before
  head := K.head.extend pq
  word := K.word
  ordered := K.ordered
  shape := K.shape

def Packed.withRows {P W V : Pat} {u v p k depth : ℕ}
    (K : Packed P W u v p k depth) (eq : V=W) : Packed P V u v p k depth where
  history := K.history
  before := K.before
  head := K.head
  word := K.word
  ordered := K.ordered
  shape := eq.trans K.shape

def Packed.shift {P Q W : Pat} {u v p k depth : ℕ} (K : Packed P W u v p k depth)
    (pq : P<+:Q) (d : ℕ) : Packed Q (W.map (mapRow (sh p d))) u v (p+d) k depth where
  history := K.history.extend pq
  before := K.before.trans_le (by omega)
  head := K.head.extend pq
  word := K.word
  ordered := K.ordered
  shape := by
    calc
      W.map (mapRow (sh p d)) =
          ([core K.head.p K.head.q u v p]++rows u v p k (p+1) K.word).map
            (mapRow (sh p d)) := congrArg (List.map (mapRow (sh p d))) K.shape
      _ = _ := (shift_map u v p d K.history.addresses.2 K.before).core_and_rows
        K.history.addresses.1 K.head.p K.head.q k K.head.ordered K.head.older
        (by have := K.before; omega) (by have := K.before; omega) K.word

def Packed.remap {P Q W : Pat} {u v p k depth u' v' p' depth' : ℕ} {f : ℕ→ℕ}
    (K : Packed P W u v p k depth) (pq : P<+:Q) (M : HeadMap f u v p u' v' p')
    (newer : u<u') (gap : v'+2<p') (H : History Q u' v' depth') :
    Packed Q (W.map (mapRow f)) u' v' p' k depth' where
  history := H
  before := gap
  head := ⟨K.head.p,K.head.q,K.head.ordered,K.head.older.trans newer,K.head.read.extend pq⟩
  word := K.word
  ordered := K.ordered
  shape := by
    calc
      W.map (mapRow f) =
          ([core K.head.p K.head.q u v p]++rows u v p k (p+1) K.word).map
            (mapRow f) := congrArg (List.map (mapRow f)) K.shape
      _ = _ := M.core_and_rows K.history.addresses.1 K.head.p K.head.q k K.head.ordered
        K.head.older (by have := K.before; omega) (by omega) K.word

def Packed.rehead {P Q W : Pat} {u v p k depth u' v' p' : ℕ} {f : ℕ→ℕ}
    (K : Packed P W u v p k depth) (pq : P<+:Q) (M : HeadMap f u v p u' v' p')
    (newer : v+2<u') (order : u'<v') (gap : v'+2<p')
    (pair : (⟨v',[WideWarmExit.firstRow u v u' v',WideWarmExit.lastRow u v u' v']⟩ :
      WideArchive.Slice).Present Q) : Packed Q (W.map (mapRow f)) u' v' p' k (depth+1) :=
  K.remap pq M (by have := K.history.addresses.2; omega) gap
    (.shifted (K.history.extend pq) newer order pair)

theorem Packed.castDepth_word {P W : Pat} {u v p k depth depth' : ℕ}
    (K : Packed P W u v p k depth) (e : depth=depth') :
    (e ▸ K : Packed P W u v p k depth').word=K.word := by
  cases e
  rfl

theorem Packed.nonempty {P W : Pat} {u v p k depth : ℕ} (K : Packed P W u v p k depth) :
    W≠[] := by simp [K.shape]

theorem Packed.length_eq {P W : Pat} {u v p k depth : ℕ} (K : Packed P W u v p k depth) :
    W.length=1+span k K.word := by
  simp [K.shape,WidePacketWord.rows_length,Nat.add_comm]

theorem Packed.empty_word {P W : Pat} {u v p k depth : ℕ} (K : Packed P W u v p k depth)
    (empty : K.word=[]) : W=[core K.head.p K.head.q u v p] := by
  simp [K.shape,empty,rows]

theorem Packed.empty_core_rank {P W : Pat} {u v p k depth : ℕ} (K : Packed P W u v p k depth)
    (empty : K.word=[]) (owner : P.length+1=p) (baseP : base<+:P) {α : Ordinal.{0}} :
    HasRankRaw ((P++W)++[nodeRow p (p+1)]) α ↔ HasRankRaw P α := by
  rw [K.empty_word empty]
  exact lone_core_rank_iff K.head.read owner K.head.ordered K.head.older K.history.addresses.2
    K.before baseP

end LogicUnity.CrossRepo.WidePackedWord

#print axioms LogicUnity.CrossRepo.WidePackedWord.Packed.shift
#print axioms LogicUnity.CrossRepo.WidePackedWord.Packed.rehead
#print axioms LogicUnity.CrossRepo.WidePackedWord.Packed.empty_core_rank

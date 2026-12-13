import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArity

/-! In wider relays a return from the copied band may
stay above the original head. Its head must then come
from a strictly earlier named slot. The earlier slots
and the new relay's inputs share a single arity budget. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {K C V : Pat} {q r t z : R} {g : ℕ→ℕ} {n i : ℕ}

def earlierHeadPalette (q : R) (i : ℕ) (g : ℕ→ℕ) : List ℕ :=
  ((inputs q).take i).map (g∘act q)

private theorem named_index_dom (rq : RowAt n q) (h : i<arity q) :
    Dom q (q.1.getD i 0) :=
  fun _=>⟨_,(named rq h).2.2.2.2.2.2⟩

/-- A supported named source below a named image belongs to the earlier input palette. -/
theorem palette_anchor {x : ℕ} (row : RowAt n q)
    (h : 3≤hd q) (inc : i<arity q) (dx : Dom q x) (hx : hd q≤x)
    (before : act q x<act q (q.1.getD i 0)) :
    x∈(inputs q).take i := by
  have l := (act_ren row h).cmp dx (named_index_dom row inc) |>.mp before
  have old : x<cutLo q := l.trans (named row inc).2.1
  obtain ⟨_,e⟩ := dx old
  have hit : x∈inputs q := (((dispatch row).mp e).1.2.resolve_left (not_lt.mpr hx)).resolve_right
    old.not_ge
  obtain ⟨j,jl,e⟩ := List.getElem_of_mem hit
  have ij : i<(inputs q).length := by rwa [(lengths row).1]
  have eqI : (inputs q)[i]=q.1.getD i 0 := by
    unfold inputs
    rw [List.getElem_take,List.getD_eq_getElem _ _ (by unfold arity at inc;omega)]
  have ord : (inputs q).Pairwise (·<·) :=
    row.increasing.sublist (List.take_sublist (arity q) q.1)
  have ji : j < i := by
    by_contra! no
    rcases no.eq_or_lt with eq|lt
    · subst j
      rw [←e,eqI] at l
      exact l.false
    have gt := List.pairwise_iff_getElem.mp ord i j ij jl lt
    rw [eqI,e] at gt
    exact gt.not_ge l.le
  have inTake : j<((inputs q).take i).length := by rw [List.length_take];omega
  have found : ((inputs q).take i)[j]=x := (List.getElem_take (h:=inTake)).trans e
  exact found ▸ List.getElem_mem inTake

/-- All heads in the image band between the old head
and the image of input i came from earlier named
inputs, with no enumeration of internal moves. -/
theorem sparse_earlier_head_palette
    (row : RowAt n q) (high : 3≤hd q) (sup : OnRows (Dom q) V)
    (move : SparseMove Γ n (V.map (mapRow (act q))) g)
    (namedHead : hd q∈Γ) (idx : i<arity q)
    (anchor : Names Γ n (V.map (mapRow (act q))) (act q (q.1.getD i 0)))
    (mz : z∈V.map (mapRow (g∘act q)))
    (lo : g (hd q)≤hd z) (hi : hd z<g (act q (q.1.getD i 0))) :
    hd z∈earlierHeadPalette q i g := by
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mz
  have zero : (g∘act q) 0=0 := by
    change g (act q 0)=0
    rw [(act_ren row high).fix 0 (by decide),move.fix 0 (by decide)]
  have eq : hd (mapRow (g∘act q) u)=g (act q (hd u)) := by
    unfold hd
    rw [head_getD,head_getD]
    exact RawReplicaCompletion.mapped_getD _ _ zero _
  rw [eq] at lo hi ⊢
  have nm : Names Γ n (V.map (mapRow (act q))) (act q (hd u)) := by
    cases e : u.1 with
    | nil =>
      have sm : hd u=0 := by simp [hd,e]
      rw [sm,(act_ren row high).fix 0 (by decide)]
      exact .inl (by decide)
    | cons x tail =>
      have mem : hd u∈u.1 := by simp [hd,e]
      exact .inr (.inr (.inr ⟨mapRow (act q) u,List.mem_map_of_mem mu,List.mem_map_of_mem mem⟩))
  have dom : Dom q (hd u) := by
    cases e : u.1 with
    | nil =>
      have sm : hd u=0 := by simp [hd,e]
      rw [sm]
      exact (act_ren row high).small 0 (by decide)
    | cons x tail => exact sup _ mu _ (by simp [hd,e])
  have atHead : hd q≤hd u := by
    by_contra! before
    rw [Loose.fix row before] at nm lo
    exact lo.not_gt (move.lt nm (.inr (.inl namedHead)) before)
  have before := (move.ren.cmp nm anchor).mp hi
  exact List.mem_map_of_mem (palette_anchor row high idx dom atHead before)

/-- The non-earlier relay's own arity and the number of
possible internal earlier-head returns share the one
original input interval. In particular, beginning at
input zero leaves no internal return at/above the old
head. -/
theorem relay_arity_and_palette_budget (row : RowAt n q)
    (high : 3≤hd q) (inc : List.Pairwise (·<·) t.1)
    (fits : t.2+2≤t.1.length) (len : 3≤t.1.length)
    (head : hd q≤hd t) (moving : hd t<src t) (old : src t<cutLo q)
    (support : ∀ x∈t.1,Dom q x) :
    ∃ a b, a<b ∧ b<arity q ∧ hd t=q.1.getD a 0 ∧ src t=q.1.getD b 0 ∧
      arity t+(earlierHeadPalette q a g).toFinset.card≤b := by
  obtain ⟨a,b,ab,bl,ea,eb,_,bound⟩ :=
    non_earlier_relay_arity_interval row high inc fits len head moving old support
  have card := List.toFinset_card_le (earlierHeadPalette q a g)
  simp only [earlierHeadPalette,List.length_map,List.length_take] at card
  change (earlierHeadPalette q a g).toFinset.card≤min a (inputs q).length at card
  exact ⟨a,b,ab,bl,ea,eb,by omega⟩

/-- Every in-band earlier return not paid for by the
finite palette actually reads the old right archive.
The statement allows arbitrary supported reminting
before the relay and a fresh receiving context. -/
theorem arbitrary_width_return_palette_or_archive
    (row : RowAt n q) (high : 3≤hd q) (sup : OnRows (Dom q) V)
    (move : SparseMove Γ n (V.map (mapRow (act q))) g)
    (namedHead : hd q∈Γ) (idx : i<arity q)
    (anchor : Names Γ n (V.map (mapRow (act q))) (act q (q.1.getD i 0)))
    (v : Valid K) (placed : Valid (K++C))
    (copies : C⊆V.map (mapRow (g∘act q)))
    (rHead : hd r=g (act q (q.1.getD i 0))) (pos : 0<cutLo r)
    (mz : z∈spanRows (K++C) r) (lo : g (hd q)≤hd z) (hi : hd z<hd r) :
    hd z∈earlierHeadPalette q i g ∨ z∈K.drop (cutLo r-1) := by
  rcases List.mem_append.mp (sub_span mz) with old|new
  · have start : cutLo r≤fromEnd z.1 2 := by
      obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem mz
      obtain ⟨k,e⟩ := span_get j jl
      rw [e,(placed.rows _ k).own]
      omega
    exact .inr (Five.in_drop v old start)
  exact .inl (sparse_earlier_head_palette row high sup move namedHead idx anchor
    (copies new) lo (rHead ▸ hi))

#print axioms sparse_earlier_head_palette
#print axioms relay_arity_and_palette_budget
#print axioms arbitrary_width_return_palette_or_archive

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

import LogicUnity.TrackA.RawRank3
import Mathlib.Data.List.Infix

namespace LogicUnity.Lanes.AstraA2
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- Suitable rows of this prefix have empty completion in every extension. -/
def Stable (P : Pat) : Prop :=
  ∀ tail : Pat, ∀ r ∈ P, suitable r.1 = true → Triv (P ++ tail) r

private theorem copied_extends {p q : Pat} (h : copied p = some q) : p.dropLast <+: q := by
  unfold copied at h
  split at h
  · contradiction
  split at h
  · contradiction
  · unfold copiedWith at h
    split at h
    · contradiction
    · obtain ⟨out,_,he⟩ := Option.map_eq_some_iff.mp h
      exact ⟨out,he⟩

private theorem iter_extends {a m : ℕ} {p q : Pat} (h : Eiter a m p = some q) : p <+: q := by
  induction m generalizing p with
  | zero => obtain rfl := Option.some.inj h; exact List.prefix_rfl
  | succ m ih =>
    obtain ⟨z,hz,hq⟩ := Option.bind_eq_some_iff.mp h
    have e := copied_extends hz
    rw [List.dropLast_concat] at e
    exact e.trans (ih hq)

private theorem E_extends {p q : Pat} {m : ℕ} (h : E p m = some q) : p.dropLast <+: q := by
  unfold E at h
  split at h
  · contradiction
  · exact iter_extends h

private theorem comp_after {P q : Pat} (hp : P <+: q) {k : ℕ} (hk : P.length ≤ k) (T : List ℕ) :
    P <+: comp q (k+1) T := by
  unfold comp
  simp only [Nat.add_sub_cancel]
  split
  · exact hp
  split
  · exact hp
  · have htake : P <+: q.take k := List.prefix_take_iff.mpr ⟨hp,by omega⟩
    exact ((htake.trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans
      (List.prefix_append ..)

private theorem complete_extends {P q : Pat} (hp : P <+: q) (hs : Stable P) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k < P.length → suitable (P.getD k ([],0)).1 = true) :
    P <+: ks.foldl (fun acc k => fullcomp acc (k+1)) q := by
  induction ks generalizing q with
  | nil => exact hp
  | cons k ks ih =>
    apply ih _ (fun j hj => hks j (by simp [hj]))
    change P <+: fullcomp q (k+1)
    by_cases hk : k < P.length
    · obtain ⟨xs,rfl⟩ := hp
      have hget : (P ++ xs)[k]? = some (P.getD k ([],0)) := by
        simp [List.getElem?_append_left hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have hm : P.getD k ([],0) ∈ P := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
      rw [fullcomp_triv hget (hs xs _ hm (hks k (by simp) hk))]
      exact List.prefix_append ..
    · unfold fullcomp
      split
      · exact hp
      · exact comp_after hp (by omega) _

private theorem M_extends {P p q : Pat} (hp : P <+: p.dropLast) (hs : Stable P)
    (h : M p = some q) : P <+: q := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  have he := hp.trans (copied_extends hz)
  apply complete_extends he hs
  intro k hk hlt
  have H := (List.mem_filter.mp hk).2
  obtain ⟨t,rfl⟩ := he
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt] using H

private theorem drop_prefix {P p : Pat} (h : P <+: p) (hn : P ≠ p) : P <+: p.dropLast := by
  obtain ⟨t,rfl⟩ := h
  have ht : t ≠ [] := fun e => hn (by simp [e])
  rw [← List.dropLast_append_getLast ht,← List.append_assoc,List.dropLast_concat]
  exact List.prefix_append ..

/-- A rank of any extension witnesses existence and a lower bound for the rank of
a completion-stable prefix of length at least two. No rank-existence assumption on P. -/
theorem rank_prefix {P p : Pat} {α : Ordinal.{0}} (hs : Stable P) (hl : 2 ≤ P.length)
    (h : HasRankRaw p α) (hp : P <+: p) : ∃ β ≤ α, HasRankRaw P β := by
  induction h with
  | @zero p hc =>
    have hlen := hp.length_le
    by_cases e : P = p
    · exact ⟨0,le_rfl,e ▸ HasRankRaw.zero hc⟩
    have hne : p.length ≠ 2 := fun h2 => e (hp.eq_of_length (by omega))
    unfold Raw.case kind at hc
    simp only [if_neg hne] at hc
    repeat split at hc <;> try contradiction
  | @del p α hc hr ih =>
    by_cases e : P = p
    · exact ⟨α,le_rfl,e ▸ HasRankRaw.del hc hr⟩
    exact ih (drop_prefix hp e)
  | @succ p α hc hr ih =>
    by_cases e : P = p
    · exact ⟨_,le_rfl,e ▸ HasRankRaw.succ hc hr⟩
    obtain ⟨β,hle,hβ⟩ := ih (drop_prefix hp e)
    exact ⟨β,hle.trans (lt_add_one _).le,hβ⟩
  | @trans p q α hc hm hr ih =>
    by_cases e : P = p
    · exact ⟨α,le_rfl,e ▸ HasRankRaw.trans hc hm hr⟩
    exact ih (M_extends (drop_prefix hp e) hs hm)
  | @lim p f q hc he hr ih =>
    by_cases e : P = p
    · exact ⟨_,le_rfl,e ▸ HasRankRaw.lim f q hc he hr⟩
    obtain ⟨β,hle,hβ⟩ := ih 0 ((drop_prefix hp e).trans (E_extends (he 0)))
    exact ⟨β,hle.trans (Ordinal.le_iSup f 0),hβ⟩

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.rank_prefix

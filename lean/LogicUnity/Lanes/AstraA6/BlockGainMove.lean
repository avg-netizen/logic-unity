import LogicUnity.Lanes.AstraA2.Blocks
import LogicUnity.Lanes.AstraA2.Descent

/-! The transient move at the start of each new block in A-R51 §2(3). -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

def gainRequest (a t : ℕ) : Row × ℕ := ([a, a+1, t, t+1], 1)

private theorem row_index_lt {T : Pat} {a : ℕ} {r : Row × ℕ}
    (hrow : T[a]? = some r) : a < T.length := by
  by_contra! h
  simp [List.getElem?_eq_none h] at hrow

private theorem gainNode_stable {T : Pat} (hs : Stable T) (a : ℕ) :
    Stable (T ++ [nodeRow (a+1) (T.length+1)]) :=
  stable_append_unsuitable hs (by simp [nodeRow,suitable])

private theorem gainCopy {T : Pat} {a : ℕ} (ha : 3 ≤ a)
    (hfirst : T[a]? = some (nodeRow a (a+1)))
    (hbound : ∀ r ∈ T.drop a, ∀ x ∈ r.1, x ≤ T.length+1) :
    ∃ C : Pat, copied (T ++ [gainRequest a (T.length+1)]) = some C ∧
      T ++ [nodeRow (a+1) (T.length+1)] <+: C := by
  have halt := row_index_lt hfirst
  let t := T.length+1
  let f := Raw.sub a (a+1) (t-(a+1))
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 [a,a+1,t,t+1] 1).map
      (fun s => (s,r.2))) (T.drop a) = some ((T.drop a).map (mapRow f)) := by
    apply optMap_eq_map
    intro r hr
    have hap : ap r.1 [a,a+1,t,t+1] 1 = some (r.1.map f) := by
      apply ap_of_entries (by change ¬ (4 < 3 ∨ a+1 = 0); omega)
      intro x hx
      exact apEntry_C (by omega) (by dsimp [t]; omega) (hbound r hr x hx) (by omega)
    simp [hap, mapRow]
  have hcopy := copied_block (pre := T.take a) (mid := []) (by change 3 ≤ 4; decide)
    (by change (T.take a).length + 1 = a+1; simp [Nat.min_eq_left halt.le])
    (by change (T.drop a).length = t-(a+1); simp [t])
    (by simp [Nat.min_eq_left halt.le]; omega) hmap
  refine ⟨T ++ (T.drop a).map (mapRow f), ?_, ?_⟩
  · simpa [gainRequest,t] using hcopy
  have hhead : (T.drop a)[0]? = some (nodeRow a (a+1)) := by
    simpa only [List.getElem?_drop, Nat.add_zero, Nat.zero_add] using hfirst
  have hnode : mapRow f (nodeRow a (a+1)) = nodeRow (a+1) t := by
    rw [mapRow_nodeRow (shift_sub ha (by omega) (show a < a+1 by omega)) (by omega)]
    simp [Raw.sub,show a+1+(t-(a+1)) = t by dsimp [t]; omega]
  cases hdrop : T.drop a with
  | nil => simp [hdrop] at hhead
  | cons r rs =>
    have hr : r = nodeRow a (a+1) := by simpa [hdrop] using hhead
    exact ⟨rs.map (mapRow f), by simp [hr, hnode, List.append_assoc, t]⟩

private theorem fullcomp_after_prefix {P C : Pat} (hp : P <+: C) {k : ℕ}
    (hk : P.length ≤ k) : P <+: fullcomp C (k+1) := by
  unfold fullcomp
  simp only [Nat.add_sub_cancel]
  split
  · exact hp
  · unfold comp
    simp only [Nat.add_sub_cancel]
    split
    · exact hp
    split
    · exact hp
    · exact (List.prefix_take_iff.mpr ⟨hp,hk⟩).trans
        (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..))

private theorem completion_preserves_stable_prefix {P C q : Pat} (hc : P <+: C)
    (hs : Stable P) (hp : P <+: q) (ks : List ℕ)
    (hks : ∀ k ∈ ks, suitable (C.getD k ([],0)).1 = true) :
    P <+: ks.foldl (fun acc k => fullcomp acc (k+1)) q := by
  induction ks generalizing q with
  | nil => exact hp
  | cons k ks ih =>
    suffices h : P <+: fullcomp q (k+1) from ih h (fun j hj => hks j (by simp [hj]))
    by_cases hk : k < P.length
    · obtain ⟨xs,rfl⟩ := hp
      obtain ⟨ys,rfl⟩ := hc
      have hsuitable : suitable P[k].1 = true := by
        simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hk,List.getElem?_eq_getElem hk]
          using hks k (by simp)
      have hget : (P ++ xs)[k]? = some P[k] := by
        simp [List.getElem?_append_left hk,List.getElem?_eq_getElem hk]
      rw [fullcomp_triv hget (hs xs _ (List.getElem_mem ..) hsuitable)]
      exact List.prefix_append ..
    · exact fullcomp_after_prefix hp (by omega)

/-- The literal request copies a suffix, and its first new node survives completion. -/
theorem gainMove {T : Pat} {a : ℕ} (ha : 3 ≤ a) (hs : Stable T)
    (hfirst : T[a]? = some (nodeRow a (a+1)))
    (hbound : ∀ r ∈ T.drop a, ∀ x ∈ r.1, x ≤ T.length+1) :
    Raw.case (T ++ [gainRequest a (T.length+1)]) = .M ∧
      ∃ q : Pat, M (T ++ [gainRequest a (T.length+1)]) = some q ∧
        T ++ [nodeRow (a+1) (T.length+1)] <+: q := by
  have halt := row_index_lt hfirst
  obtain ⟨C, hc, hp⟩ := gainCopy ha hfirst hbound
  constructor
  · rw [Raw.case, if_neg (by simp [gainRequest]; omega), hc, if_neg (by simp)]
    rw [gainRequest, kind_concat (by omega)]
    simp
  · rw [M,hc]
    refine ⟨_, rfl, completion_preserves_stable_prefix hp (gainNode_stable hs a) hp _ ?_⟩
    exact fun k hk => (List.mem_filter.mp hk).2

/-- A ranked transient request bounds the rank of the stable prefix through the new node. -/
theorem gainMove_below {T : Pat} {a : ℕ} (ha : 3 ≤ a) (hs : Stable T)
    (hfirst : T[a]? = some (nodeRow a (a+1)))
    (hbound : ∀ r ∈ T.drop a, ∀ x ∈ r.1, x ≤ T.length+1) :
    Below (T ++ [nodeRow (a+1) (T.length+1)]) (T ++ [gainRequest a (T.length+1)]) := by
  intro α hr
  obtain ⟨hc,q,hm,hp⟩ := gainMove ha hs hfirst hbound
  obtain ⟨γ,hγα,hγ⟩ := below_M hc hm hr
  have halt := row_index_lt hfirst
  obtain ⟨β,hβγ,hβ⟩ := rank_prefix (gainNode_stable hs a) (by simp; omega) hγ hp
  exact ⟨β,hβγ.trans hγα,hβ⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.gainMove
#print axioms LogicUnity.Lanes.AstraA6.gainMove_below

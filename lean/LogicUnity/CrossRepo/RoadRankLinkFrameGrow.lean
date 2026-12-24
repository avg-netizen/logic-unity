import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
/-!
# The call of a pair row over a root block and any tail

`Stages.grow` computes the call of a pair row (b,c,n,n+1)/1 over a root block and further pairs. Here the pairs are replaced by any rows `W` whose entries are at most b,
equal to c, or addresses after the root block, and whose gaps end after it. The call writes the root block one level deeper, and `W` again, moved.
-/
namespace LogicUnity.CrossRepo.RoadRank.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages
open private copyMap work extend from LogicUnity.Lanes.AstraA7.Stages
open private skip from LogicUnity.Lanes.AstraA7.Packets
open private stage_support from LogicUnity.Lanes.AstraA7.OrbitAllNativeStages

/-- The entries allowed in rows after a root block that starts at c over b; k is the first address after it. -/
def RowsFit (b c k : ℕ) (W : Pat) : Prop :=
  ∀ r ∈ W, (∀ x ∈ r.1, x ≤ b ∨ x = c ∨ k ≤ x) ∧ (suitable r.1 = true → k ≤ gapHi r)

theorem RowsFit.append {b c k : ℕ} {U W : Pat} (a : RowsFit b c k U) (e : RowsFit b c k W) : RowsFit b c k (U++W) :=
  fun r h => (List.mem_append.mp h).elim (a r) (e r)

/-- The move of the entries: b goes to c, c to n, addresses from k on by n-c+1. -/
def raiseAt (b c k n x : ℕ) : ℕ := if x < b then x else if x < c then c else if x < k then x+(n-c) else x+(n-c)+1

private theorem quiet (f : ℕ → R → Row) (i : ℕ) (B : Pat) (h : ∀ m w, B[m]? = some w → suitable w.1 = true → f (i+m) w = []) :
    attach f i B = B := by
  induction B generalizing i with
  | nil => rfl
  | cons a B ih =>
    have r := ih (i+1) (fun m w e s => by rw [show i+1+m = i+(m+1) by omega]; exact h (m+1) w e s)
    by_cases s : suitable a.1 = true
    · have e := h 0 a rfl s
      rw [Nat.add_zero] at e
      simp [attach,s,e,faces,later_zero,r]
    · simp [attach,s,faces,later_zero,r]

theorem grow_tail {H W : Pat} {N : Row} {b c j n : ℕ} (hc : H.length+1 = c) (len : N.length = j+2) (lo : ∀ x ∈ N, x < b) (bc : b < c) (c3 : 3 ≤ c)
    (fit : RowsFit b c (c+j+1) W) (hn : c+(j+1+W.length) = n)
    (v : Valid (H++block N b c j 0++W++[pair b c n])) (st : Stable (H++block N b c j 0++W)) :
    Raw.case (H++block N b c j 0++W++[pair b c n]) = .M ∧
      M (H++block N b c j 0++W++[pair b c n]) =
        some (H++block N b c j 0++W++(block (N++[b]) c n (j+1) 0++W.map (mapRow (raiseAt b c (c+j+1) n)))) := by
  set Z0 := H++block N b c j 0 with hZ0
  set Z := Z0++W with hZ
  have cn : c < n := by omega
  have bl : (block N b c j 0).length = j+1 := by simp
  have z0 : Z0.length+1 = c+j+1 := by simp only [Z0,List.length_append,bl]; omega
  have zn : Z.length+1 = n := by simp only [Z,List.length_append]; omega
  have vz : Valid Z := by
    have := v.dropLast (by simp only [List.length_append,List.length_singleton]; omega)
    rwa [List.dropLast_concat] at this
  have two : 2 ≤ Z0.length := by omega
  have v0 : Valid Z0 := vz.prefix (List.prefix_of_prefix_length_le vz.starts (List.prefix_append ..) two) (List.prefix_append ..)
  have s0 : Stable Z0 := RawStableFrontier.stable_prefix vz st (List.prefix_append ..)
  let g := att b c (n-c)
  have B0 : block N b c j 0 = evens N b c j ++ [cap N b c j] := by simp [block,pairs]
  -- the copy
  have bd := RawReplicaSweep.valid_suffix_bounds vz (U := H) (B := block N b c j 0++W) (by simp only [Z,Z0,List.append_assoc]) hc
  have sz : c+(block N b c j 0++W).length = n := by rw [List.length_append,bl]; omega
  rw [sz] at bd
  have dom : ∀ r ∈ block N b c j 0++W, ∀ x ∈ r.1, x ≤ b ∨ c ≤ x := by
    intro r hr x hx
    rcases List.mem_append.mp hr with h | h
    · rcases stage_support h x hx with h | h | h
      · exact .inl (lo x h).le
      · exact .inl h.le
      · exact .inr h
    · rcases (fit r h).1 x hx with h | h | h <;> omega
  have mapB : (block N b c j 0).map (mapRow g) = evens N c n j ++ [cap N c n j] := by
    have h := copyMap (L := N) (b := b) (c := c) (j := j) (q := W.length) (n := n) bc hn lo
    have q0 (N : Row) (b c : ℕ) : block N b c j W.length = (evens N b c j ++ [cap N b c j]) ++ pairs b c (c+j+1) W.length := by simp [block]
    rw [q0,q0,List.map_append] at h
    rw [B0]
    exact (List.append_inj h (by simp [evens])).1
  have cp : copied (Z++[pair b c n]) = some (Z++(evens N c n j ++ cap N c n j :: W.map (mapRow g))) := by
    have mapok : optMap (fun r : R => (ap r.1 [b,c,n,n+1] 1).map (fun s => (s,r.2))) (block N b c j 0++W) =
        some ((block N b c j 0++W).map (mapRow g)) := by
      apply optMap_eq_map
      intro r hr
      rw [ap_pair (by omega),optMap_eq_map (g := g) (fun x hx => apEntry_pair_keep bc cn (bd r hr x hx) (dom r hr x hx))]
      rfl
    have h := copied_block (pre := H) (blk := block N b c j 0++W) (mid := []) (t := [b,c,n,n+1]) (l := 1) (by simp) hc
      (by change _ = n-c; omega) (by rw [List.length_append]; simp; omega) mapok
    rw [List.map_append,mapB] at h
    simpa only [List.append_nil,pair,Z,Z0,List.append_assoc,List.singleton_append] using h
  constructor
  · unfold Raw.case
    rw [if_neg (by simp only [List.length_append,List.length_singleton]; omega),cp,if_neg (by simp)]
    rw [pair,kind_concat (by omega)]
    simp
  -- the completion
  have el : (evens N c n j).length = j := by simp [evens]
  have p : plan Z (pair b c n) (Z.length+j) (cap N c n j) = [b] := by
    have h := work (q := 0) hc len bc c3 v0 s0 n
    dsimp only at h
    rw [← hZ0,el] at h
    have cl : cutLo (pair b c n) = c := rfl
    simp only [plan,cl,Nat.add_sub_cancel_left,(gap len c n).1,(gap len c n).2] at h ⊢
    have ins : inserted Z (N.getD (j+1) 0) c = inserted Z0 (N.getD (j+1) 0) c := (inserted_prefix v0 (List.prefix_append ..) (by omega)).symm
    have ge : Z.getD (c-1+j) ([],0) = Z0.getD (c-1+j) ([],0) := List.getD_append _ _ _ _ (by omega)
    rw [ins,ge]
    exact h
  have rest : attach (plan Z (pair b c n)) (Z.length+j+1) (W.map (mapRow g)) = W.map (mapRow g) := by
    apply quiet
    intro m w e su
    obtain ⟨r,er,rfl⟩ := List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mem := List.mem_of_getElem? er
    have sr : suitable r.1 = true := by simpa [mapRow,suitable] using su
    have ml : m < W.length := (List.getElem?_eq_some_iff.mp er).1
    have cl : cutLo (pair b c n) = c := rfl
    have at' : Z.getD (c-1+(j+1+m)) ([],0) = r := by
      rw [List.getD_append_right _ _ _ _ (by omega),show c-1+(j+1+m)-Z0.length = m by omega]
      simp [List.getD_eq_getElem?_getD,er]
    have hi := (fit r mem).2 sr
    simp only [plan,cl,show Z.length+j+1+m-Z.length = j+1+m by omega,at']
    exact if_neg (fun h => by have : gapHi r < c := h.2; omega)
  rw [M_attach v st cp,skip _ _ (inert_even len c n),attach,if_pos (awake len c n),el,p,rest]
  have ext := extend len b c n
  simp only [List.length_singleton] at ext ⊢
  have two' : (W.map (mapRow g)).map (laterRow (Z.length+j+1) 1) = W.map (mapRow (raiseAt b c (c+j+1) n)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,laterRow,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply,bump,g,att,raiseAt]
    rcases (fit r hr).1 x hx with h | h | h <;> split_ifs <;> omega
  rw [two',show Z.length+j+1 = n+j by omega]
  congr 2
  rw [show block (N++[b]) c n (j+1) 0 = evens (N++[b]) c n (j+1) ++ [cap (N++[b]) c n (j+1)] by simp [block,pairs],← ext]
  simp only [List.append_assoc]

#print axioms grow_tail
end LogicUnity.CrossRepo.RoadRank.LinkFrame

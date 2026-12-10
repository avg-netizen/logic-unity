import LogicUnity.TrackA.RawRank5

namespace LogicUnity.Lanes.AstraA.Outer
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw U5

def request (x y c a j : ℕ) : Row := [x,y,c,a,j,j+1]

/-- A copy can cross any intervening rows. The local hypotheses state its source
interval and the gap in its entries. They apply to source blocks with external K heads. -/
theorem copied_outer {pre block mid : Pat} {x y c a j : ℕ} (hxy : x < y) (hyc : y < c)
    (hca : c < a) (haj : a < j) (hy : pre.length+1 = y) (hc : block.length = c-y)
    (hsize : pre.length + block.length + mid.length ≠ 1)
    (entries : ∀ r ∈ block, ∀ v ∈ r.1, v ≤ c ∧ (v ≤ x ∨ y ≤ v)) :
    copied (pre ++ block ++ mid ++ [(request x y c a j,3)]) =
      some (pre ++ block ++ mid ++ block.map (mapRow (sub x a (j-y)))) := by
  apply copied_block (by simp [request]) hy hc hsize
  apply optMap_eq_map
  intro r hr
  have good : ¬ ((request x y c a j).length < 3+2 ∨ fromEnd (request x y c a j) (3+2) = 0) := by
    change ¬ (6 < 5 ∨ y = 0)
    omega
  rw [ap_of_entries good (fun v hv =>
    apEntry_K hxy hyc hca haj (entries r hr v hv).1 (entries r hr v hv).2)]
  rfl

/-- If the source itself starts with K, the copied head preserves its outer triple. -/
theorem preserve_source_head {p q r x y a j : ℕ} (hp : p < x) (hq : q < x) (hr : r < x)
    (hxy : x < y) (hyj : y ≤ j) :
    mapRow (sub x a (j-y)) ([p,q,r,x,y,y+1],3) = ([p,q,r,a,j,j+1],3) := by
  have hy : ¬ y < x := by omega
  have hsucc : ¬ y+1 < x := by omega
  simp [mapRow,Raw.sub,hp,hq,hr,hy,hsucc,show y ≠ x by omega,show y+1 ≠ x by omega,
    show y+(j-y)=j by omega,show y+1+(j-y)=j+1 by omega]

/-- A terminal outer K with an ordinary source and U5 earlier items. Once its
replacement lands in U5, this is its rank on raw rows. -/
theorem rank_after_outer {pre mid : Pat} {i result : U5} {x y c a j : ℕ}
    (hx : 3 ≤ x) (hxy : x < y) (hc : c = y+1+size5 i) (hca : c < a) (haj : a < j)
    (hy : pre.length+1 = y)
    (hr : Top5 result)
    (output : pre ++ (nodeRow x y :: enc5 i y x 0 (y+1)) ++ mid ++
      (nodeRow a j :: enc5 i j a 0 (j+1)) = pat5 result) :
    HasRankRaw (pre ++ (nodeRow x y :: enc5 i y x 0 (y+1)) ++ mid ++
      [(request x y c a j,3)]) (t5 result) := by
  let block := nodeRow x y :: enc5 i y x 0 (y+1)
  have hl : block.length = c-y := by simp only [block,List.length_cons,length_enc5]; omega
  have cp := copied_outer (mid := mid) hxy (by omega) hca haj hy hl (by omega)
    (block_entries5 hx hxy hc.ge)
  have rename : block.map (mapRow (sub x a (j-y))) = nodeRow a j :: enc5 i j a 0 (j+1) := by
    dsimp only [block]
    rw [block_map5 hx hxy (by omega),show y+(j-y)=j by omega]
  rw [rename,output] at cp
  apply HasRankRaw.trans _ (M_of_triv cp (good_pat5 hr.ok)) (raw_theorem_J5 hr)
  unfold Raw.case
  rw [if_neg (by simp only [List.length_append,List.length_singleton]; omega),cp,if_neg (by simp)]
  rw [kind_concat (by simp only [List.length_append]; omega)]
  simp [request,show x ≠ 0 by omega]

end LogicUnity.Lanes.AstraA.Outer

#print axioms LogicUnity.Lanes.AstraA.Outer.copied_outer
#print axioms LogicUnity.Lanes.AstraA.Outer.preserve_source_head
#print axioms LogicUnity.Lanes.AstraA.Outer.rank_after_outer

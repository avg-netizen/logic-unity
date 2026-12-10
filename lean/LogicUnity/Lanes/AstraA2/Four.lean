import LogicUnity.Lanes.AstraA2.Flat
import LogicUnity.Lanes.AstraA2.Endpoint

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- One marker at a variable index with d bare local K children. The unit triple stays fixed. -/
def markerRun (x y c a : ℕ) : ℕ → Pat
  | 0 => [([x,y,c,a,a+1],2)]
  | d+1 => markerRun x y c a d ++ [([x,y,c,a,a+1+d,a+1+d+1],3)]

private theorem marker_heads (x y c a d : ℕ) : markerRun x y c a d =
    [([x,y,c,a,a+1],2)] ++ CopyChild.heads [x,y,c,a] 3 (a+1) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [markerRun,ih,CopyChild.heads,← List.append_assoc]; rfl

def markerLayout (x y c d : ℕ) (hxy : x < y) (hyc : y < c) : Layout where
  floor := c+1
  width := 1+d
  pos := by omega
  atRow a := markerRun x y c a d
  len a _ := by
    induction d with
    | zero => rfl
    | succ n ih => simp [markerRun,ih]; omega
  bound a h r hr v hv := by
    induction d with
    | zero =>
      obtain rfl := List.mem_singleton.mp hr
      simp at hv; omega
    | succ n ih =>
      rcases List.mem_append.mp hr with h | h
      · have := ih h; omega
      · obtain rfl := List.mem_singleton.mp h; simp at hv; omega
  move p j δ hp hj := by
    have ext (v : ℕ) (h : v ≤ c) : sh p δ v = v := if_pos (by omega)
    have loc (k : ℕ) : sh p δ (j+k) = j+δ+k := by rw [sh,if_neg (by omega)]; omega
    have loc0 : sh p δ j = j+δ := loc 0
    induction d with
    | zero =>
      simp only [markerRun,List.map_cons,List.map_nil,mapRow,ext x (by omega),ext y (by omega),
        ext c le_rfl,loc0,loc]
    | succ n ih =>
      simp only [markerRun,List.map_append,ih,List.map_cons,List.map_nil,mapRow,ext x (by omega),
        ext y (by omega),ext c le_rfl,loc0,Nat.add_assoc,loc]

namespace Flat.Site

/-- A childless owner: one E step family duplicates the entire remaining marker. -/
theorem E_empty (s : Flat.Site) (hi : s.items = .nil) (hk : s.kids = .nil) (d m : ℕ) :
    let P := pat5 (atSite s.roots s.items s.forest)
    let b := markerLayout s.x s.y s.c d (by simp [y]) (by dsimp [c]; omega)
    E (s.replacement d) m = some (P ++ b.blocks s.a (2^m)) := by
  let P := pat5 (atSite s.roots s.items s.forest)
  let b := markerLayout s.x s.y s.c d (by simp [y]) (by dsimp [c]; omega)
  have hlen : P.length+1 = s.a := by
    simp [P,a,c,y,x,pat5,length_enc5,atSite,size5,base]; omega
  have e : s.replacement d = (P ++ b.atRow s.a) ++ [nodeRow s.a (s.firstK+d)] := by
    change s.replacement d = (P ++ markerRun _ _ _ _ d) ++ _
    rw [marker_heads]
    simp [replacement,rows,stem,atSite,P,pat5,enc5,size5,runK,firstK,a,c,y,x,hk,hi,List.append_assoc]
  dsimp only
  rw [e]
  exact b.E_leaf hlen (by change s.c+1 ≤ s.a; dsimp [a]; omega)
    (by dsimp [a,c,y,x]; omega) _ _

/-- If the materialized owner's items end in an ordinary leaf, E duplicates the
materialized child with that leaf removed, leaving every earlier K untouched. -/
theorem E_owner_succ (s : Flat.Site) {u : U5} (hi : s.items = .child u .nil) (d m : ℕ) :
    let j := s.firstK+d
    E (s.replacement d) m = some (s.rows d ++ enc5 (rep5 (2^m) .nil u) s.a s.c 0 j) := by
  let j := s.firstK+d
  let child : U5 := .child .nil (.child u .nil)
  have hu : Wf5 u := by have H := s.items_ok; rw [hi] at H; cases H; assumption
  have ok : Ok child := .child .nil (.child ((wf5_ok _).1 hu) .nil)
  have lim : Lim5 child := ⟨by simp, rfl⟩
  have hlen : (s.rows d).length+1 = j := by
    have H := s.stem_length
    simp [rows,s.length_run,j]; omega
  have E := E_enc5 m child (Or.inl ok) lim s.a s.c 0 j (s.rows d) hlen
    (by dsimp [j,firstK,a,c,y,x]; omega) (by dsimp [j,firstK]; omega)
    (by dsimp [j,firstK,a]; omega) (by dsimp [j,firstK]; omega)
  simpa only [child,E5, replacement,hi,enc5,size5,Nat.add_zero,List.nil_append,j] using E

end Flat.Site

theorem flat_four_lower {α : O} (h : HasRankRaw (CopyChild.flat 4) α) : ownerLimit*2 ≤ α := by
  let P := CopyChild.flat 3
  obtain ⟨β,_,hp⟩ := below_prefix (p := P) (stable_of_local (by decide)) (by decide)
    (q := CopyChild.flat 4) (by decide) h
  have low := flat_three_lower hp
  have cert : Below (P ++ ownerLeaf 10) (CopyChild.flat 4) :=
    run_sound (ss := climb 10 ++ [.expand 0] ++ toOwnerLeaf 16) (by decide)
  obtain ⟨γ,hγ,hq⟩ := cert h
  have H := rank_ownerLeaf (R := P.drop 2) (α := β) (a := 10) (by decide)
    (stable_of_local (by decide)) (by exact hp)
  have hr : HasRankRaw (P ++ ownerLeaf 10) (β+ownerLimit) := H
  rw [hasRankRaw_unique hq hr] at hγ
  rw [show (2 : O) = 1+1 by norm_num,mul_add_one,mul_one]
  exact (add_le_add low le_rfl).trans hγ

theorem child_four_lower {α : O} (h : HasRankRaw copyWithChild α) : ownerLimit*2 ≤ α := by
  obtain ⟨β,hβ,hr⟩ := below_E 1 (by decide : Raw.case copyWithChild = .limit) (CopyChild.E_child 2) h
  exact (flat_four_lower hr).trans hβ

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.Flat.Site.E_empty
#print axioms LogicUnity.Lanes.AstraA2.Flat.Site.E_owner_succ
#print axioms LogicUnity.Lanes.AstraA2.flat_four_lower
#print axioms LogicUnity.Lanes.AstraA2.child_four_lower

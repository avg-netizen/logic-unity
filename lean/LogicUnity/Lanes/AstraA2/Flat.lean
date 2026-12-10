import LogicUnity.Lanes.AstraA2.Several

namespace LogicUnity.Lanes.AstraA2.Flat
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- The U5 site up to its marker and ordinary initial children, with the K run stored separately. -/
structure Site where
  roots : U5
  items : U5
  forest : U5
  kids : U5
  roots_ok : Top5 roots
  items_ok : Wf5 items
  forest_ok : WfF5 forest
  kids_ok : Kids5 kids

namespace Site
variable (s : Site)
def x := 3 + size5 s.roots
def y := s.x+1
def c := s.y+1+size5 s.items
def a := s.c+1+size5 s.forest
def firstK := s.a+1+size5 s.kids

def pre := pat5 s.roots ++ [nodeRow 0 s.x]
def source := nodeRow s.x s.y :: enc5 s.items s.y s.x 0 (s.y+1)
def middle : Pat := ([s.x,s.y,s.c,s.c+1],1) :: (enc5 s.forest s.c s.x s.y (s.c+1) ++
    ([s.x,s.y,s.c,s.a,s.a+1],2) :: enc5 s.kids s.a s.c 0 (s.a+1))

def stem := pat5 (atSite s.roots s.items (.tr s.forest s.kids))
def runK (d : ℕ) := CopyChild.heads [s.x,s.y,s.c,s.a] 3 s.firstK d
def rows (d : ℕ) := s.stem ++ s.runK d
def replacement (d : ℕ) := let j := s.firstK+d
  s.rows d ++ nodeRow s.a j :: enc5 s.items j s.a 0 (j+1)

theorem stem_split : s.stem = s.pre ++ s.source ++ s.middle := by
  simp [stem,pre,source,middle,atSite,pat5,enc5,size5,x,y,c,a,List.append_assoc]
theorem stem_length : s.stem.length+1 = s.firstK := by
  simp [stem,pat5,atSite,length_enc5,size5,base,firstK,a,c,y,x]; omega
theorem length_run (d : ℕ) : (s.runK d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => change (s.runK d ++ [_]).length = _; simp [ih]
theorem rows_succ (d : ℕ) : s.rows (d+1) = s.rows d ++ [(Outer.request s.x s.y s.c s.a (s.firstK+d),3)] := by
  simp [rows,runK,CopyChild.heads,Outer.request,List.append_assoc]

private theorem stable_stem : Stable s.stem := by
  have h := stable_graft (R := []) (stable_of_local (by decide))
    (atSite_top s.roots_ok s.items_ok (WfF5.tr s.forest_ok s.kids_ok))
  simpa [stem,pat5,graft,base] using h

theorem stable_rows (d : ℕ) : Stable (s.rows d) := by
  induction d with
  | zero => simpa [rows,runK,CopyChild.heads] using s.stable_stem
  | succ d ih => rw [rows_succ]; exact stable_append_unsuitable ih (by simp [Outer.request,suitable])

theorem copied_rows (d : ℕ) : copied (s.rows (d+1)) = some (s.replacement d) := by
  let j := s.firstK+d
  have hx : 3 ≤ s.x := by simp [x]
  have hxy : s.x < s.y := by simp [y]
  have hyc : s.y < s.c := by dsimp [c]; omega
  have hca : s.c < s.a := by dsimp [a]; omega
  have haj : s.a < j := by dsimp [j,firstK]; omega
  have len : s.pre.length+1 = s.y := by simp [pre,y,x,pat5,length_enc5,base]; omega
  have h := Outer.copied_outer (pre := s.pre) (block := s.source) (mid := s.middle ++ s.runK d)
    hxy hyc hca haj len (by simp [source,length_enc5,c]; omega) (by omega)
    (block_entries5 hx hxy (show s.y+1+size5 s.items ≤ s.c from le_rfl))
  have mapped := block_map5 (init := s.items) (d := j-s.y) hx hxy hca.ne_zero
  rw [show s.y+(j-s.y) = j by omega] at mapped
  rw [show s.source.map _ = _ from mapped] at h
  rw [rows_succ]
  simpa only [replacement,rows,stem_split,List.append_assoc,j] using h

theorem M_rows (d : ℕ) : M (s.rows (d+1)) = some (s.replacement d) := by
  apply M_of_triv (s.copied_rows d)
  let j := s.firstK+d
  let front := s.rows d ++ [nodeRow s.a j]
  let R := (enc5 (atSite s.roots s.items (.tr s.forest s.kids)) 0 0 0 3 ++ s.runK d) ++ [nodeRow s.a j]
  have fe : base ++ R = front := by simp [R,front,rows,stem,pat5,List.append_assoc]
  have hlen : front.length+1 = j+1 := by
    have H := s.stem_length
    simp [front,rows,j,s.length_run]; omega
  have ha : s.a < j+1 := by dsimp [j,firstK]; omega
  have st : Stable front := stable_append_unsuitable (s.stable_rows d)
    (by simp [nodeRow,suitable,a])
  let tail := enc5 s.items j s.a 0 (j+1)
  have re : s.replacement d = front ++ tail := by simp [replacement,front,tail,j,List.append_assoc]
  intro r hr hs
  rw [re] at hr ⊢
  rcases List.mem_append.mp hr with h | h
  · exact st tail r h hs
  · have t := (triv_enc5 s.items).1 ((wf5_ok _).1 s.items_ok) R [] j s.a (j+1)
      (fe ▸ hlen) (by omega) r h hs
    simpa only [List.append_nil,fe] using t

theorem rank_iff_replacement (d : ℕ) (α : O) :
    HasRankRaw (s.rows (d+1)) α ↔ HasRankRaw (s.replacement d) α := by
  have hc : Raw.case (s.rows (d+1)) = .M := by
    rw [Raw.case,if_neg (by rw [rows_succ,rows]; simp [stem,pat5,base]),s.copied_rows,
      if_neg (Option.some_ne_none _),rows_succ,kind_concat (by simp [rows,stem,pat5,base])]
    simp [Outer.request,x]
  constructor
  · intro h
    cases h with
    | zero e | del e _ | succ e _ | lim _ _ e _ _ => rw [hc] at e; cases e
    | trans _ e hr => exact Option.some.inj (e.symm.trans (s.M_rows d)) ▸ hr
  · exact HasRankRaw.trans hc (s.M_rows d)

theorem two_empty (h : s.items = .nil) : HasRankRaw (s.rows 2) siblingOrdinal := by
  apply (s.rank_iff_replacement 1 _).2
  have e : s.replacement 1 = tailPat s.roots s.items s.forest s.kids := by
    simp [replacement,rows,stem,atSite,tailPat,pat5,enc5,size5,runK,CopyChild.heads,
      firstK,a,c,y,x,markerIndex,h,length_enc5,base,List.append_assoc]
    congr 1 <;> omega
  rw [e]
  exact raw_tail_exact s.roots_ok s.items_ok s.forest_ok s.kids_ok

end Site
end LogicUnity.Lanes.AstraA2.Flat

#print axioms LogicUnity.Lanes.AstraA2.Flat.Site.M_rows
#print axioms LogicUnity.Lanes.AstraA2.Flat.Site.rank_iff_replacement
#print axioms LogicUnity.Lanes.AstraA2.Flat.Site.two_empty

import LogicUnity.Lanes.AstraA9.Completion
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw
variable {P Q H B D : Pat} {r : R} {a : Key} {x y z i j k n m t : ℕ}

theorem Live.edgeCut (p : Book P) (l : Live P (.link x y)) (v : Live P a)
    (s : a.onNames (twoDom x y z)) (d : P.length+1=z) :
    a.endAt<x ∨ a = .aim x ∨ a = .aim y ∨ a = .link x y := by
  have h := v.le
  have dom : twoDom x y z a.endAt := by
    cases a with
    | link => exact s.2
    | level => exact s.2.2
    | aim => exact s
  obtain ⟨U,b,c,f,V,rfl,e,_,w,_,_,_⟩ := l.edgeInfo p
  have xy := (l.edgeOrd p).2
  have le : a.endAt ≤ (U++[w6 b c f x y]).length := by
    simp only [List.length_append,List.length_singleton]
    unfold twoDom at dom; omega
  rcases (v.split le).1.last with ⟨born,eq⟩|⟨_,bd⟩
  · cases born <;> simp
  · change a.bound ≤ x at bd
    cases a <;> simp [Key.bound,Key.endAt] at bd ⊢ <;> omega

/-- At the entry, only five supported keys can end at or above x.
The older node at y has already closed every link or level ending at x. -/
theorem Live.levelCut (p : Book (H++[w4 x y z])) (d : H.length+1=z)
    (l : Live (H++[w4 x y z]) (.level x y z)) (v : Live (H++[w4 x y z]) a)
    (s : a.onNames (twoDom x y z)) :
    a.endAt<x ∨ a = .aim x ∨ a = .aim y ∨ a = .link x y ∨
      a = .aim z ∨ a = .level x y z := by
  by_cases h : z<3
  · have u := v.le
    simp at u
    have eq := v.baseCases p (by omega)
    cases l.baseCases p h
    simp [eq]
  obtain ⟨b,t⟩ := p.unsnoc (by omega)
  rcases v.last with ⟨g,_⟩|⟨v',_⟩
  · cases g <;> simp
  have edge : Live H (.link x y) := by
    rcases l.last with ⟨g,_⟩|⟨g,_⟩
    · cases g with
      | base => omega
      | entry pt =>
        cases t with
        | entry _ u => exact u
        | pair _ u => exact (u.noPoints b pt).elim
    · have : z ≤ H.length := g.le; omega
  rcases edge.edgeCut b v' s d with u|u|u|u <;> simp [u]

theorem cap_sim (p : Book (H++[w4 x y z])) (d : H.length+1=z)
    (l : Live (H++[w4 x y z]) (.level x y z))
    (g : High (z+1) B) (e : (H++[w4 x y z]++B).length+1=i)
    (n : ℕ) :
    Sim (H++[w4 x y z]) (frame (H++[w4 x y z]++B) x y z i++[w4 i (i+1) (i+2)])
      (twoDom x y z) (double x y z i) n := by
  have ⟨xy,yz⟩ := l.ord p
  have zi : z < i := by simp at e; omega
  let U := H++[w4 x y z]++B
  let F := frame U x y z i
  have len : F.length+1=i+2 := by simp only [F,frame,U,List.length_append,List.length_singleton] at e ⊢; omega
  have edge : Live F (.link i (i+1)) :=
    .fresh (by change (U++[w5 x y z i]).length+1=i+1; simp only [U,List.length_append,List.length_singleton] at e ⊢; omega) .edge
  have ax : double x y z i x=i := by simp [double,xy.ne,xy.trans yz]
  have ay : double x y z i y=i+1 := by simp [double,not_lt.mpr xy.le]
  have az : double x y z i z=i+2 := by
    unfold double; split_ifs <;> omega
  intro a v s _
  rcases Live.levelCut p d l v s with low|rfl|rfl|rfl|rfl|rfl
  · rw [Key.fixed (v.bounds p).2.2 (by intro k hk; unfold double; rw [if_pos (by omega)])]
    have bd : a.bound ≤ z+1 := by
      cases a <;> simp only [Key.bound,Key.endAt] at low ⊢ <;> omega
    unfold frame
    apply Live.add
    · apply Live.add
      · exact (v.more (g.mono bd)).add (show a.bound ≤ i by omega)
      · change a.bound ≤ i; omega
    · change a.bound ≤ i+2; omega
  · simp only [Key.rename,ax]
    have root : Live (U++[w5 x y z i]) (.aim i) := .fresh e .root
    exact (root.add (r:=w6 x y z i (i+1)) (show i ≤ i by omega)).add (show i ≤ i+2 by omega)
  · simp only [Key.rename,ay]
    exact (Live.fresh (by simp only [Key.endAt,List.length_append,List.length_singleton] at e ⊢; omega) .node).add (show i+1 ≤ i+2 by omega)
  · simp only [Key.rename,ax,ay]
    exact edge.add le_rfl
  · simp only [Key.rename,az]
    exact .fresh len (.start edge.points)
  · simp only [Key.rename,ax,ay,az]
    exact .fresh len (.entry edge.points)

theorem cap_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i)
    (s : Supports (twoDom x y z) (span (frame P x y z i) z i)) :
    Book (frame P x y z i++(span (frame P x y z i) z i).map (mapRow (double x y z i))) := by
  have ⟨xy,yz⟩ := l.ord p
  have zi : z < i := by have : z ≤ P.length := l.le; omega
  obtain ⟨H,B,rfl,d⟩ := p.member (l.entryRow p)
  change H.length+1=z at d
  have eq : span (frame (H++[w4 x y z]++B) x y z i) z i = [w4 x y z]++B := by
    unfold frame
    rw [List.append_assoc _ [w5 x y z i],List.append_assoc H [w4 x y z]]
    apply span_eq d
    simp at e ⊢; omega
  rw [eq] at s ⊢
  have b := p.pre (List.prefix_append _ B) (by simp; omega)
  obtain ⟨v,g⟩ := l.split (by simp [Key.endAt,d])
  have q := frame_book p l e
  have le : Live (frame (H++[w4 x y z]++B) x y z i) (.link i (i+1)) :=
    .fresh (by simp only [Key.endAt,List.length_append,List.length_singleton] at e ⊢; omega) .edge
  have a : mapRow (double x y z i) (w4 x y z)=w4 i (i+1) (i+2) := by
    simp [mapRow,w4,double,xy.ne,xy.trans yz,not_lt.mpr xy.le,not_lt.mpr (xy.trans yz).le,
      yz.ne',show ¬ z+1<x by omega,show z+1≠y by omega]
    omega
  rw [List.map_append,List.map_singleton,a,← List.append_assoc]
  refine replay (S:=twoDom x y z) b (q.snoc (.entry (by simp only [frame,List.length_append,List.length_singleton] at e ⊢; omega) le)) p
    (fun t m => s t (by simp [m])) ?_ ?_ ?_
  · intro a ha b hb lt
    change twoDom x y z a at ha
    change twoDom x y z b at hb
    unfold twoDom at ha hb
    unfold double; split_ifs <;> omega
  · intro n
    simp only [frame,List.length_append,List.length_singleton] at e ⊢
    unfold double; split_ifs <;> omega
  intro r D _
  refine ⟨cap_sim b d v g e _,?_⟩
  rintro a j _ _ ⟨U,f,h,bad⟩
  simp [w4,w5] at bad

theorem M_w7 (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i)
    (c : Raw.case (frame P x y z i++[w7 x y z i]) = .M) :
    let F := frame P x y z i
    let Q := F++(span F z i).map (mapRow (double x y z i))
    M (F++[w7 x y z i])=some Q ∧ Book Q := by
  have h := l.ord p
  have zi : z < i := by have : z ≤ P.length := l.le; omega
  obtain ⟨s,cp⟩ := copy_rule (act7 h.1 h.2 zi) (i:=z) (j:=i) rfl rfl
    (by omega) (by simp only [frame,List.length_append,List.length_singleton] at e ⊢; omega) c
  exact (cap_book p l e s).finish cp
end LogicUnity.Lanes.AstraA9

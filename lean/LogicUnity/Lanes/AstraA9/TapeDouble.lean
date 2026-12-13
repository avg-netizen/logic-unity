import LogicUnity.Lanes.AstraA9.TapeSingle
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
variable {P Q H B D : Pat} {r : R} {a : Key} {x y z i j k n m t : ℕ}

theorem Live.edgeCut (p : Book P) (l : Live P (.link x y)) (v : Live P a)
    (dom : twoDom x y z a.endAt) (d : P.length+1=z) :
    a.endAt<x ∨ a = .aim x ∨ a = .aim y ∨ a = .link x y := by
  have h := v.le
  obtain ⟨U,b,c,f,V,rfl,e,_,w,_,_,_⟩ := l.edgeInfo p
  have xy := (l.edgeOrd p).2
  have le : a.endAt ≤ (U++[w6 b c f x y]).length := by
    simp only [List.length_append,List.length_singleton]
    unfold twoDom at dom; omega
  rcases (v.split le).1.last with ⟨born,eq⟩|⟨_,bd⟩
  · cases born <;> simp
  · change a.bound ≤ x at bd
    cases a <;> simp [Key.bound,Key.endAt] at bd ⊢ <;> omega


def place (x y z h b k v : ℕ) :=
  if v<x then v else if v=y then b else if v<z then h else k+v-z

variable {h b : ℕ}

theorem Live.aims (p : Book P) (l : Live P (.link h b)) :
    Live P (.aim h) ∧ Live P (.aim b) := by
  have hb := (l.edgeOrd p).2
  obtain ⟨U,u,v,w,D,rfl,e,g,_,_,_,t⟩ := l.edgeInfo p
  exact ⟨(t.add (r:=w6 u v w h b) (show h≤h from le_rfl)).more (g.mono (show h≤b+1 by omega)),
    (Live.fresh (r:=w6 u v w h b) e .node).more (g.mono (show b≤b+1 by omega))⟩

theorem Live.door (p : Book P) (l : Live P (.level x y z)) :
    ∃ H r B, P=H++[r]++B ∧ H.length+1=z ∧ High (z+1) B ∧ Entry x y z r ∧
      (z=2 ∨ Book H ∧ Live H (.link x y)) := by
  rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨H,B,r,q,d,g,u,v,w⟩
  · obtain ⟨B,rfl⟩ := p.starts
    exact ⟨[([0,1,2],1)],_,B,rfl,rfl,(l.split (by decide)).2,.four,.inl rfl⟩
  exact ⟨H,r,B,q,d,g,w,.inr ⟨u,v⟩⟩

theorem double_book (p : Book P) (l : Live P (.level x y z))
    (v : Live P (.link h b)) (zh : z<h) (zi : z< i)
    (e : P.length+1=k) (s : Supports (twoDom x y z) (span P z i)) :
    Dry x z (span P z i) ∧ Book (P++(span P z i).map (mapRow (place x y z h b k))) := by
  have ⟨xy,yz⟩ := l.ord p
  have hb := (v.edgeOrd p).2
  have bk : b<k := by have : b≤P.length := v.le; omega
  obtain ⟨H,r,B,rfl,d,g,ent,old⟩ := l.door p
  let P := H++[r]++B
  let f := place x y z h b k
  have sz : (H++[r]).length=z := by simp [d]
  have q := p.pre (List.prefix_append (H++[r]) B) (by omega)
  have first := l.split (by exact sz.ge)
  have ax : f x=h := by simp [f,place,xy.ne,xy.trans yz]
  have ay : f y=b := by simp [f,place,not_lt.mpr xy.le]
  have sh : ∀ n, f (H.length+1+n)=P.length+1+n := by
    intro n
    change P.length+1=k at e
    unfold f place; split_ifs <;> omega
  have az : f z=k := by simpa only [d,Nat.add_zero,P,e] using sh 0
  have mono : StrictMonoOn f {u | twoDom x y z u} := by
    intro u hu w hw lt
    change twoDom x y z u at hu
    change twoDom x y z w at hw
    unfold twoDom at hu hw
    unfold f place; split_ifs <;> omega
  let T := B.take (i-z-1)
  have eq : span P z i = [r]++T := by
    unfold span P T
    rw [show z-1=H.length by omega,List.append_assoc,List.drop_left,
      show i-z=i-z-1+1 by omega,List.singleton_append,List.take_succ_cons,Nat.add_sub_cancel]; rfl
  change Supports _ (span P z i) at s
  change Dry _ _ (span P z i) ∧ Book (P++(span P z i).map (mapRow f))
  rw [eq] at s ⊢
  have pre : T <+: B := List.take_prefix ..
  have sub := p.pre ((List.prefix_append_right_inj (H++[r])).mpr pre)
    (by rw [List.length_append,sz]; omega)
  have sup : Supports (twoDom x y z) T := fun t m=>s _ (by simp [m])
  constructor
  · have clear : Clear x z (twoDom x y z) (H++[r]) := by
      constructor
      · intro u v w t dom
        by_cases le : z≤w
        · exact .inr le
        have t' := (t.split (show w≤H.length by omega)).1
        rcases old with low|⟨u',link⟩
        · cases t.baseCases q (by change w<3;omega); omega
        rcases link.edgeCut u' t' dom d with low|bad|bad|bad
        · exact .inl low
        all_goals contradiction
      intro u w t lt
      have : w≤(H++[r]).length := t.le
      omega
    intro t m su
    rcases List.mem_append.mp m with m|m
    · obtain rfl := List.mem_singleton.mp m
      cases ent <;> simp [suitable,w4,face] at su
    exact clear.dry q sub sz.ge (fun u m=>g _ (pre.sublist.subset m)) sup _ m su
  have start : Book (P++[mapRow f r]) ∧
      Sim (H++[r]) (P++[mapRow f r]) (twoDom x y z) f (H.length+2) := by
    rcases old with low|⟨u,link⟩
    · have t := first.1
      have zz := t.baseCases q (show z<3 by omega)
      cases zz
      have rr : r=w4 0 1 2 := by
        have u := q.starts.eq_of_length (show base.length=(H++[r]).length by change 2=_;omega)
        exact (List.append_singleton_inj.mp
          (show [([0,1,2],1)]++[w4 0 1 2]=H++[r] from u)).2.symm
      have eq' : mapRow f r=w4 h b k := by
        have ak := sh 1
        rw [d,show P.length+1=k from e] at ak
        simp [rr,mapRow,w4,ax,ay,az,show f 3=k+1 from ak]
      rw [eq']
      refine ⟨p.snoc (.entry e v),?_⟩
      intro A t _ _
      have le := t.le
      cases t.baseCases q (by omega)
      simp only [Key.rename,ax,ay,az]
      exact Live.fresh e (.entry v.points)
    have line := (q.unsnoc u.size).2
    refine Sim.step u p line (s r (by simp)) mono (sh 0) (sh 1) ?_ ?_
    · intro A t onA _
      have dom : twoDom x y z A.endAt := by
        cases A with
        | link => exact onA.2
        | level => exact onA.2.2
        | aim => exact onA
      rcases link.edgeCut u t dom d with lo|rfl|rfl|rfl
      · rw [Key.fixed (t.bounds u).2.2 (by intro n hn; unfold f place; rw [if_pos (by omega)])]
        have bd : A.bound≤z := by
          cases A <;> simp only [Key.bound,Key.endAt] at lo ⊢ <;> omega
        have gr : gate r=z := by cases ent <;> rfl
        exact (t.add (gr.symm ▸ bd)).more (g.mono (by omega))
      · simp only [Key.rename,ax]; exact (v.aims p).1
      · simp only [Key.rename,ay]; exact (v.aims p).2
      · simp only [Key.rename,ax,ay]; exact v
    · rintro u' w eq' _ last
      cases ent with
      | eight => simp [face,w4] at eq'
      | four =>
        simp [w4] at eq'
        obtain ⟨rfl,rfl,_⟩ := eq'
        exact (last.noPoints u link.points).elim
  rw [List.map_append,List.map_singleton,←List.append_assoc]
  refine replay q start.1 sub sup mono ?_ ?_
  · intro n
    simpa only [List.length_append,List.length_singleton,Nat.add_assoc] using sh (1+n)
  intro t D _
  refine ⟨fun A l s _ => start.2 _ l s (by
    have := (l.bounds q).2.1; simp at this;omega),?_⟩
  rintro u w _ _ ⟨Y,u',v',bad⟩
  have := (List.append_singleton_inj.mp bad).2
  cases ent <;> simp [w4,w5,face] at this

end LogicUnity.Lanes.AstraA9.Tape

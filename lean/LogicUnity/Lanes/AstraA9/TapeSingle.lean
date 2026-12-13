import LogicUnity.Lanes.AstraA9.TapeGaps
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
variable {P Q H B D : Pat} {r : R} {a : Key} {x y z i j k n m t : ℕ}

/-- The interval starts at the node at y. Its first gate is x, so
all transferred facts except the aim x end strictly below x. -/
theorem single_book (p : Book P) (q : Book (P++D)) (l : Live P (.link x y))
    (d : High y D) (v : Live (P++D) (.aim t)) (h : y ≤ t)
    (e : P.length+1=z) (u : (P++D).length+1=k)
    (s : Supports (oneDom x y) (span (P++D) y z)) :
    Dry x y (span (P++D) y z) ∧
    Book ((P++D)++(span (P++D) y z).map (mapRow (single x y t k))) := by
  have xy := (l.edgeOrd p).2
  have tk : t < k := by have : t ≤ (P++D).length := v.le; omega
  obtain ⟨U,a,b,c,V,rfl,E,g,w,_,_,_⟩ := l.edgeInfo p
  let R := w6 a b c x y
  have eq : span (U++[R]++V++D) y z = [R]++V := by
    rw [List.append_assoc U [R] V]
    apply span_eq E
    simp at e ⊢; omega
  rw [eq] at s ⊢
  constructor
  · have start : Clear x y (oneDom x y) (U++[R]) := by
      constructor
      · intro u v z t _
        rcases t.last with ⟨b,_⟩|⟨_,h⟩
        · unfold R at b; cases b
        exact .inl (show z+1≤x from h)
      intro h b t lt
      have le : b≤(U++[R]).length := t.le
      simp only [List.length_append,List.length_singleton] at le
      change U.length+1=y at E
      omega
    have b := p.pre (List.prefix_append (U++[R]) V) (by have := w.size; simp; omega)
    have free := start.dry b p (by change U.length+1=y at E; simp [E]) g (fun t m=>s _ (by simp [m]))
    intro r m su
    rcases List.mem_append.mp m with m|m
    · obtain rfl := List.mem_singleton.mp m
      simp [R,w6,suitable] at su
    exact free _ m su
  rw [List.append_assoc U [R] V] at p
  refine replay w q p s ?_ ?_ ?_
  · intro a ha b hb lt
    change oneDom x y a at ha
    change oneDom x y b at hb
    unfold oneDom at ha hb
    unfold single; split_ifs <;> omega
  · intro n
    unfold single; split_ifs <;> omega
  rintro r D' eq'
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq'
  constructor
  · intro A live support hA
    change A.bound ≤ x at hA
    by_cases low : A.endAt < x
    · rw [Key.fixed (live.bounds w).2.2 (by
        intro n hn; unfold single; rw [if_pos (by omega)])]
      exact ((live.add (r:=R) hA).more (g.mono (by omega))).more (d.mono (by omega))
    · cases A <;> simp only [Key.endAt,Key.bound] at low hA
      · omega
      · omega
      · rename_i j
        have : j=x := by omega
        subst j
        simpa [Key.rename,single,xy] using v
  · intro z i bad
    simp [R,w6,w4] at bad

theorem M_entry (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (st : Stable P) (v₀ : Valid (P++[w4 x y k]))
    (c : Raw.case (P++[w4 x y k]) = .M) :
    let Q := P++(span P y k).map (mapRow (single x y y k))
    M (P++[w4 x y k])=some Q ∧ Book Q ∧ copied (P++[w4 x y k])=some Q := by
  have h := l.edgeOrd p
  have d : y ≤ P.length := l.le
  obtain ⟨s,cp⟩ := copy_rule (act4 h.2 (show y<k by omega)) (i:=y) (j:=k) rfl rfl
    (by omega) e.ge c
  suffices u : Dry x y (span P y k) ∧ Book (P++(span P y k).map (mapRow (single x y y k))) from
    ⟨u.1.finish v₀ st rfl rfl rfl cp,u.2,cp⟩
  have aim : Live P (.aim y) := by
    obtain ⟨U,a,b,c,V,rfl,E,g,_⟩ := l.edgeInfo p
    exact (Live.fresh E .node).more (g.mono (show y ≤ y+1 by omega))
  simpa using single_book (D:=[]) p (by simpa) l (by simp [High])
    (by simpa using aim : Live (P++[]) (.aim y)) le_rfl e (by simpa) (by simpa)

theorem level_single (p : Book P) (l : Live P (.level x y z)) (pos : x≠0)
    (v : Live P (.aim t)) (h : z≤t) (u : P.length+1=k)
    (s : Supports (oneDom x y) (span P y z)) :
    Dry x y (span P y z) ∧ Book (P++(span P y z).map (mapRow (single x y t k))) := by
  have yz := (l.ord p).2
  rcases l.levelInfo p with ⟨rfl,_⟩|⟨U,V,r,rfl,e,g,w,b,ent⟩
  · contradiction
  rw [List.append_assoc U [r] V] at p v u s ⊢
  apply single_book w p b _ v (by omega) e u s
  exact High.app.mpr ⟨by cases ent <;> simp [High,gate,w4,face,fromEnd] <;> omega,g.mono (by omega)⟩

theorem M_w5 (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=k)
    (st : Stable P) (v₀ : Valid (P++[w5 x y z k]))
    (c : Raw.case (P++[w5 x y z k]) = .M) :
    let Q := P++(span P y z).map (mapRow (single x y z k))
    M (P++[w5 x y z k])=some Q ∧ Book Q ∧ copied (P++[w5 x y z k])=some Q := by
  have h := l.ord p
  have d : z ≤ P.length := l.le
  obtain ⟨s,cp⟩ := copy_rule (act5 h.1 h.2 (show z<k by omega)) (i:=y) (j:=z) rfl rfl
    (by omega) (by omega) c
  suffices u : Dry x y (span P y z) ∧ Book (P++(span P y z).map (mapRow (single x y z k))) from
    ⟨u.1.finish v₀ st rfl rfl rfl cp,u.2,cp⟩
  rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨U,V,r,rfl,E,g,w,b,ent⟩
  · obtain ⟨T,rfl⟩ := p.starts
    change Raw.case (base++T++[nodeRow 0 k]) = .M at c
    rw [case_node] at c; contradiction
  · have pos := (b.edgeOrd w).1
    apply level_single p l (by omega) _ le_rfl e s
    refine Live.more (a:=.aim z) ?_ (g.mono (show z ≤ z+1 by omega))
    cases ent with
    | four => exact Live.fresh E (.start b.points)
    | eight => exact Live.fresh E .faceAim

theorem M_w6 (p : Book P) (l : Live P (.level x y z)) (lt : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k)
    (st : Stable P) (v₀ : Valid (P++[w6 x y z j k]))
    (c : Raw.case (P++[w6 x y z j k]) = .M) :
    let Q := P++(span P y z).map (mapRow (single x y j k))
    M (P++[w6 x y z j k])=some Q ∧ Book Q ∧ copied (P++[w6 x y z j k])=some Q := by
  have h := l.ord p
  have d : j ≤ P.length := v.le
  obtain ⟨s,cp⟩ := copy_rule (act6 h.1 h.2 lt (show j<k by omega)) (i:=y) (j:=z) rfl rfl
    (by omega) (by omega) c
  suffices u : Dry x y (span P y z) ∧ Book (P++(span P y z).map (mapRow (single x y j k))) from
    ⟨u.1.finish v₀ st rfl rfl rfl cp,u.2,cp⟩
  apply level_single p l _ v lt.le e s
  rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨U,V,r,rfl,E,g,w,b,ent⟩
  · obtain ⟨T,rfl⟩ := p.starts
    have eq : w6 0 1 2 j k=nodeRow j k := by simp [w6,nodeRow,show j≠0 by omega]
    rw [eq,case_node,if_neg (show j≠0 by omega)] at c; contradiction
  · have := (b.edgeOrd w).1; omega


end LogicUnity.Lanes.AstraA9.Tape

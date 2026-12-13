import LogicUnity.Lanes.AstraA9.Cap

namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
open RawCallOrder (StepR rawStep)
open RawRelativeClosure
open LogicUnity.Lanes.AstraA7 (Floor.F)
variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

theorem G.valid (g : G P) : Valid P := by
  cases g with
  | plain p => exact p.valid
  | @cap P x y z i p e l =>
    apply valid_snoc (frame_book p l e).valid
    have := l.ord p
    have d : z < i := by have : z ≤ P.length := l.le; omega
    rw [show (frame P x y z i).length+1=i+2 by
      simp only [frame,List.length_append,List.length_singleton]; omega]
    exact ⟨by simp [Increasing,w7]; omega, by simp [w7], rfl,rfl,by simp [StepAllowed,w7]⟩

theorem G.stable (g : G P) : Stable P := by
  cases g with
  | plain p => exact p.stable
  | @cap P x y z i p e l =>
    intro D t m s
    rcases List.mem_append.mp m with m|m
    · rw [List.append_assoc]; exact (frame_book p l e).stable _ _ m s
    obtain rfl := List.mem_singleton.mp m
    have d : z < i := by have : z ≤ P.length := l.le; omega
    apply triv_of_predecessor (r:=w7 x y z i) d
    change predecessor _ i ≤ z
    unfold predecessor
    rw [show i-1=P.length by omega]
    simp only [List.append_assoc]
    rw [List.getD_eq_getElem?_getD]
    simp
    exact le_rfl

theorem G.strict (g : G Q) (p : P <+: Q) (baseP : base <+: P) (ne : P≠Q) : Book P := by
  have h : 2 ≤ P.length := baseP.length_le
  cases g with
  | plain b => exact b.pre p h
  | @cap U x y z i b e l =>
    apply (frame_book b l e).pre _ h
    have lt := lt_of_le_of_ne p.length_le (fun t => ne (p.eq_of_length t))
    have le : P.length ≤ (frame U x y z i).length := by
      rw [List.length_append,List.length_singleton] at lt
      exact Nat.le_of_lt_succ lt
    obtain ⟨D,d⟩ := p
    have eq := congrArg (List.take P.length) d
    unfold frame at le
    rw [List.take_left,List.take_append_of_le_length le] at eq
    exact eq.symm ▸ List.take_prefix _ _

theorem G.pre (g : G Q) (p : P <+: Q) (b : base <+: P) : G P := by
  by_cases e : P=Q
  · exact e.symm ▸ g
  exact .plain (g.strict p b e)

/-- A non-Book child can only have been created by completing a pair. -/
inductive Result : Pat → Pat → Prop
  | plain {P Q : Pat} : Book Q → Result P Q
  | formed {P : Pat} {x y z i : ℕ} : Book P → P.length+1=i → Live P (.level x y z) →
      Result (P++[w5 x y z i]++[w4 z i (i+1)]) (frame P x y z i++[w7 x y z i])

theorem Result.good (h : Result P Q) : G Q := by
  cases h with
  | plain b => exact .plain b
  | formed b e l => exact .cap b e l

theorem G.M_result (g : G P) (c : Raw.case P=.M) (e : M P=some Q) : Result P Q := by
  have useBook : ∀ {U}, M P=some U ∧ Book U → Result P Q := by
    rintro U ⟨h,b⟩
    exact .plain (Option.some.inj (h.symm.trans e) ▸ b)
  cases g with
  | @cap U x y z i b d l => exact useBook (M_w7 b l d c)
  | plain b =>
    cases b with
    | base => simp [Raw.case,base] at c
    | snoc p t =>
      cases t with
      | entry d l => exact useBook (M_entry p l d c)
      | root d l => exact useBook (M_w5 p l d c)
      | node d l h v => exact useBook (M_w6 p l h v d c)
      | pair d t =>
        obtain ⟨H,x,y,rfl⟩ := t
        obtain ⟨u,h,v⟩ := p.rootEnd
        rw [M_pair u v h] at e
        obtain rfl := Option.some.inj e
        exact .formed u h v

theorem G.node (g : G (P++[nodeRow j (P.length+1)])) (h : 3≤j) :
    Book P ∧ Live P (.aim j) := by
  rw [show nodeRow j (P.length+1)=w6 0 1 2 j (P.length+1) by
    simp [nodeRow,w6,show j≠0 by omega]] at g
  generalize eq : P++[w6 0 1 2 j (P.length+1)]=Q at g
  cases g with
  | cap => have bad := (List.append_singleton_inj.mp eq).2; simp [w6,w7] at bad
  | plain q =>
    cases q with
    | base => have m : w6 0 1 2 j (P.length+1) ∈ base := by rw [←eq]; simp
              simp [base,w6] at m
    | snoc b l =>
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      cases l with
      | node _ _ _ t => exact ⟨b,t⟩

theorem G.result (g : G P) (s : StepR rawStep Q P) : Result P Q := by
  obtain ⟨m,e⟩ := s
  have v := g.valid
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | del | successor =>
    have h : 2 < P.length := by
      by_contra! he
      have d : P.length=2 := le_antisymm he v.base_len
      simp [Raw.case,d] at c
    have eq := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,c] using e).2
    have ne : P.dropLast≠P := by
      intro w
      have := congrArg List.length w; rw [List.length_dropLast] at this; omega
    exact .plain (eq ▸ g.strict (List.dropLast_prefix _) (v.dropLast h).starts ne)
  | limit =>
    obtain ⟨Y,a,rfl,d,l⟩ := limit_node v c
    obtain ⟨b,t⟩ := g.node d
    rw [node_step v d l m] at e
    exact .plain (Option.some.inj e ▸ limit_book b t m)
  | M => exact g.M_result c (show m=0 ∧ M P=some Q by simpa [rawStep,c] using e).2

theorem G.M_closed (g : G P) (c : Raw.case P=.M) (e : M P=some Q) : G Q :=
  (g.M_result c e).good

theorem G.step (g : G P) (s : StepR rawStep Q P) : G Q :=
  (g.result s).good

theorem closed : CallClosed G := ⟨fun g p b => g.pre p b,fun g s => g.step s⟩

theorem floor_book : Book Floor.F := by
  let H := base++[w5 0 1 2 3]
  have b : Book H := Book.base.snoc (.root rfl .seed)
  have p : Book (H++[w4 2 3 4]) := b.snoc (.pair rfl ⟨base,0,1,rfl⟩)
  have l : Live H (.level 0 1 2) := Live.seed.add (by change 3 ≤ 3; decide)
  have u : Live H (.aim 3) := Live.fresh rfl .root
  change Book (H++[w4 2 3 4]++[w6 0 1 2 3 5])
  exact p.snoc (.node rfl (l.add (by change 3 ≤ 4; decide)) (by decide)
    (u.add (by change 3 ≤ 4; decide)))

theorem under_floor : ∀ X, Under Floor.F X → G X := by
  intro X h
  induction h with
  | self => exact .plain floor_book
  | pre _ p b ih => exact ih.pre p b
  | step _ s ih => exact ih.step s

end LogicUnity.Lanes.AstraA9

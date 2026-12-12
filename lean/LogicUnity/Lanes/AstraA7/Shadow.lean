import LogicUnity.Lanes.AstraA7.Candidate

/-! A clean control for the moving five at 9. Replication above 8 commutes
with changing the base names. At the first replication from 8 we switch
to a new continuation test. -/
namespace LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure

def rt (i : ℕ) : R := ([0,1,2,i,i+1],2)
def pt (p i : ℕ) : R := ([0,1,2,p,i,i+1],3)
def J : Pat := base++[rt 3,rt 4,rt 5,rt 6,rt 7]
def H : Pat := Floor.F++[([0,1,2,3,5,6,7],3),pt 5 7]
def B : R := ([0,1,2,3,5,7,8,9],4)
def g : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 8
  | x => x
def clean (W : Pat) := J++[rt 8]++W
def real (W : Pat) := H++[B]++W.map (mapRow g)
def seed : Pat := [rt 9,pt 9 10,pt 10 11]

def Letters (W : Pat) := ∀ r∈W, (∃ i, 9≤ i ∧ r=rt i) ∨
  (∃ p i, 9≤p ∧ 9≤ i ∧ r=pt p i)

def openAt (W : Pat) (p m : ℕ) :=
  W.take (p-9) ++ copies p (W.drop (p-9)) (2^(m+1))

inductive Run : Pat → Prop
  | start : Run seed
  | next {W p i} : Run (W++[pt p i]) → (m : ℕ) → Run (openAt W p m)

def Exit (W : Pat) := ∃ i, Run (W++[rt i])

theorem clean_seed : Valid (clean seed) ∧ Clean (clean seed) ∧ Ranked (clean seed) := by
  refine ⟨valid_iff_syntax.mpr (by decide),?_,?_⟩
  · have root (i) : Nice (rt i) := .inl ⟨_,_,rfl⟩
    have ptr (p i) (h : 3≤p) : Nice (pt p i) := .inr (.inl ⟨_,_,_,h,rfl⟩)
    intro r hr a
    simp [clean,J,seed,base] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change 3≤1 at a; omega
    · change 3≤2 at a; omega
    all_goals first | apply root | exact ptr _ _ (by decide)
  · exact RawPairEncoding.pair_patterns_ranked
      [.root,.root,.root,.root,.root,.root,.root,.ptr 9,.ptr 10] (by decide)

private theorem up {n : ℕ} (h : 9≤n) : g n=n := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+3 := ⟨n-3,by omega⟩
  rfl

private theorem unlock (Z : Pat) (p i : ℕ) (v : Valid (Z++[pt p i])) (h : 3≤p)
    (m : ℕ) :
    p≤Z.length ∧ rawStep (Z++[pt p i]) m=
      some (Z.take (p-1)++copies p (Z.drop (p-1)) (2^(m+1))) :=
  node_run h v m

private theorem pointer {Z : Pat} {p i : ℕ} (v : Valid (Z++[pt p i])) (h : 3≤p) :
    case (Z++[pt p i])=.limit := by
  obtain ⟨_,r⟩ := unlock _ _ _ v h 1
  cases e : case (Z++[pt p i]) <;> simp [rawStep,e] at r ⊢

theorem scan {W : Pat} {p i : ℕ} (v : Valid (clean (W++[pt p i]))) (h : 9≤p) (m : ℕ) :
    rawStep (clean (W++[pt p i])) m=some (clean (openAt W p m)) := by
  unfold clean at *
  rw [←List.append_assoc] at v ⊢
  rw [(unlock _ _ _ v (by omega) m).2,lay (H:=J++[rt 8]) (V:=W)
    (show (J++[rt 8]).length<p from h)]
  rw [List.drop_append,List.drop_of_length_le (show (J++[rt 8]).length≤p-1 by
    change 8≤_; omega),List.nil_append,show (J++[rt 8]).length=8 from rfl,
    show p-1-8=p-9 by omega]
  rfl

private theorem copies_g (W : Pat) (p : ℕ) (h : 9≤p) (k : ℕ) :
    copies p (W.map (mapRow g)) k=(copies p W k).map (mapRow g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have commute (x d) : sh p d (g x)=g (sh p d x) := by
      by_cases b : 9≤x
      · rw [up b,up (show 9≤sh p d x by unfold sh; split <;> omega)]
      have u : g x<9 := by interval_cases x <;> decide
      rw [sh,if_pos (by omega),sh,if_pos (by omega)]
    simp only [RawTransientClosure.copies,ih,List.length_map,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [Function.comp_def,mapRow,List.map_map,commute]

theorem actual {W : Pat} {p i : ℕ} (v : Valid (real W++[pt p i])) (h : 9≤p) (m : ℕ) :
    rawStep (real W++[pt p i]) m=some (real (openAt W p m)) := by
  rw [(unlock _ _ _ v (by omega) m).2]
  unfold real
  rw [lay (H:=H++[B]) (V:=W.map (mapRow g)) (show (H++[B]).length<p from h),
    List.drop_append,List.drop_of_length_le (show (H++[B]).length≤p-1 by
    change 8≤_; omega),List.nil_append,show (H++[B]).length=8 from rfl,
    show p-1-8=p-9 by omega,←List.map_take,←List.map_drop,copies_g _ _ h,openAt,List.map_append]

private theorem read_one {W : Pat} {t : R} {p i : ℕ} (v : Valid (real W++[t]))
    (s : Stable (real W++[t])) (hi : 9≤ i) (hp : 8≤p)
    (ht : (t=([5,7,8,i,i+1],2) ∧ p=8) ∨ t=([5,7,8,p,i,i+1],3)) :
    case (real W++[t])=.M ∧ M (real W++[t])=some (real W++[pt p i]) := by
  have src : spanRows (real W) t=[pt 5 7] := by
    rcases ht with ⟨rfl,_⟩|rfl <;> rfl
  have hd : 3≤hd t := by rcases ht with ⟨rfl,_⟩|rfl <;> exact (by decide : 3≤5)
  have cp : copied (real W++[t])=some (real W++[pt p i]) := by
    rw [copied_form v hd,src]
    have e : remap t (pt 5 7)=some (pt p i) := by
      rcases ht with ⟨rfl,rfl⟩|rfl <;>
        simp [remap,ap,pt,optMap,apEntry,fromEnd,show i+8-7=i+1 by omega]
    rw [optMap,e]; rfl
  have st := stable_prefix v s (List.prefix_append ..)
  exact ⟨high_case v hd (fits_of_copy v hd (by simp [cp])),
    by simpa [Packets.attach,Packets.faces,pt,suitable] using Packets.M_attach v st cp⟩

theorem read_rt {W : Pat} {i : ℕ} (v : Valid (real (W++[rt i])))
    (s : Stable (real (W++[rt i]))) (hi : 9≤ i) :
    case (real (W++[rt i]))=.M ∧ M (real (W++[rt i]))=some (real W++[pt 8 i]) := by
  have e : real (W++[rt i])=real W++[([5,7,8,i,i+1],2)] := by
    simp [real,rt,mapRow,up hi,up (by omega : 9≤ i+1),show g 0=5 from rfl,show g 1=7 from rfl,show g 2=8 from rfl]
  rw [e] at v s ⊢
  exact read_one v s hi le_rfl (.inl ⟨rfl,rfl⟩)

theorem read_pt {W : Pat} {p i : ℕ} (v : Valid (real (W++[pt p i])))
    (s : Stable (real (W++[pt p i]))) (hi : 9≤ i) (hp : 9≤p) :
    case (real (W++[pt p i]))=.M ∧ M (real (W++[pt p i]))=some (real W++[pt p i]) := by
  have e : real (W++[pt p i])=real W++[([5,7,8,p,i,i+1],3)] := by
    simp [real,pt,mapRow,up hi,up hp,up (by omega : 9≤ i+1),show g 0=5 from rfl,show g 1=7 from rfl,show g 2=8 from rfl]
  rw [e] at v s ⊢
  exact read_one v s hi (by omega) (.inr rfl)


private theorem Letters.step {W : Pat} {p i : ℕ} (l : Letters (W++[pt p i])) :
    9≤p ∧ 9≤ i := by
  rcases l _ (List.mem_append_right W (List.mem_singleton_self _)) with
    ⟨_,_,e⟩|⟨_,_,u,v,e⟩ <;> simp [pt,rt] at e
  omega

private theorem Letters.last {W : Pat} {i : ℕ} (l : Letters (W++[rt i])) : 9≤ i := by
  rcases l _ (List.mem_append_right W (List.mem_singleton_self _)) with
    ⟨_,_,e⟩|⟨_,_,u,v,e⟩ <;> simp [pt,rt] at e
  omega

private theorem Letters.more {W D : Pat} (l : Letters W) (v : Valid (clean (W++D))) (p m : ℕ) (hp : 9≤p) :
    Letters (openAt W p m) := by
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact l _ (List.mem_of_mem_take a)
  generalize 2^(m+1)=k at a
  induction k with
  | zero => simp [RawTransientClosure.copies] at a
  | succ k ih =>
    rw [RawTransientClosure.copies,List.mem_append] at a
    rcases a with a|a
    · exact ih a
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
    let d := (W.drop (p-9)).length*k
    have hi (x) (hx : 9≤x) : 9≤sh p d x := by unfold sh;split <;> omega
    have late : p≤fromEnd q.1 2 := by
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hq
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at eq
      have a := (v.rows (8+(p-9+j)) (by
        rw [clean,List.length_append,show (J++[rt 8]).length=8 from rfl,List.length_append]; omega)).own
      unfold clean at a
      rw [List.getElem_append_right (by change 8≤_; omega)] at a
      simp only [show (J++[rt 8]).length=8 from rfl,Nat.add_sub_cancel_left] at a
      rw [List.getElem_append_left (by omega),eq] at a
      omega
    rcases l _ (List.mem_of_mem_drop hq) with ⟨i,u,rfl⟩|⟨b,i,t,u,rfl⟩
    · refine .inl ⟨sh p d i,hi i u,?_⟩
      -- The owner and successor can straddle the shift only below the source.
      have owner : p≤ i := late
      simp [rt,mapRow,sh,d,show 0<p by omega,show 1<p by omega,show 2<p by omega,
        show ¬i<p by omega,show ¬i+1<p by omega]; omega
    · refine .inr ⟨sh p d b,sh p d i,hi b t,hi i u,?_⟩
      have owner : p≤ i := late
      simp [pt,mapRow,sh,d,show 0<p by omega,show 1<p by omega,show 2<p by omega,
        show ¬i<p by omega,show ¬i+1<p by omega]; omega

structure Good (W : Pat) : Prop where
  v : Valid (clean W)
  c : Clean (clean W)
  a : Ranked (clean W)
  l : Letters W
  w : Valid (real W)
  s : Stable (real W)
  size : 3≤W.length

theorem Run.good {W : Pat} (r : Run W) : Good W := by
  induction r with
  | start =>
    refine ⟨clean_seed.1,clean_seed.2.1,clean_seed.2.2,?_,valid_iff_syntax.mpr (by decide),
      stable_of_local (by decide),by decide⟩
    intro u hu
    simp [seed] at hu
    rcases hu with rfl|rfl|rfl
    · exact .inl ⟨_,le_rfl,rfl⟩
    · exact .inr ⟨_,_,le_rfl,by decide,rfl⟩
    · exact .inr ⟨_,_,by decide,by decide,rfl⟩
  | @next W p i r m ih =>
    obtain ⟨hp,hi⟩ := ih.l.step
    have l : Letters W := fun _ h=>ih.l _ (List.mem_append_left _ h)
    have e := scan ih.v hp m
    have vc := raw_call_valid ih.v e
    obtain ⟨am,bm⟩ := read_pt ih.w ih.s hi hp
    have vw := M_valid ih.w bm
    have sw := RawStableSweep.M_stabilizes ih.w bm
    have f := actual vw hp m
    refine ⟨vc,clean_step ih.v ih.c ⟨m,e⟩,(ranked_iff_acc vc).mpr
      (((ranked_iff_acc ih.v).mp ih.a).inv ⟨m,e⟩),l.more ih.v p m hp,
      raw_call_valid vw f,raw_stable vw sw ⟨m,f⟩,?_⟩
    have sz := ih.size
    have le : p≤(real W).length := (unlock _ _ _ vw (by omega) m).1
    have ln : (real W).length=8+W.length := by
      simp only [real,List.length_append,List.length_map];rfl
    have power : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    have more := Nat.mul_le_mul_left (W.length-(p-9)) power
    simp only [openAt,List.length_append,List.length_take,copies_len,List.length_drop,
      List.length_singleton] at sz ⊢
    omega

def brick (W : Pat) := B :: W.map (mapRow g)
def tower (W : Pat) (k : ℕ) := H++copies 8 (brick W) k

theorem release {W : Pat} {i : ℕ} (v : Valid (real W++[pt 8 i])) (m : ℕ) :
    rawStep (real W++[pt 8 i]) m=some (tower W (2^(m+1))) := by
  rw [(unlock _ _ _ v (by decide) m).2,show real W=H++brick W by simp [real,brick],
    show 8-1=H.length from rfl,List.take_left,List.drop_left]
  rfl

theorem clean_tower {W : Pat} (e : Exit W) (k : ℕ) :
    Ranked (J++copies 8 (rt 8 :: W) k) := by
  obtain ⟨i,h⟩ := e
  have a := h.good
  have split : clean (W++[rt i])=J++(rt 8 :: W)++[rt i] := by simp [clean]
  have c := a.c
  have v := a.v
  have r := a.a
  rw [split] at v c r
  have b : base<+:J := List.prefix_append ..
  have p := b.trans (List.prefix_append J (rt 8::W))
  have vx := v.prefix p (List.prefix_append ..)
  have rx := (ranked_iff_acc vx).mpr (acc_pre v c ((ranked_iff_acc v).mp r) p (List.prefix_append ..))
  apply clean_iter vx (clean_pre c (List.prefix_append ..)) rx b _ k
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact fun _=>le_rfl
  rcases a.l t (List.mem_append_left _ ht) with ⟨_,_,rfl⟩|⟨q,j,u,_,rfl⟩
  · exact fun _=>le_rfl
  change q≤7 → q≤2
  omega

def trials : Tests (Pat × ℕ) :=
  ⟨fun x=>Exit x.1,fun x=>J++copies 8 (rt 8 :: x.1) (2^(x.2+1))⟩

def attach8 (x : Pat × ℕ) := tower x.1 (2^(x.2+1))

def live : Tests Pat := ⟨Run,clean⟩

private theorem readRank {P Q : Pat} (h : case P=.M ∧ M P=some Q) :
    Ranked P ↔ Ranked Q :=
  exists_congr fun _=>AstraA6.moves_rank_iff (k:=1) (by rw [moves,if_pos h.1,h.2];rfl)

private theorem limRank {Z : Pat} {p i : ℕ} {Y : ℕ→Pat} (v : Valid (Z++[pt p i]))
    (hp : 3≤p) (step : ∀ m,rawStep (Z++[pt p i]) m=some (Y m)) :
    Ranked (Z++[pt p i]) ↔ ∀ m,Ranked (Y m) := by
  have lim := pointer v hp
  simp only [rawStep,lim] at step
  constructor
  · rintro ⟨α,a⟩ m
    obtain ⟨β,_,b⟩ := below_E m lim (step m) a
    exact ⟨β,b⟩
  · intro r
    unfold Ranked at r
    choose f hf using r
    exact ⟨_,.lim f Y lim step hf⟩

theorem internal {W : Pat} {p i : ℕ} (r : Run (W++[pt p i])) :
    Ranked (real (W++[pt p i])) ↔ ∀ m, Ranked (real (openAt W p m)) := by
  have a := r.good
  obtain ⟨hp,hi⟩ := a.l.step
  have e := read_pt a.w a.s hi hp
  have v := M_valid a.w e.2
  exact (readRank e).trans (limRank v (by omega) (fun m=>actual v hp m))

theorem external {W : Pat} {i : ℕ} (r : Run (W++[rt i])) :
    Ranked (real (W++[rt i])) ↔ ∀ m, Ranked (attach8 (W,m)) := by
  have a := r.good
  have e := read_rt a.w a.s a.l.last
  have v := M_valid a.w e.2
  exact (readRank e).trans (limRank v (by decide) (fun m=>release v m))

/-- The only obligations of the interpreter are calls that open at 8.
Earlier calls are paid for by accessibility of the clean continuation. -/
theorem fold : Red live real ↔ Red trials attach8 := by
  constructor
  · rintro f ⟨W,m⟩ ⟨i,r⟩ _
    exact (external r).mp (f _ r r.good.a) m
  · intro paid W r a
    have loop : ∀ X, A X → ∀ U, X=clean U → Run U → Ranked (real U) := by
      intro X ax
      induction ax with
      | intro X _ ih =>
        rintro U rfl u
        have ok := u.good
        obtain ⟨V,t,rfl⟩ := (nil_or_last U).resolve_left
          (by intro e;have l := ok.size; simp [e] at l)
        rcases ok.l _ (List.mem_append_right V (List.mem_singleton_self t)) with
          ⟨i,_,rfl⟩|⟨p,i,hp,_,rfl⟩
        · apply (external u).mpr
          intro m
          exact paid (V,m) ⟨i,u⟩ (clean_tower ⟨i,u⟩ _)
        apply (internal u).mpr
        intro m
        exact ih _ ⟨m,scan ok.v hp m⟩ _ rfl (.next u m)
    exact loop _ ((ranked_iff_acc (Run.good r).v).mp a) _ rfl r

theorem realize : Ranked (real seed) ↔ Red live real := by
  constructor
  · intro a W r _
    change Run W at r
    induction r with
    | start => exact a
    | next r m ih => exact (internal r).mp (ih r.good.a) m
  · exact fun t=>t seed .start clean_seed.2.2

theorem seed_limit :
    case (real seed)=.M ∧ M (real seed)=some Floor.limit2 ∧
    E Floor.limit2 1=some (real (openAt [rt 9,pt 9 10] 10 0)) := by
  obtain ⟨a,b⟩ := read_pt (W:=[rt 9,pt 9 10]) (p:=10) (i:=11)
    Run.start.good.w Run.start.good.s (by decide) (by decide)
  exact ⟨a,b,by decide⟩

theorem k2_iff : Ranked (Stages.startTape 2) ↔ Red trials attach8 := by
  have e : Ranked (Stages.startTape 2) ↔ Ranked Floor.limit2 :=
    exists_congr fun _=>AstraA6.moves_rank_iff Floor.controls.1
  exact e.trans ((readRank ⟨seed_limit.1,seed_limit.2.1⟩).symm.trans (realize.trans fold))

theorem bo (h : Red trials attach8) : Ranked AstraA.Named.bo := by
  obtain ⟨α,a⟩ := k2_iff.mpr h
  obtain ⟨β,_,b⟩ := Floor.bo_necessary 2 le_rfl a
  exact ⟨β,b⟩

#print axioms clean_seed
#print axioms scan
#print axioms actual
#print axioms read_rt
#print axioms read_pt
#print axioms Run.good
#print axioms release
#print axioms clean_tower
#print axioms internal
#print axioms external
#print axioms fold
#print axioms realize
#print axioms seed_limit
#print axioms k2_iff
#print axioms bo
end LogicUnity.Lanes.AstraA7.Resumption

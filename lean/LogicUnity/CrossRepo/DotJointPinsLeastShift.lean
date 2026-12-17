import LogicUnity.CrossRepo.JointPinsChart

/-! Least occurrences for the canonical one-moved-pin shift, including
any finite fan of roofs with a shared pair and any fixed lower parameters. -/
namespace LogicUnity.CrossRepo.DotJointPinsLeastShift

open LogicUnity.CrossRepo.JointPins
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

def pinPair (a b : Ω) (i : ℕ) : Ω := if i=0 then a else b

@[simp] theorem pinPair_zero (a b : Ω) : pinPair a b 0=a := by simp [pinPair]
@[simp] theorem pinPair_one (a b : Ω) : pinPair a b 1=b := by simp [pinPair]

def Row (a b c : Ω) : Prop := E 1 (pinPair a b) (pinPair b c)

theorem Row.left {a b c : Ω} (h : Row a b c) : a<b := by
  simpa using h.shape.left 0 1 (by decide) le_rfl

theorem Row.right {a b c : Ω} (h : Row a b c) : b<c := by
  simpa using h.shape.right 0 1 (by decide) le_rfl

theorem Row.clip {a b c d : Ω} (h : Row a b c) (l : b<d) (r : d≤c) : Row a b d := by
  have H := h.weaken (e:=b) (c:=d) (by simp) l.le (by simpa using r)
    (by intro i hi; obtain rfl : i=0 := by omega
        simpa using l)
    (.inl (by decide))
  apply H.congr <;> intro i hi <;> interval_cases i <;> simp

theorem Row.respond {a b c : Ω} (h : Row a b c) {S : Finset Ω}
    (lt : ∀ p∈S,p<c) :
    ∃ f : Ω→Ω, Response 1 (pinPair a b) (pinPair b c) E E S f := by
  exact E.respond h S (by simpa using lt)

theorem Row.image {a b c p q r : Ω} {S : Finset Ω} {f : Ω→Ω}
    (h : Row p q r) (resp : Response 1 (pinPair a b) (pinPair b c) E E S f)
    (hp : p∈S) (hq : q∈S) (hr : r∈S) : Row (f p) (f q) (f r) := by
  refine (resp.keep 1 _ _ h (by intro i hi; interval_cases i <;> simp [hp,hq,hr])).congr ?_ ?_
  all_goals intro i hi; interval_cases i <;> simp [Function.comp_apply]

/-- A finite nonempty family of distinct roofs for one shifted pair.
Every fixed parameter is below the first point and stays named. -/
structure Fan {k : ℕ} (P : Finset Ω) (a b : Ω) (r : Fin (k+1) → Ω) : Prop where
  protected_ : ∀ p∈P,p<a
  ordered : StrictMono r
  rows : ∀ i, Row a b (r i)

omit [WellFoundedLT Ω] in
private theorem strictlyMin {k : ℕ} {f g : Fin k→Ω} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun i=>min (f i) (g i)) := by
  intro i j h
  exact lt_min ((min_le_left ..).trans_lt (hf h)) ((min_le_right ..).trans_lt (hg h))

private theorem roofCeil {k : ℕ} {a b : Ω} {f : Fin (k+1)→Ω} {P : Finset Ω}
    (A : Fan P a b f) :
    ∃ u : Fin (k+1)→Ω, StrictMono u ∧ (∀ i,b≤u i) ∧ ∀ i,u i < f (Fin.last k) := by
  let u : Fin (k+1)→Ω := fun i => if h : i.val=0 then b else f ⟨i.val-1,by omega⟩
  refine ⟨u,?_,?_,?_⟩
  · intro i j ij
    have hj : j.val ≠ 0 := by change i.val<j.val at ij;omega
    by_cases hi : i.val=0
    · simpa only [u,dif_pos hi,dif_neg hj] using (A.rows ⟨j.val-1,by omega⟩).right
    · simp only [u,dif_neg hi,dif_neg hj]
      apply A.ordered
      change i.val-1<j.val-1
      change i.val<j.val at ij
      omega
  · intro i
    by_cases h : i.val=0
    · unfold u
      rw [dif_pos h]
    · simpa only [u,dif_neg h] using (A.rows ⟨i.val-1,by omega⟩).right.le
  · intro i
    by_cases h : i.val=0
    · simpa only [u,dif_pos h] using (A.rows (Fin.last k)).right
    · simp only [u,dif_neg h]
      apply A.ordered
      change i.val-1<k
      omega

/-- The crucial descent: any competitor with smaller middle can be
clipped at a distinct list strictly below the reference's last roof.
One response then pushes its first point strictly below the reference. -/
theorem fan_reflect_smaller_middle {k : ℕ} {P : Finset Ω} {a b x y : Ω}
    {r s : Fin (k+1)→Ω} (A : Fan P a b r) (B : Fan P x y s) (ylt : y<b) :
    ∃ (a' b' : Ω) (t : Fin (k+1)→Ω), a'<a ∧ Fan P a' b' t := by
  classical
  obtain ⟨u,hu,bu,ut⟩ := roofCeil A
  let v : Fin (k+1)→Ω := fun i => min (s i) (u i)
  have monoV : StrictMono v := strictlyMin B.ordered hu
  have cut (i : Fin (k+1)) : Row x y (v i) :=
    (B.rows i).clip (lt_min (B.rows i).right (ylt.trans_le (bu i))) (min_le_left ..)
  have upper (i : Fin (k+1)) : v i<r (Fin.last k) := (min_le_right ..).trans_lt (ut i)
  let S := insert x (insert y (insert b (P ∪ ((Finset.univ : Finset (Fin (k+1))).image v))))
  have sx : x∈S := by simp [S]
  have sy : y∈S := by simp [S]
  have sb : b∈S := by simp [S]
  have sp (p : Ω) (hp : p∈P) : p∈S := by simp [S,hp]
  have sv (i : Fin (k+1)) : v i∈S := by
    have : v i∈(Finset.univ : Finset (Fin (k+1))).image v := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [S,this]
  have low : ∀ p∈S,p<r (Fin.last k) := by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
    rcases hz with rfl|rfl|rfl|hp|⟨i,rfl⟩
    · exact (B.rows (Fin.last k)).left.trans (ylt.trans (A.rows (Fin.last k)).right)
    · exact ylt.trans (A.rows (Fin.last k)).right
    · exact (A.rows (Fin.last k)).right
    · exact (A.protected_ _ hp).trans ((A.rows (Fin.last k)).left.trans (A.rows (Fin.last k)).right)
    · exact upper _
  obtain ⟨f,F⟩ := (A.rows (Fin.last k)).respond low
  have pin : f b=a := by simpa using F.pin 0 (by decide) (by simpa using sb)
  have desc : f x<a := pin ▸ F.mono x sx b sb ((B.rows (Fin.last k)).left.trans ylt)
  refine ⟨f x,f y,f∘v,desc,⟨?_,?_,fun i => (cut i).image F sx sy (sv i)⟩⟩
  · intro p hp
    have fixed : f p=p := F.fix p (sp p hp) (by simpa using A.protected_ p hp)
    rw [←fixed]
    exact F.mono p (sp p hp) x sx (B.protected_ p hp)
  · intro i j ij
    exact F.mono _ (sv i) _ (sv j) (monoV ij)

private theorem finiteMeet {ι : Type*} [Fintype ι] {D : (ι→Ω)→Prop}
    (nonempty : ∃ f,D f) (meet : ∀ f g,D f→D g→D (fun i=>min (f i) (g i))) :
    ∃ f,D f ∧ ∀ g,D g→∀ i,f i≤g i := by
  classical
  have localMin (i : ι) : ∃ f,D f ∧ ∀ g,D g→f i≤g i := by
    obtain ⟨g,hg⟩ := nonempty
    let V : Set Ω := {x | ∃ f,D f ∧ f i=x}
    obtain ⟨x,⟨f,hf,ef⟩,min⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω→Ω→Prop)).has_min V
      ⟨g i,⟨g,hg,rfl⟩⟩
    exact ⟨f,hf,fun g hg => ef ▸ not_lt.mp (min (g i) ⟨g,hg,rfl⟩)⟩
  choose w hw hwmin using localMin
  have aux (I : Finset ι) : ∃ f,D f ∧ ∀ g,D g→∀ i∈I,f i≤g i := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨f,hf⟩ := nonempty
      exact ⟨f,hf,by simp⟩
    | insert i I _ ih =>
      obtain ⟨f,hf,minf⟩ := ih
      refine ⟨_,meet f (w i) hf (hw i),fun g hg j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (min_le_right ..).trans (hwmin j g hg)
      · exact (min_le_left ..).trans (minf g hg j hj)
  obtain ⟨f,hf,B⟩ := aux Finset.univ
  exact ⟨f,hf,fun g hg i => B g hg i (Finset.mem_univ _)⟩

/-- **Pointwise least copy** for every nonempty finite one-pin roof fan.
No model, chart, or cardinal hypothesis beyond the occurrence itself. -/
theorem leastFan {k : ℕ} (P : Finset Ω) (occurs : ∃ (a b : Ω) (r : Fin (k+1)→Ω),Fan P a b r) :
    ∃ (a b : Ω) (r : Fin (k+1)→Ω),Fan P a b r ∧
      ∀ x y s, Fan P x y s → a≤x ∧ b≤y ∧ ∀ i,r i≤s i := by
  obtain ⟨x,y,s,B⟩ := occurs
  let V : Set Ω := {a | ∃ (b : Ω) (r : Fin (k+1)→Ω),Fan P a b r}
  obtain ⟨a,⟨b,r,A⟩,first⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω→Ω→Prop)).has_min V
    ⟨x,⟨y,s,B⟩⟩
  have second {x y : Ω} {s : Fin (k+1)→Ω} (C : Fan P x y s) : b≤y := by
    by_contra! l
    obtain ⟨a',b',t,ha',D⟩ := fan_reflect_smaller_middle A C l
    exact first a' ⟨b',t,D⟩ ha'
  obtain ⟨v,C,minv⟩ := finiteMeet (D:=Fan P a b) ⟨r,A⟩ (by
    intro f g F G
    exact ⟨F.protected_,strictlyMin F.ordered G.ordered,fun i =>
      (F.rows i).clip (lt_min (F.rows i).right (G.rows i).right) (min_le_left ..)⟩)
  refine ⟨a,b,v,C,fun x y s D=>⟨not_lt.mp (first x ⟨y,s,D⟩),second D,?_⟩⟩
  have T : Fan P a b (fun i=>min (v i) (s i)) :=
    ⟨C.protected_,strictlyMin C.ordered D.ordered,fun i =>
      (C.rows i).clip (lt_min (C.rows i).right ((second D).trans_lt (D.rows i).right))
        (min_le_left ..)⟩
  exact fun i => (minv _ T i).trans (min_le_right ..)

/-- The original single demand, with its three coordinates. -/
theorem leastRow (P : Finset Ω) (occurs : ∃ a b c, (∀ p∈P,p<a) ∧ Row a b c) :
    ∃ a b c, (∀ p∈P,p<a) ∧ Row a b c ∧
      ∀ x y z, (∀ p∈P,p<x) → Row x y z → a≤x ∧ b≤y ∧ c≤z := by
  obtain ⟨a,b,c,low,R⟩ := occurs
  have mono (z : Ω) : StrictMono (fun _ : Fin 1=>z) := by
    intro i j h
    exact (lt_irrefl _ (Subsingleton.elim j i ▸ h)).elim
  obtain ⟨p,q,r,A,le⟩ := leastFan (k:=0) P ⟨a,b,fun _=>c,⟨low,mono c,fun _=>R⟩⟩
  refine ⟨p,q,r 0,A.protected_,A.rows 0,fun x y z hp h=>?_⟩
  obtain ⟨hx,hy,hz⟩ := le x y (fun _=>z) ⟨hp,mono z,fun _=>h⟩
  exact ⟨hx,hy,hz 0⟩

/-- The A-R1487 separator also holds when every joint-pin width, including
width zero, is included in the response language. -/
theorem separate_roofs {a b d t x y : Ω} (row : Row a b d) (td : t<d)
    (ya : y<a) (xa : x<a) (pos : Row y b t) (neg : ¬Row x b t) :
    ∃ v, a<v ∧ v<b ∧ Row y a v ∧ ¬Row x a v := by
  classical
  by_contra none
  apply neg
  change E 1 (pinPair x b) (pinPair b t)
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j ij jn
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    simpa using xa.trans row.left
  · exact pos.shape.right
  · intro i hi
    interval_cases i
    · simpa using (xa.trans row.left).le
    · simpa using pos.right.le
  intro F low
  have low' : ∀ p∈F,p<t := by simpa using low
  let G := insert y (insert b (insert t F))
  have my : y∈G := by simp [G]
  have mb : b∈G := by simp [G]
  have mt : t∈G := by simp [G]
  have inc (p : Ω) (hp : p∈F) : p∈G := by simp [G,hp]
  obtain ⟨f,H⟩ := row.respond (S:=G) (by
    intro p hp
    simp only [G,Finset.mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    exacts [ya.trans (row.left.trans row.right),row.right,td,(low' p hp).trans td])
  have fy : f y=y := H.fix y my (by simpa using ya)
  have fb : f b=a := H.pin 0 (by decide) (by simpa using mb)
  have A : a<f t := fb ▸ H.mono b mb t mt pos.right
  have B : f t<b := by simpa using H.bound t mt
  have yy := pos.image H my mb mt
  rw [fy,fb] at yy
  have cur : Row x a (f t) := by
    by_contra no
    exact none ⟨_,A,B,yy,no⟩
  have im (p : Ω) (hp : p∈F) : f p∈F.image f := Finset.mem_image_of_mem _ hp
  obtain ⟨g,J⟩ := cur.respond (S:=F.image f) (by
    intro q mq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mq
    exact H.mono p (inc p hp) t mt (low' p hp))
  refine ⟨g∘f,?_,?_,?_,?_,?_⟩
  · intro p hp q hq le
    exact J.mono _ (im p hp) _ (im q hq) (H.mono p (inc p hp) q (inc q hq) le)
  · intro p hp px
    change p<x at px
    have fp : f p=p := H.fix p (inc p hp) (by simpa using px.trans xa)
    exact (congrArg g fp).trans (J.fix p (fp ▸ im p hp) (by simpa using px))
  · intro i hi py
    interval_cases i
    · have hb : b∈F := by simpa using py
      have aF : a∈F.image f := fb ▸ im b hb
      have e : g a=x := J.pin 0 (by decide) (by simpa using aF)
      simpa [Function.comp_apply,fb] using e
    · exact (lt_irrefl _ (low _ py)).elim
  · intro p hp
    change g (f p)<b
    exact (show g (f p)<a by simpa using J.bound _ (im p hp)).trans row.left
  · intro n u v uv all
    exact J.keep n _ _ (H.keep n u v uv (fun i hi=>⟨inc _ (all i hi).1,inc _ (all i hi).2⟩))
      (fun i hi=>⟨im _ (all i hi).1,im _ (all i hi).2⟩)

/-- The two roofs need not be recognized by separately testing the two
rows: canonical E already has this disjunctive compatibility law. -/
theorem either_roof {a b d t x y u : Ω}
    (row : Row a b d) (td : t<d) (ya : y<a) (pos : Row y b t) (base : Row x a u) :
    Row y a u ∨ Row x b t := by
  by_cases h : Row x b t
  · exact .inr h
  obtain ⟨v,av,_,left,right⟩ := separate_roofs row td ya base.left pos h
  by_cases le : u≤v
  · exact .inl (left.clip base.right le)
  · exact (right (base.clip av (le_of_not_ge le))).elim

#print axioms separate_roofs
#print axioms either_roof

/-- A standard Qi shift with one offset but arbitrarily many jointly
moved points. No slack observations are built into the demand. -/
structure WidthShift (P : Finset Ω) (n : ℕ) (z : ℕ→Ω) : Prop where
  lower : ∀ p∈P,p<z 0
  inc : ∀ i j,i<j→j≤n+1→z i<z j
  row : E n z (fun i=>z (i+1))

theorem WidthShift.reach {P : Finset Ω} {n : ℕ} {z : ℕ→Ω} (A : WidthShift P n z) :
    Reach (z 0) (z (n+1)) := A.row.floor (fun _ _=>rfl) n le_rfl

theorem WidthShift.clip {P : Finset Ω} {n : ℕ} {z : ℕ→Ω} (A : WidthShift P n z) {c : Ω}
    (nz : z n<c) (cz : c≤z (n+1)) : WidthShift P n (Function.update z (n+1) c) := by
  have keep (i : ℕ) (hi : i≤n) : Function.update z (n+1) c i=z i :=
    Function.update_of_ne (by omega) _ _
  refine ⟨fun p hp=>by rw [keep 0 (by omega)]; exact A.lower p hp,?_ ,?_⟩
  · intro i j ij jn
    rw [keep i (by omega)]
    rcases jn.eq_or_lt with rfl|l
    · rw [Function.update_self]
      exact (show z i≤z n by
        rcases (show i≤n by omega).eq_or_lt with rfl|l
        · exact le_rfl
        · exact (A.inc i n l (by omega)).le).trans_lt nz
    · rw [keep j (by omega)]; exact A.inc i j ij jn
  have h := A.row.weaken (e:=z n) (c:=c) le_rfl nz.le cz (by
    intro i hi
    rcases (show i+1≤n by omega).eq_or_lt with e|l
    · rw [e];exact nz
    · exact (A.inc (i+1) n l (by omega)).trans nz) (.inr rfl)
  refine h.congr (fun i hi=>?_ ) (fun i hi=>?_)
  · rw [keep i hi]
    simp
  · rcases hi.eq_or_lt with rfl|l
    · rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne l.ne,keep (i+1) (by omega)]

/-- A least-start shift has the globally least roof, even when its
competitor begins much later. The whole competitor fits below the
roof in the hypothetical counterexample, so its own shift reflects. -/
theorem WidthShift.roof_le_of_min_start {P : Finset Ω} {n : ℕ} {z : ℕ→Ω}
    (A : WidthShift P n z)
    (min : ∀ f, WidthShift P n f → z 0≤f 0) {w : ℕ→Ω} (B : WidthShift P n w) :
    z (n+1)≤w (n+1) := by
  classical
  by_contra! lt
  let S := P ∪ (Finset.range (n+2)).image w
  have wi (i : ℕ) (hi : i≤n+1) : w i∈S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have lo : ∀ p∈S,p<z (n+1) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (A.lower p hp).trans (A.inc 0 (n+1) (by omega) le_rfl)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      have h : i≤n+1 := by simpa using Nat.le_pred_of_lt (Finset.mem_range.mp hi)
      rcases h.eq_or_lt with rfl | h
      · exact lt
      · exact (B.inc i (n+1) h le_rfl).trans lt
  obtain ⟨f,R⟩ := (A.reach.respond S (by simpa using lo))
  have C : WidthShift P n (f∘w) := by
    refine ⟨?_,fun i j ij jn=>R.mono _ (wi i (by omega)) _ (wi j jn) (B.inc i j ij jn),?_⟩
    · intro p hp
      have m : p∈S := Finset.mem_union_left _ hp
      have fixed := R.fix p m (A.lower p hp)
      exact fixed ▸ R.mono p m _ (wi 0 (by omega)) (B.lower p hp)
    · exact R.keep n _ _ B.row (fun i hi=>⟨wi i (by omega),wi (i+1) (by omega)⟩)
  exact (R.bound _ (wi 0 (by omega))).not_ge (min _ C)

/-- The two ends of the last interval are pointwise least, at every
width. The cap is the immediate successor of the least last live pin. -/
theorem WidthShift.lastPin_le_of_min_start {P : Finset Ω} {n : ℕ} {z : ℕ→Ω}
    (A : WidthShift P n z)
    (min : ∀ f, WidthShift P n f → z 0≤f 0) {w : ℕ→Ω} (B : WidthShift P n w) :
    z n≤w n := by
  by_contra! bad
  have C := B.clip bad ((A.inc n (n+1) (by omega) le_rfl).le.trans (A.roof_le_of_min_start min B))
  have le := A.roof_le_of_min_start min C
  rw [Function.update_self] at le
  exact (A.inc n (n+1) (by omega) le_rfl).not_ge le

theorem WidthShift.roof_cover {P : Finset Ω} {n : ℕ} {z : ℕ→Ω}
    (A : WidthShift P n z) (min : ∀ f, WidthShift P n f → z 0≤f 0) :
    z n ⋖ z (n+1) := by
  refine ⟨A.inc n (n+1) (by omega) le_rfl,fun w nw wr => ?_⟩
  have le := A.roof_le_of_min_start min (A.clip nw wr.le)
  rw [Function.update_self] at le
  exact wr.not_ge le

#print axioms WidthShift.roof_le_of_min_start
#print axioms WidthShift.lastPin_le_of_min_start
#print axioms WidthShift.roof_cover

private theorem nextExists {a b : Ω} (h : a<b) : ∃ c,a⋖c ∧ c≤b := by
  obtain ⟨c,ac,min⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω→Ω→Prop)).has_min
    {c | a<c} ⟨b,h⟩
  exact ⟨c,⟨ac,fun _ l r=>min _ l r⟩,not_lt.mp (min b h)⟩

/-- A width-one response with a successor roof needs only the last
pinned point as its extremal test. Successor roofs therefore compose. -/
theorem Row.next_trans {a a' b b' x : Ω} (aa : a⋖a') (bb : b⋖b')
    (h : Row x a a') (k : Row a b b') : Row x b b' := by
  classical
  change E 1 (pinPair x b) (pinPair b b')
  refine unfold_E.mpr ⟨⟨?_,k.shape.right,?_⟩,?_⟩
  · intro i j ij jn
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    simpa using h.left.trans k.left
  · intro i hi
    interval_cases i
    · simpa using (h.left.trans k.left).le
    · simpa using k.right.le
  intro F low
  have low' : ∀ p∈F,p<b' := by simpa using low
  let G := insert b F
  have Gtop (p : Ω) (hp : p∈G) : p≤b := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact le_rfl
    · exact bb.le_of_lt (low' _ hp)
  obtain ⟨f,R⟩ := k.respond (S:=G) (fun p hp=>(Gtop p hp).trans_lt bb.lt)
  have bg : b∈G := Finset.mem_insert_self _ _
  have fb : f b=a := R.pin 0 (by decide) (by simpa using bg)
  have fg (p : Ω) (hp : p∈F) : p∈G := Finset.mem_insert_of_mem hp
  have top (p : Ω) (hp : p∈F) : f p≤a := by
    rcases (Gtop p (fg p hp)).eq_or_lt with rfl|l
    · exact fb.le
    · exact ((R.mono p (fg p hp) b bg l).trans_eq fb).le
  have im (p : Ω) (hp : p∈F) : f p∈F.image f := Finset.mem_image_of_mem _ hp
  obtain ⟨g,C⟩ := h.respond (S:=F.image f) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (top p hp).trans_lt aa.lt)
  refine ⟨g∘f,?_,?_,?_,?_,?_⟩
  · intro p hp q hq l
    exact C.mono _ (im p hp) _ (im q hq) (R.mono _ (fg p hp) _ (fg q hq) l)
  · intro p hp l
    change p<x at l
    have fx : f p=p := R.fix p (fg p hp) (l.trans h.left)
    exact (congrArg g fx).trans (C.fix p (fx ▸ im p hp) l)
  · intro i hi p
    interval_cases i
    · have bF : b∈F := by simpa using p
      have aF : a∈F.image f := fb ▸ im b bF
      have e : g a=x := C.pin 0 (by decide) (by simpa using aF)
      simpa [Function.comp_apply,fb] using e
    · exact (lt_irrefl _ (low _ p)).elim
  · intro p hp
    change g (f p)<b
    exact (show g (f p)<a by simpa using C.bound _ (im p hp)).trans k.left
  · intro n u v uv all
    exact C.keep n _ _ (R.keep n u v uv (fun i hi=>⟨fg _ (all i hi).1,fg _ (all i hi).2⟩))
      (fun i hi=>⟨im _ (all i hi).1,im _ (all i hi).2⟩)

/-- A wide roof forces a smaller start of any already available
successor-roof row. The fixed lower parameters survive. -/
theorem earlier_narrow_start {x a i b v t : Ω} {P : Finset Ω}
    (ha : a⋖i) (h : Row x a i) (wide : Row x b t) (bv : b<v) (vt : v<t)
    (below : ∀ p∈P,p<x) :
    ∃ w, (∀ p∈P,p<w) ∧ w<x ∧ Row w a i := by
  classical
  let S := insert x (insert b (insert v P))
  have X : x∈S := by simp [S]
  have B : b∈S := by simp [S]
  have V : v∈S := by simp [S]
  obtain ⟨f,F⟩ := wide.respond (S:=S) (by
    intro z hz
    simp only [S,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|rfl|hz
    exacts [wide.left.trans wide.right,wide.right,vt,(below z hz).trans (wide.left.trans wide.right)])
  have e : f b=x := F.pin 0 (by decide) (by simpa using B)
  have y := (wide.clip bv vt.le).image F X B V
  rw [e] at y
  obtain ⟨q,xq,qt⟩ := nextExists y.right
  refine ⟨f x,?_,y.left,(y.clip xq.lt qt).next_trans xq ha h⟩
  intro p hp
  have pS : p∈S := by simp [S,hp]
  have fx : f p=p := F.fix p pS (below p hp)
  have lt := F.mono p pS x X (below p hp)
  rwa [fx] at lt

def Table (m : ℕ) := Fin m → Fin m → Fin m → Prop

def Occurs (C : Table m) : Prop :=
  ∃ f : Fin m→Ω, StrictMono f ∧ ∀ i j k, C i j k ↔ Row (f i) (f j) (f k)

def IntersectionClosed (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (m : ℕ) : Prop :=
  ∀ A B : Table m, Occurs (Ω:=Ω) A → Occurs (Ω:=Ω) B →
    Occurs (Ω:=Ω) (fun i j k=>A i j k ∧ B i j k)

private def table (v : Fin 7→Ω) : Table 7 := fun i j k=>Row (v i) (v j) (v k)

omit [WellFoundedLT Ω] in
private theorem inc7 {p q a u b t d : Ω} (pq : p<q) (qa : q<a) (au : a<u)
    (ub : u<b) (bt : b<t) (td : t<d) : StrictMono ![p,q,a,u,b,t,d] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exacts [pq,qa,au,ub,bt,td]

/-- The disjunction is genuinely necessary under a finite supply of
rows, not merely an alternative expression of a positive Horn rule.
Weaker and stronger starts coexist in two actual seven-point diagrams,
but their intersection violates the disjunction. -/
theorem not_intersection_aux {p q a r u b s t d : Ω}
    (pq : p<q) (qa : q<a) (ar : a<r) (ru : r<u) (ub : u<b) (bs : b<s)
    (st : s<t) (td : t<d) (pa : Row p a u) (hq : Row q a u)
    (pb : Row p b t) (row : Row a b d) : ¬ IntersectionClosed Ω 7 := by
  classical
  obtain ⟨i,ai,ir⟩ := nextExists ar
  obtain ⟨j,bj,js⟩ := nextExists bs
  have iu := ir.trans_lt ru
  have jt := js.trans_lt st
  have pi' := pa.clip ai.lt iu.le
  have qi' := hq.clip ai.lt iu.le
  obtain ⟨y,hy,my⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω→Ω→Prop)).has_min
    {z | Row z a i} ⟨p,pi'⟩
  change Row y a i at hy
  have yq : y<q := (not_lt.mp (my p pi')).trans_lt pq
  have yj := hy.next_trans ai bj (row.clip bj.lt (jt.trans td).le)
  have ny : ¬Row y a u := by
    intro wide
    obtain ⟨w,_,wy,hw⟩ := earlier_narrow_start (P:=∅) ai hy wide ar ru (by simp)
    exact my w hw wy
  obtain ⟨x,⟨px,hx⟩,mx⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω→Ω→Prop)).has_min
    {z | p<z ∧ Row z a i} ⟨q,pq,qi'⟩
  have xa : x<a := (not_lt.mp (mx q ⟨pq,qi'⟩)).trans_lt qa
  have nx : ¬Row x b t := by
    intro wide
    obtain ⟨w,hp,wx,hw⟩ := earlier_narrow_start (P:={p}) ai hx wide bs st (by simpa using px)
    exact mx w ⟨hp p (Finset.mem_singleton_self _),hw⟩ wx
  let A : Fin 7→Ω := ![y,q,a,u,b,j,d]
  let B : Fin 7→Ω := ![p,x,a,i,b,t,d]
  have ha : Occurs (table A) :=
    ⟨A,inc7 yq qa (ar.trans ru) ub bj.lt (jt.trans td),fun _ _ _=>Iff.rfl⟩
  have hb : Occurs (table B) :=
    ⟨B,inc7 px xa ai.lt (iu.trans ub) (bs.trans st) td,fun _ _ _=>Iff.rfl⟩
  intro closed
  obtain ⟨v,inc,eq⟩ := closed (table A) (table B) ha hb
  have l := (eq 1 2 3).mp ⟨hq,hx⟩
  have m := (eq 0 4 5).mp ⟨yj,pb⟩
  have n := (eq 2 4 6).mp ⟨row,row⟩
  rcases either_roof n (inc (by decide : (5 : Fin 7)<6))
      (inc (by decide : (0 : Fin 7)<2)) m l with h|h
  · exact ny ((eq 0 2 3).mpr h).1
  · exact nx ((eq 1 4 5).mpr h).2

theorem not_intersection (X : Fin 9→Ω) (inc : StrictMono X)
    (clique : ∀ i j k, i<j→j<k→Row (X i) (X j) (X k)) : ¬ IntersectionClosed Ω 7 := by
  apply not_intersection_aux (p:=X 0) (q:=X 1) (a:=X 2) (r:=X 3) (u:=X 4)
    (b:=X 5) (s:=X 6) (t:=X 7) (d:=X 8)
  all_goals first | exact inc (by decide) | exact clique _ _ _ (by decide) (by decide)

#print axioms earlier_narrow_start
#print axioms not_intersection

/-- The first point at which one more roof is possible has earlier
copies of the smaller fan, with the same lower parameters. -/
theorem Fan.reflect_drop {k : ℕ} {P : Finset Ω} {a b : Ω}
    {r : Fin (k+2)→Ω} (A : Fan (k:=k+1) P a b r) :
    ∃ (x y : Ω) (s : Fin (k+1)→Ω), x<a ∧ Fan P x y s := by
  classical
  let u : Fin (k+1)→Ω := fun i=>r i.castSucc
  let S := insert a (insert b (P ∪ ((Finset.univ : Finset (Fin (k+1))).image u)))
  have sa : a∈S := by simp [S]
  have sb : b∈S := by simp [S]
  have sp (x : Ω) (hx : x∈P) : x∈S := by simp [S,hx]
  have su (i : Fin (k+1)) : u i∈S := by
    have : u i∈(Finset.univ : Finset (Fin (k+1))).image u :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [S,this]
  have H := A.rows (Fin.last (k+1))
  obtain ⟨f,R⟩ := H.respond (S:=S) (by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
    rcases hz with rfl|rfl|hp|⟨i,rfl⟩
    · exact H.left.trans H.right
    · exact H.right
    · exact (A.protected_ z hp).trans (H.left.trans H.right)
    · exact A.ordered (Fin.castSucc_lt_last i))
  have pin : f b=a := R.pin 0 (by decide) (by simpa using sb)
  refine ⟨f a,f b,f∘u,pin ▸ R.mono a sa b sb H.left,⟨?_,?_,?_⟩⟩
  · intro p hp
    have m := sp p hp
    have h := A.protected_ p hp
    have e : f p=p := R.fix p m h
    exact e ▸ R.mono p m a sa h
  · intro i j ij
    exact R.mono _ (su i) _ (su j) (A.ordered (Fin.castSucc_lt_castSucc_iff.mpr ij))
  · intro i
    exact (A.rows i.castSucc).image R sa sb (su i)

theorem first_strict_of_more_roofs {k : ℕ} {P : Finset Ω} {a b : Ω}
    {r : Fin (k+2)→Ω} (A : Fan (k:=k+1) P a b r) {m : Ω}
    (min : ∀ x y (q : Fin (k+1)→Ω), Fan P x y q → m≤x) : m<a := by
  obtain ⟨x,y,s,l,F⟩ := A.reflect_drop
  exact (min x y s F).trans_lt l

/-- The supply hypothesis in the table counterexample is already
available on a nine-point chart for the canonical E language. -/
theorem not_intersection_of_chart {X : ℕ→Ω}
    (H : LogicUnity.CrossRepo.SubtleReflection.HomogFor types 8 X) :
    ¬ IntersectionClosed Ω 7 := by
  apply not_intersection (fun i:Fin 9=>X i.val)
  · intro i j ij
    exact H.1 _ _ ij (by have := j.isLt;omega)
  · intro i j k ij jk
    let I (a : ℕ) := if a=0 then i.val else j.val
    let J (a : ℕ) := if a=0 then j.val else k.val
    have incI (a b : ℕ) (ab : a<b) (b1 : b≤1) : I a<I b := by
      obtain rfl : a=0 := by omega
      obtain rfl : b=1 := by omega
      simpa [I] using ij
    have incJ (a b : ℕ) (ab : a<b) (b1 : b≤1) : J a<J b := by
      obtain rfl : a=0 := by omega
      obtain rfl : b=1 := by omega
      simpa [J] using jk
    have le (a : ℕ) (a1 : a≤1) : I a≤J a := by
      interval_cases a
      · simpa [I,J] using ij.le
      · simpa [I,J] using jk.le
    have ht : J 1≤8 := by have := k.isLt; simp only [J,if_neg (by decide : 1≠0)]; omega
    apply (chart H incI incJ le ht).congr <;> intro a a1 <;> interval_cases a <;> simp [I,J]

#print axioms Fan.reflect_drop
#print axioms first_strict_of_more_roofs
#print axioms not_intersection_of_chart

#print axioms fan_reflect_smaller_middle
#print axioms leastFan
#print axioms leastRow
end LogicUnity.CrossRepo.DotJointPinsLeastShift

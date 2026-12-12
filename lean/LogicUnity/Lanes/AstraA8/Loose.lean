import LogicUnity.Lanes.AstraA8.Packets

/-! An auxiliary calculus on words starting at address 1. It permits a
pop at every letter and an ordinary copy at every copyable letter,
including at the two base slots. It never invokes completion. -/
namespace LogicUnity.Lanes.AstraA8.Loose
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Z Q B V : Pat} {r t : R} {a c h i n : ℕ}

def Good (P : Pat) := ∀ j (hj : j<P.length), RowAt (j+1) P[j] ∧ P[j].1.length≤5

theorem Good.last (g : Good (Z++[r])) : RowAt (Z.length+1) r ∧ r.1.length≤5 := by
  simpa using g Z.length (by simp)

theorem Good.pre (g : Good P) (e : Z<+:P) : Good Z := by
  intro j h
  rw [e.getElem h]
  exact g _ (h.trans_le e.length_le)

theorem Good.mem (g : Good P) (m : r∈P) : ∃ i,RowAt i r := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  exact ⟨_,(g _ hj).1⟩

def body (Z : Pat) (r : R) := (spanRows Z r).map (mapRow (act r))

def Move (Q P : Pat) :=
  ∃ Z r, P=Z++[r] ∧ (Q=Z ∨ (1≤cutLo r ∧ Fits r (spanRows Z r) ∧ Q=Z++body Z r))

abbrev Ok := Acc Move

theorem snoc (e : Move Q (Z++[r])) :
    Q=Z ∨ (1≤cutLo r ∧ Fits r (spanRows Z r) ∧ Q=Z++body Z r) := by
  obtain ⟨W,t,u,alt⟩ := e
  obtain ⟨rfl,eq⟩ := List.append_inj u (by simpa using congrArg List.length u)
  cases eq; exact alt

theorem pop : Move Z (Z++[r]) := ⟨Z,r,rfl,.inl rfl⟩

theorem pre (a : Ok P) (e : Z<+:P) : Ok Z := by
  obtain ⟨T,rfl⟩ := e
  induction T using List.reverseRecOn with
  | nil => simpa using a
  | append_singleton U t ih =>
    rw [←List.append_assoc] at a
    exact ih (a.inv pop)

structure Ren (n m : ℕ) (S : ℕ→Prop) (f : ℕ→ℕ) : Prop where
  le : n≤m
  high : ∀ x, n<x → S x
  shift : ∀ x, n<x → f x=x+(m-n)
  lt : ∀ {x y}, S x → S y → x<y → f x<f y

variable {n m : ℕ} {S : ℕ→Prop} {f : ℕ→ℕ} {r : R}


theorem last (f : ℕ→ℕ) {s : Row} {k : ℕ} (a : 0<k) (b : k≤s.length) :
    fromEnd (s.map f) k=f (fromEnd s k) := by
  rw [fromEnd,fromEnd,List.length_map,List.getD_eq_getElem _ _ (by simp;omega),
    List.getElem_map,List.getD_eq_getElem _ _ (by omega)]

theorem head (u : RowAt i r) (f : ℕ→ℕ) : hd (mapRow f r)=f (hd r) := by
  have := u.nontrivial
  simp only [mapRow,hd,head_getD]
  rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getD_eq_getElem _ _ (by omega)]

theorem Ren.row (F : Ren n m S f) (u : RowAt i r) (s : ∀ x∈r.1,S x) (hi : n < i) :
    RowAt (i+(m-n)) (mapRow f r) := by
  have sz := u.nontrivial
  refine ⟨?_,by simpa [mapRow] using sz,?_,?_,by simpa [mapRow] using u.step⟩
  · rw [Increasing,mapRow,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hx hy lt=>F.lt (s _ hx) (s _ hy) lt) u.increasing
  · exact (last f (by decide : 0<2) (by omega : 2≤r.1.length)).trans (by rw [u.own,F.shift i hi])
  · exact (last f (by decide : 0<1) (by omega : 1≤r.1.length)).trans
      (by rw [u.next,F.shift _ (by omega)];omega)

theorem act_ren {i : ℕ} (t : RowAt i r) (h : 1≤cutLo r) :
    Ren (cutLo r-1) (i-1) (Dom r) (act r) := by
  have ha : hd r≤cutLo r := head_le_cut t.increasing t.step_fits
  have bd := cuts t
  have defn : ∀ x, Dom r x → x≤cutLo r → apEntry r.1 r.2 x=some (act r x) := by
    intro x d le
    have e : ∃ y, apEntry r.1 r.2 x=some y := by
      rcases lt_or_eq_of_le le with l|l
      · exact d l
      · exact ⟨_,entry_affine t.increasing t.step_fits l.ge (le.trans bd.1.le)⟩
    obtain ⟨y,e⟩ := e
    rwa [act_eq t e]
  have shf : ∀ x, cutLo r≤x → act r x=x+(i-cutLo r) := by
    intro x u; rw [act,if_neg (not_lt.mpr u),t.own]
  refine ⟨by omega,fun x hx u=>by omega,fun x hx=>by rw [shf x (by omega)]; omega,?_⟩
  intro x y dx dy xy
  by_cases u : y≤cutLo r
  · exact apEntry_strict t.increasing t.step_pos t.step_fits xy
      (defn x dx (by omega)) (defn y dy u)
  rw [shf y (by omega)]
  by_cases v : cutLo r≤x
  · rw [shf x v]; omega
  have l := apEntry_strict t.increasing t.step_pos t.step_fits (lt_of_not_ge v)
    (defn x dx (by omega)) (defn (cutLo r) (fun e=>by omega) le_rfl)
  rw [shf _ le_rfl] at l
  omega


theorem copied_good (g : Good (Z++[r])) (pos : 1≤cutLo r) (fit : Fits r (spanRows Z r)) :
    Good (Z++body Z r) := by
  have gz := g.pre (List.prefix_append Z [r])
  have F := act_ren g.last.1 pos
  have b := cuts g.last.1
  intro j hj
  by_cases l : j<Z.length
  · rw [List.getElem_append_left l]; exact gz _ l
  rw [List.getElem_append_right (by omega)]
  have u : j-Z.length<(spanRows Z r).length := by simp [body] at hj;omega
  obtain ⟨k,e⟩ := span_get _ u
  simp only [body,List.getElem_map,e]
  have sup := fit.dom _ (List.getElem_mem u)
  rw [e] at sup
  have w := F.row (gz _ k).1 sup (by omega)
  rw [show cutLo r-1+(j-Z.length)+1+(Z.length+1-1-(cutLo r-1))=j+1 by omega] at w
  exact ⟨w,by simpa [mapRow] using (gz _ k).2⟩

theorem Ren.cmp (F : Ren n m S f) {x y : ℕ} (a : S x) (b : S y) :
    f x<f y ↔ x<y := by
  refine ⟨fun h => ?_, F.lt a b⟩
  rcases lt_trichotomy x y with h'|h'|h'
  · exact h'
  · subst y; omega
  · have := F.lt b a h'; omega

theorem Ren.idx (F : Ren n m S f) {x : ℕ} (a : S x) (t : Row) (s : ∀ y∈t,S y) :
    (t.map f).idxOf (f x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    by_cases e : y=x
    · subst y; simp
    have u := s y (by simp)
    have ne : f y≠f x := by
      rcases lt_or_gt_of_ne e with h|h
      · exact (F.lt u a h).ne
      · exact (F.lt a u h).ne'
    simp only [List.map_cons,List.idxOf_cons_ne _ e,List.idxOf_cons_ne _ ne,
      ih (fun z hz=>s z (by simp [hz]))]

theorem Ren.entry (F : Ren n m S f) {i : ℕ} (t : RowAt i r)
    (s : ∀ y∈r.1,S y) (inside : n<cutLo r) {x : ℕ} (a : S x) :
    apEntry (r.1.map f) r.2 (f x)=(apEntry r.1 r.2 x).map f := by
  have fit := t.step_fits
  have o := t.own
  have b := cuts t
  have l := F.le
  have h : (r.1.map f).headD 0=f (r.1.headD 0) := head t f
  have mem : f x ∈ r.1.map f ↔ x∈r.1 := by
    refine ⟨fun e=>?_,List.mem_map_of_mem⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.mp e
    rcases lt_trichotomy y x with u|u|u
    · exact absurd e (F.lt (s _ hy) a u).ne
    · rwa [←u]
    · exact absurd e (F.lt a (s _ hy) u).ne'
  have ch := F.cmp (s _ (end_mem (k:=r.2+1) (by omega) (by omega))) a
  have cl := F.cmp a (s _ (end_mem (k:=r.2+2) (by omega) fit))
  have hh : f x<f (r.1.headD 0) ↔ x<r.1.headD 0 := F.cmp a (s _ (head_mem t))
  unfold apEntry
  have j := t.nontrivial
  simp only [last f (by omega : 0<r.2+1) (by omega : r.2+1≤r.1.length),
    last f (by omega : 0<r.2+2) fit,last f (by omega : 0<2) (by omega : 2≤r.1.length),
    h,ch,cl,hh,mem,F.idx a r.1 s]
  split_ifs <;> try rfl
  · rename_i _ _ lt m
    have id := List.idxOf_lt_length_of_mem m
    have u : r.1.length-(r.2+2)<r.1.length := by omega
    have idx : r.1.idxOf x < r.1.length-(r.2+2) := by
      have cmp : r.1[r.1.idxOf x] < r.1[r.1.length-(r.2+2)] := by
        rw [List.getElem_idxOf,←List.getD_eq_getElem _ _ u]
        exact lt
      by_contra! b
      rcases b.eq_or_lt with z|z
      · exact cmp.ne (by congr 1; omega)
      · exact (List.pairwise_iff_getElem.mp t.increasing _ _ u id z).asymm cmp
    rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]
    rfl
  simp only [Option.map_some,Option.some.injEq]
  unfold cutLo cutHi at *
  rw [F.shift _ (by omega),F.shift x (by omega),F.shift (fromEnd r.1 (r.2+2)) inside,
    F.shift _ (by omega)]
  omega


variable {H K : Pat}
theorem Ren.drop (F : Ren H.length K.length S f) {p : ℕ} (l : H.length<p) (V : Pat) :
    (K++V.map (mapRow f)).drop (f p-1)=((H++V).drop (p-1)).map (mapRow f) := by
  have := F.le
  rw [F.shift _ l,List.drop_append,List.drop_of_length_le (by omega),List.nil_append,
    List.drop_append,List.drop_of_length_le (show H.length≤p-1 by omega),List.nil_append,List.map_drop]
  congr 1
  omega

theorem Ren.span (F : Ren H.length K.length S f) {i : ℕ} (t : RowAt i r)
    (l : H.length<cutLo r) (V : Pat) :
    spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f) := by
  have b := cuts t
  have lo : cutLo (mapRow f r)=f (cutLo r) := Five.map_cut t f
  have hi : cutHi (mapRow f r)=f (cutHi r) := last f (k:=r.2+1) (s:=r.1) (by omega) (by have := t.step_fits;omega)
  rw [spanRows,lo,hi,F.drop l,spanRows,List.map_take,F.shift _ l,F.shift (cutHi r) (by omega)]
  congr 1
  omega

theorem Ren.mirror (F : Ren H.length K.length S f)
    (t : RowAt ((H++V).length+1) r) (s : OnRows S (V++[r]))
    (l : H.length<cutLo r)
    (b : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r))) :
    Fits r (spanRows (H++V) r) ∧
    (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f) := by
  rw [F.span t l] at b ⊢
  have ok : ∀ q∈spanRows (H++V) r, ∀ x∈q.1,
      ∃ y, apEntry r.1 r.2 x=some y ∧ apEntry (r.1.map f) r.2 (f x)=some (f y) := by
    intro q hq x hx
    have sub : q∈V := by
      unfold spanRows at hq
      rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append] at hq
      exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
    obtain ⟨z,hz⟩ := b _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hx)
    change apEntry (r.1.map f) r.2 (f x)=_ at hz
    have e := F.entry t (s r (by simp)) l (s q (by simp [sub]) x hx)
    rw [e] at hz
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨y,hy,by rw [e,hy]; rfl⟩
  refine ⟨fun q hq x hx=>by obtain ⟨y,e,_⟩ := ok q hq x hx; exact ⟨y,e⟩,?_⟩
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x hx
  obtain ⟨y,hy,hy'⟩ := ok q hq x hx
  simp only [Function.comp_apply]
  rw [act_eq t hy]
  exact act_eq (F.row t (s _ (by simp)) (by simp)) hy'

abbrev Reach (P Q : Pat) := ReflTransGen Move Q P

def Mark (n : ℕ) (S : ℕ→Prop) (E : ℕ→ℕ→ℕ→Prop) (V : Pat) :=
  OnRows S V ∧ ∀ t∈V, cutLo t≤n → E (cutLo t) (hd t) t.1.length

variable {E : ℕ→ℕ→ℕ→Prop}

theorem mark_body (F : Ren H.length K.length S f)
    (g : Good (H++B++[r])) (mb : Mark H.length S E B) (l : H.length<cutLo r)
    (fit : Fits r (spanRows (H++B) r)) :
    Mark H.length S E (B++body (H++B) r) := by
  have sub : spanRows (H++B) r ⊆ B := fun _ h=>tail_drop l B (List.mem_of_mem_take h)
  have u := g.last.1
  constructor
  · intro t ht y hy
    rcases List.mem_append.mp ht with m|m
    · exact mb.1 t m y hy
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    by_cases lo : act r x≤H.length
    · rw [(external u l (fit.dom _ mq _ hx) lo).1]
      exact mb.1 _ (sub mq) _ hx
    exact F.high _ (by omega)
  intro t ht lo
  rcases List.mem_append.mp ht with m|m
  · exact mb.2 t m lo
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,w⟩ := g.mem (List.mem_append_left _ (sub_span mq))
  rw [Five.map_cut w] at lo ⊢
  obtain ⟨eq,low⟩ := external (x:=cutLo q) u l
    (fit.dom _ mq _ (end_mem (by omega) w.step_fits)) lo
  have hh : hd q≤cutLo q := head_le_cut w.increasing w.step_fits
  have fix : act r (hd q)=hd q := by
    apply act_eq u
    have b := cuts u
    unfold apEntry
    erw [if_neg (show ¬cutHi r<hd q by omega),if_pos (show hd q<hd r by omega)]
  rw [eq,head w,fix]
  simpa only [mapRow,List.length_map] using mb.2 _ (sub mq) (by omega)

/-- A linked failure of accessibility, with both paths in the auxiliary calculus. -/
def Exit (H K V : Pat) (S : ℕ→Prop) (f : ℕ→ℕ) (p b n : ℕ) :=
  ∃ B t, cutLo t=p ∧ hd t=b ∧ t.1.length=n ∧ OnRows S (B++[t]) ∧
    Reach (H++V) (H++B++[t]) ∧ Good (H++B++[t]) ∧ Ok (H++B++[t]) ∧
    let W := K++B.map (mapRow f)
    let q := mapRow f t
    cutLo q=f p ∧ hd q=f b ∧ Reach (K++V.map (mapRow f)) (W++[q]) ∧
    Good (W++[q]) ∧ Ok W ∧ ¬Ok (W++[q])

theorem attach (F : Ren H.length K.length S f) (ak : Ok K)
    (g : Good (H++V)) (a : Ok (H++V)) (m : Mark H.length S E V)
    (w : Good (K++V.map (mapRow f)))
    (safe : ∀ p b n, E p b n → ¬Exit H K V S f p b n) :
    Ok (K++V.map (mapRow f)) := by
  suffices ∀ X, Ok X → ∀ U, X=H++U → Good X → Mark H.length S E U →
      Good (K++U.map (mapRow f)) → Reach (H++V) X →
      Reach (K++V.map (mapRow f)) (K++U.map (mapRow f)) → Ok (K++U.map (mapRow f))
      from this _ a V rfl g m w .refl .refl
  intro X h
  induction h with
  | intro X hx ih =>
    intro U e gx mu gy orig tgt
    rcases nil_or_last U with rfl|⟨B,t,rfl⟩
    · simpa using ak
    rw [←List.append_assoc] at e
    subst X
    rw [List.map_append,List.map_singleton,←List.append_assoc] at gy tgt ⊢
    have mb : Mark H.length S E B :=
      ⟨fun _ h=>mu.1 _ (List.mem_append_left _ h),fun _ h=>mu.2 _ (List.mem_append_left _ h)⟩
    have pref := ih _ pop B rfl (gx.pre (List.prefix_append ..)) mb
      (gy.pre (List.prefix_append ..)) (.head pop orig) (.head pop tgt)
    by_cases out : cutLo t≤H.length
    · by_contra fail
      exact safe _ _ _ (mu.2 t (by simp) out)
        ⟨B,t,rfl,rfl,rfl,mu.1,orig,gx,.intro _ hx,Five.map_cut gx.last.1 f,head gx.last.1 f,
          tgt,gy,pref,fail⟩
    have l := lt_of_not_ge out
    refine Acc.intro _ ?_
    intro Y go
    rcases snoc go with rfl|⟨pos,fit,rfl⟩
    · exact pref
    obtain ⟨old,same⟩ := F.mirror gx.last.1 mu.1 l fit
    have eq : K++B.map (mapRow f)++body (K++B.map (mapRow f)) (mapRow f t)=
        K++(B++body (H++B) t).map (mapRow f) := by
      unfold body
      rw [same,List.map_append,List.append_assoc]
    have down := ReflTransGen.head go tgt
    have child := copied_good gy pos fit
    rw [eq] at down child ⊢
    have cp : Move (H++(B++body (H++B) t)) (H++B++[t]) :=
      ⟨_,_,rfl,.inr ⟨by omega,old,(List.append_assoc ..).symm⟩⟩
    exact ih _ cp _ rfl (by rw [←List.append_assoc];exact copied_good gx (by omega) old)
      (mark_body F gx mb l old) child (.head cp orig) down

def Link (Z : Pat) (r t : R) := Exit (Z.take (cutLo r-1)) Z (spanRows Z r)
  (Dom r) (act r) (cutLo t) (hd t) t.1.length

theorem exit_of_failure (g : Good (Z++[r])) (a : Ok Z) (fail : ¬Ok (Z++[r])) :
    1≤cutLo r ∧ Fits r (spanRows Z r) ∧ ∃ t∈spanRows Z r, cutLo t<cutLo r ∧ Link Z r t := by
  by_contra no
  apply fail
  refine Acc.intro _ ?_
  intro Y go
  rcases snoc go with rfl|⟨pos,fit,rfl⟩
  · exact a
  have b := cuts g.last.1
  let H := Z.take (cutLo r-1)
  have len : H.length=cutLo r-1 := by rw [List.length_take];omega
  have pfx : H++spanRows Z r<+:Z := by
    unfold H spanRows
    rw [←List.take_add];exact List.take_prefix ..
  have F : Ren H.length Z.length (Dom r) (act r) := by rw [len]; exact act_ren g.last.1 pos
  apply attach (E:=fun p h n=>∃ t∈spanRows Z r,cutLo t<cutLo r ∧
    cutLo t=p ∧ hd t=h ∧ t.1.length=n) F a
    ((g.pre (List.prefix_append ..)).pre pfx) (pre a pfx)
    ⟨fit.dom,fun t mt l=>⟨t,mt,by omega,rfl,rfl,rfl⟩⟩ (copied_good g pos fit)
  rintro _ _ _ ⟨t,mt,l,rfl,rfl,rfl⟩ f
  exact no ⟨pos,fit,t,mt,l,f⟩

#print axioms attach
#print axioms exit_of_failure

end LogicUnity.Lanes.AstraA8.Loose

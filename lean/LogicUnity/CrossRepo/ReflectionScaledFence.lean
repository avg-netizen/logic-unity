import LogicUnity.CrossRepo.ReflectionScaledCellChart
import LogicUnity.CrossRepo.ReflectionPureGameTypes

namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledFence
open Ordinal Order TaggedSumGame RightClosedCells TranslatedCells ScaledCellChart
open FiniteScaleGrid
abbrev O := Ordinal.{0}

noncomputable def cap (n : ℕ) (j a : O) := grid n j+cellWidth n*a

def allowed (n : ℕ) (j : O) (k : ℕ) (u : O) : Prop :=
  if k=0 then u<grid n j else if k=1 then u=0 else u≤cellWidth n ∧ (0<u ∨ k=3)

abbrev Addr (n : ℕ) (j a : O) :=
  Cell (Fenced (Set.Iio a)) O (Fenced.tag limitTag) (allowed n j)

theorem into_cap {n : ℕ} {j a : O} (lim : IsSuccLimit a) : grid n j<cap n j a :=
  lt_add_of_pos_right _ (by
    have h := (isNormal_mul_right (cellWidth_pos n)).strictMono (show 0<a from lim.bot_lt)
    rwa [mul_zero] at h)

def lower {n : ℕ} {j a : O} (p : Set.Iio (grid n j)) : Addr n j a :=
  ⟨.lower,p.val,by have hp : p.val<grid n j := p.prop; simp [Fenced.tag,allowed,hp]⟩

def upper (n : ℕ) (j a : O) : Addr n j a :=
  ⟨.upper,0,by simp [allowed,Fenced.tag]⟩

def inner {n : ℕ} {j a : O} (x : Blocks (cellWidth n) a) : Addr n j a :=
  ⟨.inner x.idx,x.pos.val,by
    simp only [Fenced.tag,allowed,show limitTag x.idx+2≠0 by omega,if_false,
      show limitTag x.idx+2≠1 by omega]
    exact ⟨x.pos.prop,x.enabled.imp_right (fun h => by omega)⟩⟩

theorem inner_order {n : ℕ} {j a : O} {x y : Blocks (cellWidth n) a} :
    inner (j:=j) x < inner y ↔ x<y := by
  change (x.idx<y.idx ∨ (Fenced.inner x.idx=Fenced.inner y.idx ∧ x.pos.val<y.pos.val)) ↔ _
  rw [Fenced.inner.injEq]
  rfl

theorem addr_cases {n : ℕ} {j a : O} (x : Addr n j a) :
    (∃ p, x=lower p) ∨ (∃ b, x=inner b) ∨ x=upper n j a := by
  rcases x with ⟨idx,p,h⟩
  cases idx with
  | lower => exact Or.inl ⟨⟨p,by simpa [allowed,Fenced.tag] using h⟩,rfl⟩
  | upper =>
    have e : p=0 := by simpa [allowed,Fenced.tag] using h
    subst p
    exact Or.inr (Or.inr rfl)
  | inner i =>
    simp only [Fenced.tag,allowed,show limitTag i+2≠0 by omega,if_false,
      show limitTag i+2≠1 by omega] at h
    exact Or.inr (Or.inl ⟨⟨i,⟨p,h.1⟩,h.2.imp_right (fun q => by omega)⟩,rfl⟩)

noncomputable def eval {n : ℕ} {j a : O} (lim : IsSuccLimit a) (x : Addr n j a) : Point (cap n j a) := by
  rcases x with ⟨idx,p,h⟩
  cases idx with
  | lower =>
    have pd : p<grid n j := by simpa [allowed,Fenced.tag] using h
    exact ⟨p,pd.le.trans (into_cap lim).le⟩
  | upper => exact ⟨cap n j a,show cap n j a≤cap n j a from le_rfl⟩
  | inner i =>
    simp only [Fenced.tag,allowed,show limitTag i+2≠0 by omega,if_false,
      show limitTag i+2≠1 by omega] at h
    let b : Blocks (cellWidth n) a := ⟨i,⟨p,h.1⟩,h.2.imp_right (fun q => by omega)⟩
    exact ⟨(coords n j lim b).val,(coords n j lim b).prop.2.le⟩

theorem eval_lower {n : ℕ} {j a : O} (lim : IsSuccLimit a) (x : Set.Iio (grid n j)) :
    (eval lim (lower x)).val=x.val := rfl

theorem eval_inner {n : ℕ} {j a : O} (lim : IsSuccLimit a) (x : Blocks (cellWidth n) a) :
    (eval lim (inner (j:=j) x)).val=(coords n j lim x).val := by
  cases x; rfl

theorem eval_upper {n : ℕ} {j a : O} (lim : IsSuccLimit a) :
    (eval lim (upper n j a)).val=cap n j a := rfl

theorem eval_order {n : ℕ} {j a : O} (lim : IsSuccLimit a) (x y : Addr n j a) :
    x<y ↔ eval lim x<eval lim y := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl <;>
    rcases addr_cases y with ⟨q,rfl⟩|⟨c,rfl⟩|rfl
  all_goals change _ ↔ (eval lim _).val < (eval lim _).val
  all_goals simp only [eval_lower,eval_upper,eval_inner]
  · change False ∨ (Fenced.lower=Fenced.lower ∧ p.val<q.val) ↔ p.val<q.val
    simp
  · exact iff_of_true (Or.inl trivial) (p.prop.trans_le (coords n j lim c).prop.1)
  · exact iff_of_true (Or.inl trivial) (p.prop.trans (into_cap lim))
  · exact iff_of_false (by rintro (h|⟨e,_⟩); exact h; cases e)
      (not_lt_of_ge (q.prop.le.trans (coords n j lim b).prop.1))
  · exact inner_order.trans (translated_lt_iff (d := grid n j) (cellWidth_pos n) lim).symm
  · exact iff_of_true (Or.inl trivial) (coords n j lim b).prop.2
  · exact iff_of_false (by rintro (h|⟨e,_⟩); exact h; cases e)
      (not_lt_of_ge (q.prop.le.trans (into_cap lim).le))
  · exact iff_of_false (by rintro (h|⟨e,_⟩); exact h; cases e)
      (not_lt_of_ge (coords n j lim c).prop.2.le)
  · exact iff_of_false (by rintro (h|⟨_,h⟩); exact h; exact (lt_irrefl _) h) (lt_irrefl _)

theorem eval_inj {n : ℕ} {j a : O} (lim : IsSuccLimit a) : Function.Injective (@eval n j a lim) := by
  intro x y eq
  have val := congrArg (fun x : Point (cap n j a) => x.val) eq
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl <;>
    rcases addr_cases y with ⟨q,rfl⟩|⟨c,rfl⟩|rfl
  all_goals simp only [eval_lower,eval_upper,eval_inner] at val
  · exact congrArg lower (Subtype.ext val)
  · exact ((ne_of_lt (p.prop.trans_le (coords n j lim c).prop.1)) val).elim
  · exact ((ne_of_lt (p.prop.trans (into_cap lim))) val).elim
  · exact ((ne_of_gt (q.prop.trans_le (coords n j lim b).prop.1)) val).elim
  · exact congrArg inner ((coords n j lim).injective (Subtype.ext val))
  · exact ((ne_of_lt (coords n j lim b).prop.2) val).elim
  · exact ((ne_of_gt (q.prop.trans (into_cap lim))) val).elim
  · exact ((ne_of_gt (coords n j lim c).prop.2) val).elim
  · rfl

theorem eval_surj {n : ℕ} {j a : O} (lim : IsSuccLimit a) : Function.Surjective (@eval n j a lim) := by
  intro x
  by_cases lo : x.val<grid n j
  · exact ⟨lower ⟨x.val,lo⟩,Subtype.ext rfl⟩
  · rcases lt_or_eq_of_le (show x.val≤cap n j a from x.prop) with lt|eq
    · let t : Set.Ico (grid n j) (grid n j+cellWidth n*a) := ⟨x.val,le_of_not_gt lo,lt⟩
      obtain ⟨b,rfl'⟩ := (coords n j lim).surjective t
      refine ⟨inner b,Subtype.ext ?_⟩
      rw [eval_inner,rfl']
    · exact ⟨upper n j a,Subtype.ext eq.symm⟩

noncomputable def addresses {n : ℕ} {j a : O} (lim : IsSuccLimit a) : Addr n j a ≃ Point (cap n j a) :=
  Equiv.ofBijective (eval lim) ⟨eval_inj lim,eval_surj lim⟩

def tailData (n : ℕ) (ps : List O) (l : ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧ ps.length=l+1 ∧ 2≤l ∧
    ∃ a c, ps.head?=some a ∧ ps.getLast?=some c ∧ PairUpTo n a c

def data (n k : ℕ) (ps : List O) (l : ℕ) : Prop :=
  if k=0 then Fact ps l else if k=1 then False else tailData n ps l

theorem data_inner (n : ℕ) {a : O} (i : Set.Iio a) (ps : List (Set.Iic (cellWidth n))) (l : ℕ) :
    data n (Fenced.tag limitTag (Fenced.inner i)) (ps.map Subtype.val) l ↔
      LocalRows n (limitTag i) ps l := by
  simp only [data,Fenced.tag,show limitTag i+2≠0 by omega,if_false,
    show limitTag i+2≠1 by omega,tailData,LocalRows,List.pairwise_map,
    List.length_map,List.head?_map,List.getLast?_map]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨a,c,ha,hc,p⟩
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨x,z,hx,hz,p⟩
  · rintro ⟨x,z,hx,hz,p⟩
    exact ⟨x.val,z.val,by rw [hx]; rfl,by rw [hz]; rfl,p⟩

theorem sum_inner {n : ℕ} {j a : O} (xs : List (Blocks (cellWidth n) a)) (l : ℕ) :
    @sumRows (Fenced (Set.Iio a)) O (Fenced.tag limitTag) (allowed n j)
      (data n) (xs.map inner) l ↔ sumRows (LocalRows n) xs l := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (∀ y∈xs.map (inner (j:=j)), y.idx=(inner (j:=j) x).idx) ∧
      data n (Fenced.tag limitTag (Fenced.inner x.idx))
        ((inner (j:=j) x).pos::(xs.map (inner (j:=j))).map Cell.pos) l ↔ _
    rw [List.map_map]
    have raw : ((inner (j:=j) x).pos::xs.map (Cell.pos ∘ inner (j:=j))) =
        ((x::xs).map Cell.pos).map Subtype.val := by
      simp only [List.map_cons,List.map_map]
      rfl
    rw [raw,data_inner]
    apply and_congr_left
    intro _
    constructor
    · intro q y ym
      exact Fenced.inner.inj (q _ (List.mem_map.mpr ⟨y,ym,rfl⟩))
    · intro q y ym
      obtain ⟨z,zm,rfl⟩ := List.mem_map.mp ym
      exact congrArg Fenced.inner (q z zm)

theorem native_inner {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (xs : List (Blocks (cellWidth n) a)) (l : ℕ) :
    view Fact (cap n j a) true ((xs.map inner).map (eval lim)) l ↔
      Native n ((xs.map (coords n j lim))) l := by
  have vals : (((xs.map (inner (j:=j))).map (eval lim)).map Subtype.val) =
      ((xs.map (coords n j lim)).map Subtype.val) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro p _
    exact eval_inner lim p
  constructor
  · intro h
    have f := h.1
    rw [vals] at f
    exact f
  · intro h
    refine ⟨?_,Or.inl ?_⟩
    · rwa [vals]
    · intro y ym
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp ym
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp pm
      exact (coords n j lim q).prop.2

theorem native_eq_sum_inner {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (exactness : ∀ z, grid n j≤z → z<cap n j a → ExactAt n z)
    (xs : List (Blocks (cellWidth n) a)) (l : ℕ) :
    view Fact (cap n j a) true ((xs.map inner).map (eval lim)) l ↔
    @sumRows (Fenced (Set.Iio a)) O (Fenced.tag limitTag) (allowed n j)
      (data n) (xs.map inner) l := by
  have r := (scaledTailIso lim exactness).rows xs l
  exact (native_inner lim xs l).trans (r.symm.trans (sum_inner xs l).symm)

theorem lower_of_val {n : ℕ} {j a : O} (lim : IsSuccLimit a) {p : Addr n j a}
    (lt : (eval lim p).val<grid n j) : p.idx=.lower := by
  rcases addr_cases p with ⟨x,rfl⟩|⟨b,rfl⟩|rfl
  · rfl
  · exact ((not_lt_of_ge (coords n j lim b).prop.1) lt).elim
  · exact ((not_lt_of_ge (into_cap lim).le) lt).elim

theorem lower_val {n : ℕ} {j a : O} (lim : IsSuccLimit a) {p : Addr n j a}
    (h : p.idx=.lower) : (eval lim p).val=p.pos ∧ p.pos<grid n j := by
  rcases addr_cases p with ⟨x,rfl⟩|⟨b,rfl⟩|rfl
  · exact ⟨rfl,x.prop⟩
  · cases h
  · cases h

theorem inner_of_val {n : ℕ} {j a : O} (lim : IsSuccLimit a) {p : Addr n j a}
    (lo : grid n j≤(eval lim p).val) (hi : (eval lim p).val<cap n j a) :
    ∃ b, p=inner b := by
  rcases addr_cases p with ⟨x,rfl⟩|⟨b,rfl⟩|rfl
  · exact ((not_lt_of_ge lo) x.prop).elim
  · exact ⟨b,rfl⟩
  · exact (lt_irrefl _ hi).elim

private theorem all_inner {n : ℕ} {j a : O} {xs : List (Addr n j a)}
    (per : ∀ x∈xs, ∃ z, x=inner z) :
    ∃ zs : List (Blocks (cellWidth n) a), xs=zs.map inner := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨z,rfl⟩ := per x List.mem_cons_self
    obtain ⟨zs,rfl⟩ := ih (fun y ym => per y (List.mem_cons_of_mem _ ym))
    exact ⟨z::zs,rfl⟩

private theorem not_lower_roof_at_cap {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (skip : ∀ ys, ys.getLast?=some (cap n j a) → ¬ Fact ys 1)
    (x : Addr n j a) (xs : List (Addr n j a)) {l : ℕ}
    (f : view Fact (cap n j a) true ((x::xs).map (eval lim)) l)
    {z : Addr n j a} (zl : (x::xs).getLast?=some z) : (eval lim z).val<cap n j a := by
  rcases f.2 with below|⟨_,step⟩
  · have m : z∈x::xs := by
      obtain ⟨ps,eq⟩ := List.getLast?_eq_some_iff.mp zl
      rw [eq]; simp
    exact below _ (List.mem_map.mpr ⟨z,m,rfl⟩)
  · subst l
    apply lt_of_le_of_ne (eval lim z).prop
    intro eq
    apply skip _ _ f.1
    rw [List.map_map,List.getLast?_map,zl]
    exact congrArg some eq

theorem native_confined {n : ℕ} {j a : O} (lim : IsSuccLimit a) (jl : IsSuccLimit j)
    (exactness : ∀ z, grid n j≤z → z<cap n j a → ExactAt n z)
    (skip : ∀ ys, ys.getLast?=some (cap n j a) → ¬ Fact ys 1)
    (x : Addr n j a) (xs : List (Addr n j a)) {l : ℕ}
    (f : view Fact (cap n j a) true ((x::xs).map (eval lim)) l) :
    (∀ y∈x::xs, y.idx=.lower) ∨ ∃ ys : List (Blocks (cellWidth n) a), x::xs=ys.map inner := by
  let L := (x::xs).map (fun y => (eval lim y).val)
  have fact : Fact L l := by
    have ff := f.1
    rw [List.map_map] at ff
    exact ff
  obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
  have last : L.getLast?=some (eval lim z).val := by unfold L; rw [List.getLast?_map,zl]; rfl
  have under := not_lower_roof_at_cap lim skip x xs f zl
  have inc := (fact_shape fact).1.1
  have before (y : Addr n j a) (ym : y∈x::xs) : (eval lim x).val≤(eval lim y).val ∧
      (eval lim y).val≤(eval lim z).val := by
    have vmem : (eval lim y).val∈L := List.mem_map.mpr ⟨y,ym,rfl⟩
    have lo : (eval lim x).val≤(eval lim y).val := by
      rcases List.mem_cons.mp ym with rfl|tail
      · rfl
      · exact ((List.pairwise_cons.mp inc).1 _ (List.mem_map.mpr ⟨y,tail,rfl⟩)).le
    obtain ⟨init,eq⟩ := List.getLast?_eq_some_iff.mp last
    rw [eq] at inc vmem
    refine ⟨lo,?_⟩
    rcases List.mem_append.mp vmem with init|last
    · exact ((List.pairwise_append.mp inc).2.2 _ init _ (by simp)).le
    · have e := List.mem_singleton.mp last
      exact e.le
  by_cases loc : (eval lim z).val<grid n j
  · exact Or.inl (fun y ym => lower_of_val lim ((before y ym).2.trans_lt loc))
  · obtain ⟨_,_,_,u,head,endp⟩ := (exactness _ (le_of_not_gt loc) under _ _ last).mp fact
    have hx : (eval lim x).val=u := Option.some.inj head
    have ax : grid n j≤(eval lim x).val := by
      rw [hx]
      exact no_cross_limit_cut jl endp (le_of_not_gt loc)
    exact Or.inr (all_inner (fun y ym =>
      inner_of_val lim (ax.trans (before y ym).1) ((before y ym).2.trans_lt under)))

theorem native_eq_sum_lower {n : ℕ} {j a : O} (lim : IsSuccLimit a)
    (x : Addr n j a) (xs : List (Addr n j a)) (l : ℕ)
    (lo : ∀ y∈x::xs, y.idx=.lower) :
    view Fact (cap n j a) true ((x::xs).map (eval lim)) l ↔
    @sumRows (Fenced (Set.Iio a)) O (Fenced.tag limitTag) (allowed n j)
      (data n) (x::xs) l := by
  have hx := lo x List.mem_cons_self
  have vals : (((x::xs).map (eval lim)).map Subtype.val)=(x::xs).map Cell.pos := by
    rw [List.map_map]
    exact List.map_congr_left (fun y ym => (lower_val lim (lo y ym)).1)
  have mask : ∀ z∈((x::xs).map (eval lim)), z.val<cap n j a := by
    intro z zm
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp zm
    obtain ⟨eq,h⟩ := lower_val lim (lo y ym)
    exact eq.symm ▸ h.trans (into_cap lim)
  change (_ ∧ _) ↔ ((∀ y∈xs,y.idx=x.idx) ∧ data n (Fenced.tag limitTag x.idx) ((x::xs).map Cell.pos) l)
  rw [vals,hx]
  simp only [data,Fenced.tag]
  have eq : ∀ y∈xs, y.idx=.lower := fun y ym => lo y (List.mem_cons_of_mem _ ym)
  exact ⟨fun f => ⟨eq,f.1⟩,fun f => ⟨f.2,Or.inl mask⟩⟩

theorem native_eq_sum {n : ℕ} {j a : O} (lim : IsSuccLimit a) (jl : IsSuccLimit j)
    (exactness : ∀ z, grid n j≤z → z<cap n j a → ExactAt n z)
    (skip : ∀ ys, ys.getLast?=some (cap n j a) → ¬ Fact ys 1)
    (xs : List (Addr n j a)) (l : ℕ) :
    view Fact (cap n j a) true (xs.map (eval lim)) l ↔
      @sumRows (Fenced (Set.Iio a)) O (Fenced.tag limitTag) (allowed n j) (data n) xs l := by
  cases xs with
  | nil =>
    exact ⟨fun h => by have f : Fact [] l := h.1; simp [Fact] at f,False.elim⟩
  | cons x xs =>
    constructor
    · intro f
      rcases native_confined lim jl exactness skip x xs f with lower|⟨ys,e⟩
      · exact (native_eq_sum_lower lim x xs l lower).mp f
      · rw [e] at f ⊢
        exact (native_eq_sum_inner lim exactness ys l).mp f
    · intro s
      have same : ∀ y∈xs, y.idx=x.idx := s.1
      have allSame : ∀ y∈x::xs, y.idx=x.idx := by
        intro y ym
        rcases List.mem_cons.mp ym with rfl|tail
        · rfl
        · exact same y tail
      rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
      · exact (native_eq_sum_lower lim _ _ l allSame).mpr s
      · have h : ∀ y∈(inner (j:=j) b)::xs, ∃ z, y=inner z := by
          intro y ym
          have eq := allSame y ym
          rcases addr_cases y with ⟨p,rfl⟩|⟨v,rfl⟩|rfl
          · cases eq
          · exact ⟨v,rfl⟩
          · cases eq
        obtain ⟨ys,e⟩ := all_inner h
        rw [e] at s ⊢
        exact (native_eq_sum_inner lim exactness ys l).mpr s
      · have impossible := s.2
        change data n (Fenced.tag limitTag (Fenced.upper : Fenced (Set.Iio a))) _ l at impossible
        simp [data,Fenced.tag] at impossible

noncomputable def fencedRows {n : ℕ} {j a : O} (lim : IsSuccLimit a) (jl : IsSuccLimit j)
    (exactness : ∀ z, grid n j≤z → z<cap n j a → ExactAt n z)
    (skip : ∀ ys, ys.getLast?=some (cap n j a) → ¬ Fact ys 1) :
    RowIso (X := Addr n j a) (sumRows (data n)) (view Fact (cap n j a) true) where
  equiv := addresses lim
  order := eval_order lim
  rows xs l := (native_eq_sum lim jl exactness skip xs l).symm

private noncomputable def reverseIso {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} (r : RowIso R S) : RowIso S R where
  equiv := r.equiv.symm
  order a b := by
    have h := (r.order (r.equiv.symm a) (r.equiv.symm b)).symm
    simpa only [Equiv.apply_symm_apply] using h
  rows ys l := by
    have h := (r.rows (ys.map r.equiv.symm) l).symm
    simpa [List.map_map,Function.comp_def] using h

theorem addr_prefix {n : ℕ} {j a : O} (lim : IsSuccLimit a) {x : Point (cap n j a)}
    (lo : x.val<grid n j) :
    (addresses lim).symm x=lower ⟨x.val,lo⟩ := by
  apply (addresses lim).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext rfl

theorem addr_top {n : ℕ} {j a : O} (lim : IsSuccLimit a) {x : Point (cap n j a)}
    (top : x.val=cap n j a) :
    (addresses lim).symm x=upper n j a := by
  apply (addresses lim).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext top

open PureGameTypes
open PureTailChart (PureOrdinalEquivalent pushCap pushCap_old pushCap_top)

noncomputable def localChart {n : ℕ} {j a b : O} (la : IsSuccLimit a) (lb : IsSuccLimit b)
    (jl : IsSuccLimit j) (ec : cap n j a<cap n j b)
    (oldA : ∀ z, grid n j≤z → z<cap n j a → ExactAt n z)
    (oldB : ∀ z, grid n j≤z → z<cap n j b → ExactAt n z)
    (skipA : ∀ ys, ys.getLast?=some (cap n j a) → ¬ Fact ys 1)
    (skipB : ∀ ys, ys.getLast?=some (cap n j b) → ¬ Fact ys 1)
    (pure : PureOrdinalEquivalent a b)
    {arity : ℕ} (pars : Fin arity → Point (cap n j a))
    (fixed : ∀ i, (pars i).val<grid n j ∨ (pars i).val=cap n j a) :
    LocalFencedChart (view Fact (cap n j a) true) (view Fact (cap n j b) true)
      pars (pushCap ec ∘ pars) where
  I := Set.Iio a
  J := Set.Iio b
  U := O
  orderI := inferInstance
  orderJ := inferInstance
  orderU := inferInstance
  allowed := allowed n j
  data := data n
  source := reverseIso (fencedRows la jl oldA skipA)
  target := reverseIso (fencedRows lb jl oldB skipB)
  pins := by
    intro i
    rcases fixed i with lo|top
    · have tr : (pushCap ec (pars i)).val=(pars i).val := by
        rw [pushCap_old ec _ (lo.trans (into_cap la))]
      have trlo : (pushCap ec (pars i)).val<grid n j := tr.trans_lt lo
      change (((addresses la).symm (pars i)).idx=.lower ∧
        ((addresses lb).symm (pushCap ec (pars i))).idx=.lower) ∨ _
      rw [addr_prefix la lo,addr_prefix lb trlo]
      exact Or.inl ⟨rfl,rfl⟩
    · have p : pars i=(⟨cap n j a,show cap n j a≤cap n j a from le_rfl⟩ : Point (cap n j a)) :=
        Subtype.ext top
      change _ ∨ (((addresses la).symm (pars i)).idx=.upper ∧
        ((addresses lb).symm (pushCap ec (pars i))).idx=.upper)
      have q : (pushCap ec (pars i)).val=cap n j b := by rw [p,pushCap_top]
      rw [addr_top la top,addr_top lb q]
      exact Or.inr ⟨rfl,rfl⟩
  same := by
    intro i
    change ((addresses la).symm (pars i)).pos=((addresses lb).symm (pushCap ec (pars i))).pos
    rcases fixed i with lo|top
    · have tr : (pushCap ec (pars i)).val=(pars i).val := by
        rw [pushCap_old ec _ (lo.trans (into_cap la))]
      have trlo : (pushCap ec (pars i)).val<grid n j := tr.trans_lt lo
      rw [addr_prefix la lo,addr_prefix lb trlo]
      exact tr.symm
    · have p : pars i=(⟨cap n j a,show cap n j a≤cap n j a from le_rfl⟩ : Point (cap n j a)) :=
        Subtype.ext top
      have q : (pushCap ec (pars i)).val=cap n j b := by rw [p,pushCap_top]
      rw [addr_top la top,addr_top lb q]
      rfl
  pure_equiv := pure

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledFence

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledFence.fencedRows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ScaledFence.localChart

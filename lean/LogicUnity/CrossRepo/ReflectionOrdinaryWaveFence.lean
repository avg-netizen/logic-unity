import LogicUnity.CrossRepo.ReflectionOrdinaryWaveTail

namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveFence
open Ordinal Order TaggedSumGame RightClosedCells TranslatedCells OrdinaryWaveTail
open TransfiniteWaveInduction (rho D H D_mono CorrectAt)
abbrev O := Ordinal.{0}

noncomputable def cap (j a : O) := D j+w*a

def allowed (j : O) (k : ℕ) (u : O) : Prop :=
  if k=0 then u<D j else if k=1 then u=0 else u≤w ∧ (0<u ∨ k=3)

abbrev Addr (j a : O) :=
  Cell (Fenced (Set.Iio a)) O (Fenced.tag limitTag) (allowed j)

theorem into_cap {j a : O} (lim : IsSuccLimit a) : D j<cap j a :=
  lt_add_of_pos_right _ (by
    have h := (isNormal_mul_right w_pos).strictMono (show 0<a from lim.bot_lt)
    rwa [mul_zero] at h)

def lower {j a : O} (p : Set.Iio (D j)) : Addr j a :=
  ⟨.lower,p.val,by have hp : p.val<D j := p.prop; simp [Fenced.tag,allowed,hp]⟩

def upper (j a : O) : Addr j a :=
  ⟨.upper,0,by simp [allowed,Fenced.tag]⟩

def inner {j a : O} (x : Blocks w a) : Addr j a :=
  ⟨.inner x.idx,x.pos.val,by
    simp only [Fenced.tag,allowed,show limitTag x.idx+2≠0 by omega,if_false,
      show limitTag x.idx+2≠1 by omega]
    exact ⟨x.pos.prop,x.enabled.imp_right (fun h => by omega)⟩⟩

theorem inner_order {j a : O} {x y : Blocks w a} :
    inner (j:=j) x < inner y ↔ x<y := by
  change (x.idx<y.idx ∨ (Fenced.inner x.idx=Fenced.inner y.idx ∧ x.pos.val<y.pos.val)) ↔ _
  rw [Fenced.inner.injEq]
  rfl

theorem addr_cases {j a : O} (x : Addr j a) :
    (∃ p, x=lower p) ∨ (∃ b, x=inner b) ∨ x=upper j a := by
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

noncomputable def eval {j a : O} (lim : IsSuccLimit a) (x : Addr j a) : Point (cap j a) := by
  rcases x with ⟨idx,p,h⟩
  cases idx with
  | lower =>
    have pd : p<D j := by simpa [allowed,Fenced.tag] using h
    exact ⟨p,pd.le.trans (into_cap lim).le⟩
  | upper => exact ⟨cap j a,show cap j a≤cap j a from le_rfl⟩
  | inner i =>
    simp only [Fenced.tag,allowed,show limitTag i+2≠0 by omega,if_false,
      show limitTag i+2≠1 by omega] at h
    let b : Blocks w a := ⟨i,⟨p,h.1⟩,h.2.imp_right (fun q => by omega)⟩
    exact ⟨(coords j lim b).val,(coords j lim b).prop.2.le⟩

theorem eval_lower {j a : O} (lim : IsSuccLimit a) (x : Set.Iio (D j)) :
    (eval lim (lower x)).val=x.val := rfl

theorem eval_inner {j a : O} (lim : IsSuccLimit a) (x : Blocks w a) :
    (eval lim (inner (j:=j) x)).val=(coords j lim x).val := by
  cases x; rfl

theorem eval_upper {j a : O} (lim : IsSuccLimit a) :
    (eval lim (upper j a)).val=cap j a := rfl

theorem eval_order {j a : O} (lim : IsSuccLimit a) (x y : Addr j a) :
    x<y ↔ eval lim x<eval lim y := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl <;>
    rcases addr_cases y with ⟨q,rfl⟩|⟨c,rfl⟩|rfl
  all_goals change _ ↔ (eval lim _).val < (eval lim _).val
  all_goals simp only [eval_lower,eval_upper,eval_inner]
  · change False ∨ (Fenced.lower=Fenced.lower ∧ p.val<q.val) ↔ p.val<q.val
    simp
  · exact iff_of_true (Or.inl trivial) (p.prop.trans_le (coords j lim c).prop.1)
  · exact iff_of_true (Or.inl trivial) (p.prop.trans (into_cap lim))
  · exact iff_of_false (by rintro (h|⟨e,_⟩); exact h; cases e)
      (not_lt_of_ge (q.prop.le.trans (coords j lim b).prop.1))
  · exact inner_order.trans (translated_lt_iff (d := D j) w_pos lim).symm
  · exact iff_of_true (Or.inl trivial) (coords j lim b).prop.2
  · exact iff_of_false (by rintro (h|⟨e,_⟩); exact h; cases e)
      (not_lt_of_ge (q.prop.le.trans (into_cap lim).le))
  · exact iff_of_false (by rintro (h|⟨e,_⟩); exact h; cases e)
      (not_lt_of_ge (coords j lim c).prop.2.le)
  · exact iff_of_false (by rintro (h|⟨_,h⟩); exact h; exact (lt_irrefl _) h) (lt_irrefl _)

theorem eval_inj {j a : O} (lim : IsSuccLimit a) : Function.Injective (@eval j a lim) := by
  intro x y eq
  have val := congrArg (fun x : Point (cap j a) => x.val) eq
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl <;>
    rcases addr_cases y with ⟨q,rfl⟩|⟨c,rfl⟩|rfl
  all_goals simp only [eval_lower,eval_upper,eval_inner] at val
  · exact congrArg lower (Subtype.ext val)
  · exact ((ne_of_lt (p.prop.trans_le (coords j lim c).prop.1)) val).elim
  · exact ((ne_of_lt (p.prop.trans (into_cap lim))) val).elim
  · exact ((ne_of_gt (q.prop.trans_le (coords j lim b).prop.1)) val).elim
  · exact congrArg inner ((coords j lim).injective (Subtype.ext val))
  · exact ((ne_of_lt (coords j lim b).prop.2) val).elim
  · exact ((ne_of_gt (q.prop.trans (into_cap lim))) val).elim
  · exact ((ne_of_gt (coords j lim c).prop.2) val).elim
  · rfl

theorem eval_surj {j a : O} (lim : IsSuccLimit a) : Function.Surjective (@eval j a lim) := by
  intro x
  by_cases lo : x.val<D j
  · exact ⟨lower ⟨x.val,lo⟩,Subtype.ext rfl⟩
  · rcases lt_or_eq_of_le (show x.val≤cap j a from x.prop) with lt|eq
    · let t : Set.Ico (D j) (D j+w*a) := ⟨x.val,le_of_not_gt lo,lt⟩
      obtain ⟨b,rfl'⟩ := (coords j lim).surjective t
      refine ⟨inner b,Subtype.ext ?_⟩
      rw [eval_inner,rfl']
    · exact ⟨upper j a,Subtype.ext eq.symm⟩

noncomputable def addresses {j a : O} (lim : IsSuccLimit a) : Addr j a ≃ Point (cap j a) :=
  Equiv.ofBijective (eval lim) ⟨eval_inj lim,eval_surj lim⟩

def data (k : ℕ) (ps : List O) (l : ℕ) : Prop :=
  if k=0 then Fact ps l else if k=1 then False else
    ps.Pairwise (· < ·) ∧ ps.length=l+1 ∧ 2≤l ∧
      ps.head?=some rho ∧ ps.getLast?=some w

private theorem mem_of_last {X : Type*} {xs : List X} {z : X}
    (last : xs.getLast?=some z) : z∈xs := by
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
  simp

private theorem between {X : Type*} [LinearOrder X]
    {x z y : X} {xs : List X} (inc : (x::xs).Pairwise (· < ·))
    (last : (x::xs).getLast?=some z) (ym : y∈x::xs) : x≤y ∧ y≤z := by
  constructor
  · rcases List.mem_cons.mp ym with e|rest
    · rw [e]
    · exact ((List.pairwise_cons.mp inc).1 _ rest).le
  · obtain ⟨ps,eq⟩ := List.getLast?_eq_some_iff.mp last
    rw [eq] at inc ym
    rcases List.mem_append.mp ym with old|atEnd
    · exact ((List.pairwise_append.mp inc).2.2 _ old _ (by simp)).le
    · have e : y=z := by simpa using atEnd
      exact e.le

theorem idx_lower_of_val {j a : O} (lim : IsSuccLimit a) {x : Addr j a}
    (lo : (eval lim x).val<D j) : x.idx=.lower := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
  · rfl
  · exact ((not_lt_of_ge (coords j lim b).prop.1) lo).elim
  · exact ((not_lt_of_ge (into_cap lim).le) lo).elim

theorem inner_of_val {j a : O} (lim : IsSuccLimit a) {x : Addr j a}
    (lo : D j≤(eval lim x).val) (hi : (eval lim x).val<cap j a) :
    ∃ b, x=inner b := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
  · exact ((not_lt_of_ge lo) p.prop).elim
  · exact ⟨b,rfl⟩
  · exact (lt_irrefl _ hi).elim

theorem prefix_val {j a : O} (lim : IsSuccLimit a) {x : Addr j a} (idx : x.idx=.lower) :
    (eval lim x).val=x.pos ∧ x.pos<D j := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
  · exact ⟨rfl,p.prop⟩
  · cases idx
  · cases idx

theorem inner_val {j a : O} (lim : IsSuccLimit a) {x : Addr j a} {i : Set.Iio a}
    (idx : x.idx=.inner i) : (eval lim x).val=D (j+i.val)+x.pos := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
  · cases idx
  · have eq : b.idx=i := Fenced.inner.inj idx
    rw [eval_inner,coords_val,D_shift,eq]
    rfl
  · cases idx

theorem upper_val {j a : O} (lim : IsSuccLimit a) {x : Addr j a} (idx : x.idx=.upper) :
    (eval lim x).val=cap j a := by
  rcases addr_cases x with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
  · cases idx
  · cases idx
  · rfl

theorem native_data {j a : O} (lim : IsSuccLimit a) (jl : IsSuccLimit j)
    (old : ∀ b, D j≤b → b<cap j a → CorrectAt b)
    (skipOne : ∀ ys, ys.getLast?=some (cap j a) → ¬ Fact ys 1)
    (x : Addr j a) (xs : List (Addr j a)) (l : ℕ)
    (f : view Fact (cap j a) true ((x::xs).map (eval lim)) l) :
    (∀ y∈xs, y.idx=x.idx) ∧
      data (Fenced.tag limitTag x.idx) ((x::xs).map Cell.pos) l := by
  let val := fun y : Addr j a => (eval lim y).val
  let ys := (x::xs).map val
  have fact : Fact ys l := by
    change Fact ((x::xs).map (Subtype.val ∘ eval lim)) l
    rw [←List.map_map]
    exact f.1
  obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
  have last : ys.getLast?=some (val z) := by unfold ys; rw [List.getLast?_map,zl]; rfl
  have under : val z<cap j a := by
    rcases f.2 with lt|⟨_,one⟩
    · exact lt _ (List.mem_map.mpr ⟨z,mem_of_last zl,rfl⟩)
    · subst l
      exact lt_of_le_of_ne (eval lim z).prop (fun eq => skipOne ys (last.trans (congrArg some eq)) fact)
  have increasing : ys.Pairwise (· < ·) := (fact_shape fact).1.1
  have bd (y : Addr j a) (ym : y∈x::xs) : val x≤val y ∧ val y≤val z := by
    change (val x::xs.map val).Pairwise _ at increasing
    change (val x::xs.map val).getLast?=_ at last
    exact between increasing last (List.mem_map.mpr ⟨y,ym,rfl⟩)
  by_cases below : val z<D j
  · have idx (y : Addr j a) (ym : y∈x::xs) : y.idx=.lower :=
      idx_lower_of_val lim ((bd y ym).2.trans_lt below)
    have hx' := idx x List.mem_cons_self
    refine ⟨fun y ym => (idx y (List.mem_cons_of_mem _ ym)).trans hx'.symm,?_⟩
    rw [hx']
    have same : ys=(x::xs).map Cell.pos := List.map_congr_left
      (fun y ym => (prefix_val lim (idx y ym)).1)
    simpa [data,Fenced.tag,←same] using fact
  · obtain ⟨inc,len,step,k,kz,kh⟩ := (old _ (le_of_not_gt below) under _ _ last).mp fact
    have hx : val x=H k := Option.some.inj kh
    have jk : j≤k := by
      by_contra! kj
      apply below
      rw [kz,←succ_eq_add_one]
      exact D_mono (jl.isSuccPrelimit.succ_lt kj)
    let q := k-j
    have qsum : j+q=k := Ordinal.add_sub_cancel_of_le jk
    have kua : k<j+a := by
      have h := under
      rw [kz,cap,←D_shift] at h
      exact (lt_add_one k).trans (D_mono.lt_iff_lt.mp h)
    have qa : q<a := (isNormal_add_right j).strictMono.lt_iff_lt.mp (by rwa [qsum])
    let i : Set.Iio a := ⟨q,qa⟩
    have xe : x=inner (headCell i) := by
      apply eval_inj lim
      apply Subtype.ext
      rw [eval_inner,coords_head,show j+i.val=k from qsum]
      exact hx
    have ze : z=inner (roofCell i) := by
      apply eval_inj lim
      apply Subtype.ext
      rw [eval_inner,coords_roof,show j+i.val=k from qsum]
      exact kz
    have mid : ∀ y∈x::xs, y.idx=.inner i := by
      intro y ym
      obtain ⟨lo,hi⟩ := bd y ym
      have xd : D j≤val x := by change D j≤(eval lim x).val; rw [xe,eval_inner]; exact (coords j lim _).prop.1
      obtain ⟨b,be⟩ := inner_of_val lim (xd.trans lo) (hi.trans_lt under)
      have b_lo : evaluate (headCell i)≤evaluate b := by
        change (eval lim x).val≤(eval lim y).val at lo
        rw [xe,be,eval_inner,eval_inner] at lo
        exact (isNormal_add_right (D j)).strictMono.le_iff_le.mp lo
      have b_hi : evaluate b≤evaluate (roofCell i) := by
        change (eval lim y).val≤(eval lim z).val at hi
        rw [be,ze,eval_inner,eval_inner] at hi
        exact (isNormal_add_right (D j)).strictMono.le_iff_le.mp hi
      rw [be]
      exact congrArg Fenced.inner (same_index_of_between (x := headCell i) (z := roofCell i) w_pos rfl b_lo b_hi)
    have xi := mid x List.mem_cons_self
    refine ⟨fun y ym => (mid y (List.mem_cons_of_mem _ ym)).trans xi.symm,?_⟩
    rw [xi]
    simp only [data,Fenced.tag,show limitTag i+2≠0 by omega,show limitTag i+2≠1 by omega,if_false]
    refine ⟨List.pairwise_map.mpr ?_,by simpa [ys] using len,step,?_,?_⟩
    · exact (List.pairwise_map.mp inc).imp_of_mem (fun ym zm h => by
        change (eval lim _).val<(eval lim _).val at h
        rw [inner_val lim (mid _ ym),inner_val lim (mid _ zm)] at h
        exact (isNormal_add_right _).strictMono.lt_iff_lt.mp h)
    · simp only [List.head?_map,List.head?_cons,Option.map_some]
      rw [xe]
      rfl
    · rw [List.getLast?_map,zl,Option.map_some,ze]
      rfl

theorem data_native {j a : O} (lim : IsSuccLimit a)
    (old : ∀ b, D j≤b → b<cap j a → CorrectAt b)
    (x : Addr j a) (xs : List (Addr j a)) (l : ℕ)
    (same : ∀ y∈xs, y.idx=x.idx)
    (raw : data (Fenced.tag limitTag x.idx) ((x::xs).map Cell.pos) l) :
    view Fact (cap j a) true ((x::xs).map (eval lim)) l := by
  have allSame (y : Addr j a) (ym : y∈x::xs) : y.idx=x.idx := by
    rcases List.mem_cons.mp ym with e|rest
    · rw [e]
    · exact same y rest
  let val := fun y : Addr j a => (eval lim y).val
  let ys := (x::xs).map val
  have build (f : Fact ys l) (lt : ∀ y∈x::xs, val y<cap j a) :
      view Fact (cap j a) true ((x::xs).map (eval lim)) l := by
    refine ⟨?_,Or.inl ?_⟩
    · rw [List.map_map]; exact f
    · intro p pm
      obtain ⟨y,ym,rfl⟩ := List.mem_map.mp pm
      exact lt y ym
  cases eq : x.idx with
  | upper => simp [eq,Fenced.tag,data] at raw
  | lower =>
    have pv (y : Addr j a) (ym : y∈x::xs) := prefix_val lim ((allSame y ym).trans eq)
    have e : ys=(x::xs).map Cell.pos :=
      List.map_congr_left (fun y ym => (pv y ym).1)
    apply build
    · rw [e]
      simpa [eq,Fenced.tag,data] using raw
    · intro y ym
      change (eval lim y).val<cap j a
      rw [(pv y ym).1]
      exact (pv y ym).2.trans (into_cap lim)
  | inner i =>
    have ri (y : Addr j a) (ym : y∈x::xs) := inner_val lim ((allSame y ym).trans eq)
    have under (y : Addr j a) (ym : y∈x::xs) : val y<cap j a := by
      rcases addr_cases y with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
      · cases ((allSame _ ym).trans eq)
      · exact (coords j lim b).prop.2
      · cases ((allSame _ ym).trans eq)
    simp only [eq,Fenced.tag,data,show limitTag i+2≠0 by omega,
      show limitTag i+2≠1 by omega,if_false] at raw
    obtain ⟨inc,len,step,hx,hz⟩ := raw
    obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
    have hz' : z.pos=w := by
      rwa [List.getLast?_map,zl,Option.map_some,Option.some.injEq] at hz
    have last : ys.getLast?=some (val z) := by unfold ys; rw [List.getLast?_map,zl]; rfl
    apply build _ under
    have zlow : D j≤val z := by
      rcases addr_cases z with ⟨p,rfl⟩|⟨b,rfl⟩|rfl
      · cases ((allSame _ (mem_of_last zl)).trans eq)
      · exact (coords j lim b).prop.1
      · cases ((allSame _ (mem_of_last zl)).trans eq)
    apply (old _ zlow (under z (mem_of_last zl)) _ _ last).mpr
    refine ⟨List.pairwise_map.mpr ?_,by simpa [ys] using len,step,j+i.val,?_,?_⟩
    · exact (List.pairwise_map.mp inc).imp_of_mem (fun ym zm h => by
        change (eval lim _).val<(eval lim _).val
        rw [ri _ ym,ri _ zm]
        exact (isNormal_add_right _).strictMono h)
    · change (eval lim z).val=D ((j+i.val)+1)
      rw [ri _ (mem_of_last zl),hz',TransfiniteWaveInduction.D_succ]
      exact (add_assoc _ _ _).symm
    · change some (eval lim x).val=some (H (j+i.val))
      have h : x.pos=rho := Option.some.inj hx
      rw [ri _ List.mem_cons_self,h,H]

/-- Full chart, including the frozen prefix and the paired masked cap.
Only the moving interval needs the ordinary classification. The common
prefix may contain older long waves. The cap has no unmasked step-one row. -/
noncomputable def fencedRows {j a : O} (lim : IsSuccLimit a) (jl : IsSuccLimit j)
    (old : ∀ b, D j≤b → b<cap j a → CorrectAt b)
    (skipOne : ∀ ys, ys.getLast?=some (cap j a) → ¬ Fact ys 1) :
    RowIso (X := Addr j a) (sumRows data) (view Fact (cap j a) true) where
  equiv := addresses lim
  order := eval_order lim
  rows xs l := by
    cases xs with
    | nil =>
      exact ⟨False.elim,fun h => by
        have f : Fact [] l := h.1
        simp [Fact] at f⟩
    | cons x xs =>
      exact ⟨fun h => data_native lim old x xs l h.1 h.2,native_data lim jl old skipOne x xs l⟩

private noncomputable def reverseIso {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} (r : RowIso R S) : RowIso S R where
  equiv := r.equiv.symm
  order a b := by
    have h := (r.order (r.equiv.symm a) (r.equiv.symm b)).symm
    simpa only [Equiv.apply_symm_apply] using h
  rows ys l := by
    have h := (r.rows (ys.map r.equiv.symm) l).symm
    simpa [List.map_map,Function.comp_def] using h

theorem addr_prefix {j a : O} (lim : IsSuccLimit a) {x : Point (cap j a)}
    (lo : x.val<D j) :
    (addresses lim).symm x=lower ⟨x.val,lo⟩ := by
  apply (addresses lim).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext rfl

theorem addr_top {j a : O} (lim : IsSuccLimit a) {x : Point (cap j a)}
    (top : x.val=cap j a) :
    (addresses lim).symm x=upper j a := by
  apply (addresses lim).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext top

open PureGameTypes
open PureTailChart (PureOrdinalEquivalent pushCap pushCap_old pushCap_top)

noncomputable def localChart {j a b : O} (la : IsSuccLimit a) (lb : IsSuccLimit b)
    (jl : IsSuccLimit j) (ec : cap j a<cap j b)
    (oldA : ∀ z, D j≤z → z<cap j a → CorrectAt z)
    (oldB : ∀ z, D j≤z → z<cap j b → CorrectAt z)
    (skipA : ∀ ys, ys.getLast?=some (cap j a) → ¬ Fact ys 1)
    (skipB : ∀ ys, ys.getLast?=some (cap j b) → ¬ Fact ys 1)
    (pure : PureOrdinalEquivalent a b)
    {n : ℕ} (pars : Fin n → Point (cap j a))
    (fixed : ∀ i, (pars i).val<D j ∨ (pars i).val=cap j a) :
    LocalFencedChart (view Fact (cap j a) true) (view Fact (cap j b) true)
      pars (pushCap ec ∘ pars) where
  I := Set.Iio a
  J := Set.Iio b
  U := O
  orderI := inferInstance
  orderJ := inferInstance
  orderU := inferInstance
  allowed := allowed j
  data := data
  source := reverseIso (fencedRows la jl oldA skipA)
  target := reverseIso (fencedRows lb jl oldB skipB)
  pins := by
    intro i
    rcases fixed i with lo|top
    · have tr : (pushCap ec (pars i)).val=(pars i).val := by
        rw [pushCap_old ec _ (lo.trans (into_cap la))]
      have trlo : (pushCap ec (pars i)).val<D j := tr.trans_lt lo
      change (((addresses la).symm (pars i)).idx=.lower ∧
        ((addresses lb).symm (pushCap ec (pars i))).idx=.lower) ∨ _
      rw [addr_prefix la lo,addr_prefix lb trlo]
      exact Or.inl ⟨rfl,rfl⟩
    · have p : pars i=(⟨cap j a,show cap j a≤cap j a from le_rfl⟩ : Point (cap j a)) :=
        Subtype.ext top
      change _ ∨ (((addresses la).symm (pars i)).idx=.upper ∧
        ((addresses lb).symm (pushCap ec (pars i))).idx=.upper)
      have q : (pushCap ec (pars i)).val=cap j b := by rw [p,pushCap_top]
      rw [addr_top la top,addr_top lb q]
      exact Or.inr ⟨rfl,rfl⟩
  same := by
    intro i
    change ((addresses la).symm (pars i)).pos=((addresses lb).symm (pushCap ec (pars i))).pos
    rcases fixed i with lo|top
    · have tr : (pushCap ec (pars i)).val=(pars i).val := by
        rw [pushCap_old ec _ (lo.trans (into_cap la))]
      have trlo : (pushCap ec (pars i)).val<D j := tr.trans_lt lo
      rw [addr_prefix la lo,addr_prefix lb trlo]
      exact tr.symm
    · have p : pars i=(⟨cap j a,show cap j a≤cap j a from le_rfl⟩ : Point (cap j a)) :=
        Subtype.ext top
      have q : (pushCap ec (pars i)).val=cap j b := by rw [p,pushCap_top]
      rw [addr_top la top,addr_top lb q]
      rfl
  pure_equiv := pure

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveFence

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinaryWaveFence.localChart

import LogicUnity.CrossRepo.ReflectionPureTailChart

/-! The ordinal arithmetic for the pure-order part of canonical
wave existence. A cut preserves the finite remainder invariant
on both open sides, not only the terminal segment. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage TaggedSumGame PureGameTypes

abbrev O := Ordinal.{0}

noncomputable def unit (d : ℕ) : O := ω^(d:O)

theorem unit_pos (d : ℕ) : 0<unit d := opow_pos _ omega0_pos

theorem unit_succ (d : ℕ) : unit (d+1)=unit d*ω := by
  simp [unit,opow_add_one]

theorem unit_succ_limit (d : ℕ) : IsSuccLimit (unit (d+1)) := by
  rw [unit_succ]
  exact isSuccLimit_mul_right (unit_pos d) isSuccLimit_omega0

/-- The same exact order type, or both with a nonempty bulk at the
given power of omega and the same short terminal remainder. -/
def CutEq (d : ℕ) (u v : O) : Prop :=
  u=v ∨ ∃ a b r : O, 0<a ∧ 0<b ∧ r<unit d ∧ u=unit d*a+r ∧ v=unit d*b+r

theorem CutEq.symm {d : ℕ} {u v : O} (h : CutEq d u v) : CutEq d v u := by
  rcases h with eq|⟨a,b,r,ap,bp,hr,hu,hv⟩
  · exact Or.inl eq.symm
  · exact Or.inr ⟨b,a,r,bp,ap,hr,hv,hu⟩

theorem CutEq.lower {d : ℕ} {u v : O} (h : CutEq (d+1) u v) : CutEq d u v := by
  rcases h with eq|⟨a,b,r,ap,bp,_,hu,hv⟩
  · exact Or.inl eq
  · have hsmallUnit := unit_pos d
    let A := ω*a+r/(unit d)
    let B := ω*b+r/(unit d)
    have posA : 0<A := (mul_pos omega0_pos ap).trans_le le_self_add
    have posB : 0<B := (mul_pos omega0_pos bp).trans_le le_self_add
    refine Or.inr ⟨A,B,r%(unit d),posA,posB,mod_lt _ hsmallUnit.ne',?_,?_⟩
    · rw [hu,unit_succ]
      simp only [A,mul_add,mul_assoc,add_assoc,div_add_mod]
    · rw [hv,unit_succ]
      simp only [B,mul_add,mul_assoc,add_assoc,div_add_mod]

private theorem bulk_suffix {d : ℕ} {x q r : O} (hx : x<unit (d+1)*q) :
    (unit (d+1)*q+r) - (x+1) =
      unit (d+1)*(q-x/unit (d+1))+r := by
  let μ := unit (d+1)
  let t := x/μ
  let s := x%μ
  have pμ : 0<μ := unit_pos _
  have tq : t<q := (lt_mul_iff_div_lt pμ.ne').mp hx
  have add : t+(q-t)=q := Ordinal.add_sub_cancel_of_le tq.le
  have nt : 0<q-t := (Ordinal.sub_ne_zero_iff_lt.mpr tq).bot_lt
  have small : s+1<μ := by
    rw [←succ_eq_add_one]
    exact (unit_succ_limit d).isSuccPrelimit.succ_lt (mod_lt _ pμ.ne')
  have bound : μ≤μ*(q-t) := by
    simpa using (isNormal_mul_right pμ).strictMono.monotone (show (1:O)≤q-t by simpa using (add_one_le_iff.mpr nt : (0:O)+1≤q-t))
  have absorb : s+1+μ*(q-t)=μ*(q-t) := by
    have principal : IsPrincipal (· + ·) μ := isPrincipal_add_omega0_opow ((d+1:ℕ):O)
    exact principal.add_eq_right_of_le small bound
  apply sub_eq_of_add_eq
  change x+1+(μ*(q-t)+r)=μ*q+r
  calc
    _ = (μ*t+s)+1+(μ*(q-t)+r) := by rw [show μ*t+s=x from div_add_mod x μ]
    _ = μ*t+((s+1+μ*(q-t))+r) := by simp only [add_assoc]
    _ = μ*t+(μ*(q-t)+r) := by rw [absorb]
    _ = μ*q+r := by rw [←add_assoc,←mul_add,add]

/-- One precise left/right splitting step of the ordinal order game. -/
theorem cut_split {d : ℕ} {u v : O} (h : CutEq (d+1) u v) {x : O} (hx : x<u) :
    ∃ y<v, CutEq d x y ∧ CutEq d (u-(x+1)) (v-(y+1)) := by
  rcases h with eq|⟨A,B,r,ap,bp,hr,hu,hv⟩
  · subst v
    exact ⟨x,hx,Or.inl rfl,Or.inl rfl⟩
  · let μ := unit (d+1)
    let smallUnit := unit d
    have pm : 0<μ := unit_pos _
    have pl : 0<smallUnit := unit_pos _
    by_cases left : x<μ*A
    · obtain ⟨y,yb,game⟩ : ∃ y<μ*B, CutEq d x y := by
        have μB : μ≤μ*B := by
          simpa using (isNormal_mul_right pm).strictMono.monotone (show (1:O)≤B by simpa using (add_one_le_iff.mpr bp : (0:O)+1≤B))
        by_cases short : x<smallUnit
        · have lm : smallUnit<μ := by
            change unit d<unit (d+1)
            rw [unit_succ]
            simpa using (isNormal_mul_right pl).strictMono one_lt_omega0
          exact ⟨x,short.trans (lm.trans_le μB),Or.inl rfl⟩
        · let s := x%smallUnit
          have sl : s<smallUnit := mod_lt _ pl.ne'
          have hl : smallUnit+s<μ := by
            change smallUnit+s<unit (d+1)
            rw [unit_succ]
            have m : smallUnit+s<smallUnit*2 := by
              rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
              exact (isNormal_add_right smallUnit).strictMono sl
            exact m.trans ((isNormal_mul_right pl).strictMono
              (natCast_lt_omega0 2))
          refine ⟨smallUnit+s,hl.trans_le μB,Or.inr ⟨x/smallUnit,1,s,?_,one_pos,sl,?_,?_⟩⟩
          · exact (div_pos pl.ne').mpr (le_of_not_gt short)
          · exact (div_add_mod x smallUnit).symm
          · simp [smallUnit]
      have yv : y<v := by rw [hv]; exact yb.trans_le le_self_add
      refine ⟨y,yv,game,?_⟩
      rw [hu,hv,bulk_suffix left,bulk_suffix yb]
      apply CutEq.lower
      refine Or.inr ⟨A-x/μ,B-y/μ,r,?_,?_,hr,rfl,rfl⟩
      · exact (Ordinal.sub_ne_zero_iff_lt.mpr ((lt_mul_iff_div_lt pm.ne').mp left)).bot_lt
      · exact (Ordinal.sub_ne_zero_iff_lt.mpr ((lt_mul_iff_div_lt pm.ne').mp yb)).bot_lt
    · obtain ⟨s,hs⟩ := exists_add_of_le (le_of_not_gt left)
      have sr : s<r := by
        apply (isNormal_add_right (μ*A)).strictMono.lt_iff_lt.mp
        exact hs.symm ▸ hu ▸ hx
      let y := μ*B+s
      have hvy : y<v := by rw [hv]; exact (isNormal_add_right _).strictMono sr
      refine ⟨y,hvy,CutEq.lower (Or.inr ⟨A,B,s,ap,bp,sr.trans hr,hs,rfl⟩),Or.inl ?_⟩
      rw [hu,hv,hs,show y=μ*B+s from rfl,add_assoc (μ*A),add_assoc (μ*B),
        add_sub_add_cancel,add_sub_add_cancel]


/-- Disjoint order sum for the pure-order splitting game. -/
inductive Join (X Y : Type*) where
  | left (x : X)
  | right (y : Y)

namespace Join
instance {X Y : Type*} [LT X] [LT Y] : LT (Join X Y) where
  lt
    | .left a,.left b => a<b
    | .left _,.right _ => True
    | .right a,.right b => a<b
    | .right _,.left _ => False

def mix {X Y P Q : Type*} (f : X → P) (g : Y → Q) : Join X Y → Join P Q
  | .left a => .left (f a)
  | .right b => .right (g b)

@[simp] theorem mix_left {X Y P Q : Type*} (f : X → P) (g : Y → Q) (a : X) :
    mix f g (.left a) = .left (f a) := rfl
@[simp] theorem mix_right {X Y P Q : Type*} (f : X → P) (g : Y → Q) (b : Y) :
    mix f g (.right b) = .right (g b) := rfl
end Join

theorem pure_game_self {X : Type*} [LT X] (d : ℕ) {n : ℕ} (a : Fin n → X) :
    Game (emptyRows X) (emptyRows X) d a a := by
  induction d generalizing n with
  | zero => exact ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  | succ d ih =>
    exact ⟨(ih a).atomic,fun x => ⟨x,ih _⟩,fun x => ⟨x,ih _⟩⟩

private theorem join_snoc_left {X Y : Type*} {i j n : ℕ} (a : Fin i → X) (b : Fin j → Y)
    (u : Fin n → Join (Fin i) (Fin j)) (x : X) :
    Join.mix (Fin.snoc a x) b ∘ Fin.snoc (Join.mix Fin.castSucc id ∘ u) (.left (Fin.last i))
      = Fin.snoc (Join.mix a b ∘ u) (.left x) := by
  funext t
  refine Fin.lastCases ?_ (fun p => ?_) t
  · simp [Function.comp_def]
  · simp only [Function.comp_apply,Fin.snoc_castSucc]
    cases u p <;> simp

private theorem join_snoc_right {X Y : Type*} {i j n : ℕ} (a : Fin i → X) (b : Fin j → Y)
    (u : Fin n → Join (Fin i) (Fin j)) (y : Y) :
    Join.mix a (Fin.snoc b y) ∘ Fin.snoc (Join.mix id Fin.castSucc ∘ u) (.right (Fin.last j))
      = Fin.snoc (Join.mix a b ∘ u) (.right y) := by
  funext t
  refine Fin.lastCases ?_ (fun p => ?_) t
  · simp [Function.comp_def]
  · simp only [Function.comp_apply,Fin.snoc_castSucc]
    cases u p <;> simp

/-- Independent games in two disjoint pure intervals combine even
when the parameter variables alternate between the intervals. -/
theorem join_game {X X' Y Y' : Type*} [LT X] [LT X'] [LT Y] [LT Y']
    {d i j n : ℕ} {a : Fin i → X} {a' : Fin i → X'}
    {b : Fin j → Y} {b' : Fin j → Y'} (u : Fin n → Join (Fin i) (Fin j))
    (A : Game (emptyRows X) (emptyRows X') d a a')
    (B : Game (emptyRows Y) (emptyRows Y') d b b') :
    Game (emptyRows (Join X Y)) (emptyRows (Join X' Y')) d (Join.mix a b ∘ u) (Join.mix a' b' ∘ u) := by
  have atoms {d i j n : ℕ} {a : Fin i → X} {a' : Fin i → X'}
      {b : Fin j → Y} {b' : Fin j → Y'} (u : Fin n → Join (Fin i) (Fin j))
      (A : Game (emptyRows X) (emptyRows X') d a a')
      (B : Game (emptyRows Y) (emptyRows Y') d b b') :
      Atomic (emptyRows (Join X Y)) (emptyRows (Join X' Y')) (Join.mix a b ∘ u) (Join.mix a' b' ∘ u) := by
    refine ⟨?_,?_,fun _ _ _ => Iff.rfl⟩
    · intro p q
      change Join.mix a b (u p)=Join.mix a b (u q) ↔
        Join.mix a' b' (u p)=Join.mix a' b' (u q)
      cases u p <;> cases u q <;> simp [A.atomic.1,B.atomic.1]
    · intro p q
      change Join.mix a b (u p)<Join.mix a b (u q) ↔
        Join.mix a' b' (u p)<Join.mix a' b' (u q)
      cases u p <;> cases u q <;> simp only [Join.mix_left,Join.mix_right]
      all_goals first | exact Iff.rfl | exact A.atomic.2.1 _ _ | exact B.atomic.2.1 _ _
  induction d generalizing i j n with
  | zero => exact atoms u A B
  | succ d ih =>
    refine ⟨atoms u A B,?_,?_⟩
    · intro v
      cases v with
      | left x =>
        obtain ⟨y,p⟩ := A.2.1 x
        refine ⟨.left y,?_⟩
        simpa only [join_snoc_left] using ih (Fin.snoc (Join.mix Fin.castSucc id ∘ u)
          (.left (Fin.last i))) p B.weaken
      | right x =>
        obtain ⟨y,p⟩ := B.2.1 x
        refine ⟨.right y,?_⟩
        simpa only [join_snoc_right] using ih (Fin.snoc (Join.mix id Fin.castSucc ∘ u)
          (.right (Fin.last j))) A.weaken p
    · intro v
      cases v with
      | left y =>
        obtain ⟨x,p⟩ := A.2.2 y
        refine ⟨.left x,?_⟩
        simpa only [join_snoc_left] using ih (Fin.snoc (Join.mix Fin.castSucc id ∘ u)
          (.left (Fin.last i))) p B.weaken
      | right y =>
        obtain ⟨x,p⟩ := B.2.2 y
        refine ⟨.right x,?_⟩
        simpa only [join_snoc_right] using ih (Fin.snoc (Join.mix id Fin.castSucc ∘ u)
          (.right (Fin.last j))) A.weaken p


inductive Pivot where
  | here

instance : LT Pivot := ⟨fun _ _ => False⟩

abbrev Pieces {u : O} (x : Set.Iio u) :=
  Join (Set.Iio x.val) (Join Pivot (PureTailChart.Tail x.val u))

noncomputable def partition {u : O} (x z : Set.Iio u) : Pieces x := by
  classical
  exact if h : z.val<x.val then .left ⟨z.val,h⟩
    else if h' : z.val=x.val then .right (.left .here)
    else .right (.right ⟨z.val,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h'),z.prop⟩)

theorem partition_left {u : O} {x z : Set.Iio u} (h : z.val<x.val) :
    partition x z = .left ⟨z.val,h⟩ := by simp [partition,h]

@[simp] theorem partition_same {u : O} (x : Set.Iio u) :
    partition x x = .right (.left .here) := by simp [partition]

theorem partition_right {u : O} {x z : Set.Iio u} (h : x.val<z.val) :
    partition x z = .right (.right ⟨z.val,h,z.prop⟩) := by
  simp [partition,not_lt_of_ge h.le,ne_of_gt h]

private theorem partition_injective {u : O} (x : Set.Iio u) : Function.Injective (partition x) := by
  intro a b e
  rcases lt_trichotomy a.val x.val with la|ea|ha <;>
    rcases lt_trichotomy b.val x.val with lb|eb|hb
  · rw [partition_left la,partition_left lb] at e
    exact Subtype.ext (congrArg (fun z : Set.Iio x.val => z.val) (Join.left.inj e))
  · have eb' : b=x := Subtype.ext eb
    subst b
    rw [partition_left la,partition_same] at e
    cases e
  · rw [partition_left la,partition_right hb] at e
    cases e
  · have ea' : a=x := Subtype.ext ea
    subst a
    rw [partition_same,partition_left lb] at e
    cases e
  · exact Subtype.ext (ea.trans eb.symm)
  · have ea' : a=x := Subtype.ext ea
    subst a
    rw [partition_same,partition_right hb] at e
    cases e
  · rw [partition_right ha,partition_left lb] at e
    cases e
  · have eb' : b=x := Subtype.ext eb
    subst b
    rw [partition_right ha,partition_same] at e
    cases e
  · rw [partition_right ha,partition_right hb] at e
    exact Subtype.ext (congrArg (fun z : PureTailChart.Tail x.val u => z.val)
      (Join.right.inj (Join.right.inj e)))

private theorem partition_surjective {u : O} (x : Set.Iio u) : Function.Surjective (partition x) := by
  intro a
  rcases a with a|⟨_|b⟩
  · have b : a.val<x.val := a.prop
    exact ⟨⟨a.val,b.trans x.prop⟩,partition_left b⟩
  · exact ⟨x,partition_same x⟩
  · exact ⟨⟨b.val,b.prop.2⟩,partition_right b.prop.1⟩

private theorem partition_order {u : O} (x a b : Set.Iio u) :
    a<b ↔ partition x a < partition x b := by
  rcases lt_trichotomy a.val x.val with la|ea|ha <;>
    rcases lt_trichotomy b.val x.val with lb|eb|hb
  · rw [partition_left la,partition_left lb]
    exact Iff.rfl
  · have eb' : b=x := Subtype.ext eb
    subst b
    rw [partition_left la,partition_same]
    exact iff_of_true la trivial
  · rw [partition_left la,partition_right hb]
    exact iff_of_true (la.trans hb) trivial
  · have ea' : a=x := Subtype.ext ea
    subst a
    rw [partition_same,partition_left lb]
    exact iff_of_false (not_lt_of_ge lb.le) id
  · have ea' : a=x := Subtype.ext ea
    have eb' : b=x := Subtype.ext eb
    subst a b
    rw [partition_same]
    exact iff_of_false (lt_irrefl _) id
  · have ea' : a=x := Subtype.ext ea
    subst a
    rw [partition_same,partition_right hb]
    exact iff_of_true hb trivial
  · rw [partition_right ha,partition_left lb]
    exact iff_of_false (not_lt_of_ge (lb.trans ha).le) id
  · have eb' : b=x := Subtype.ext eb
    subst b
    rw [partition_right ha,partition_same]
    exact iff_of_false (not_lt_of_ge ha.le) id
  · rw [partition_right ha,partition_right hb]
    exact Iff.rfl

noncomputable def partitionIso {u : O} (x : Set.Iio u) :
    RowIso (emptyRows (Set.Iio u)) (emptyRows (Pieces x)) where
  equiv := Equiv.ofBijective (partition x) ⟨partition_injective x,partition_surjective x⟩
  order := partition_order x
  rows := fun _ _ => Iff.rfl

private theorem pull_open_game {u v a b : O}
    (hu : a+1+(u-(a+1))=u) (hv : b+1+(v-(b+1))=v) {k : ℕ}
    (g : Game (emptyRows (Set.Iio (u-(a+1)))) (emptyRows (Set.Iio (v-(b+1)))) k
      Fin.elim0 Fin.elim0) :
    Game (emptyRows (PureTailChart.Tail a u)) (emptyRows (PureTailChart.Tail b v)) k
      Fin.elim0 Fin.elim0 := by
  refine game_pullback (PureTailChart.tailIso hu) (PureTailChart.tailIso hv) ?_
  have ea : (PureTailChart.tailIso hu).equiv ∘ (Fin.elim0 : Fin 0 → PureTailChart.Tail a u)=
      Fin.elim0 := Subsingleton.elim _ _
  have eb : (PureTailChart.tailIso hv).equiv ∘ (Fin.elim0 : Fin 0 → PureTailChart.Tail b v)=
      Fin.elim0 := Subsingleton.elim _ _
  rwa [ea,eb]

/-- Reassemble two independent open-side games at a newly selected
pivot. The pivot itself is fixed in a singleton component. -/
theorem game_at_pivot {u v : O} (x : Set.Iio u) (y : Set.Iio v) {d : ℕ}
    (left : Game (emptyRows (Set.Iio x.val)) (emptyRows (Set.Iio y.val)) d Fin.elim0 Fin.elim0)
    (right : Game (emptyRows (Set.Iio (u-(x.val+1)))) (emptyRows (Set.Iio (v-(y.val+1))))
      d Fin.elim0 Fin.elim0) :
    Game (emptyRows (Set.Iio u)) (emptyRows (Set.Iio v)) d (Fin.snoc Fin.elim0 x) (Fin.snoc Fin.elim0 y) := by
  have px : x.val+1+(u-(x.val+1))=u :=
    Ordinal.add_sub_cancel_of_le (add_one_le_iff.mpr x.prop)
  have py : y.val+1+(v-(y.val+1))=v :=
    Ordinal.add_sub_cancel_of_le (add_one_le_iff.mpr y.prop)
  have right' := pull_open_game px py right
  have centre := pure_game_self d (fun _ : Fin 1 => Pivot.here)
  have inner := join_game (fun _ : Fin 1 => Join.left (0 : Fin 1)) centre right'
  have whole := join_game (fun _ : Fin 1 => Join.right (0 : Fin 1)) left inner
  apply game_pullback (partitionIso x) (partitionIso y)
  have ex : (partitionIso x).equiv ∘ Fin.snoc Fin.elim0 x =
      (fun _ : Fin 1 => (Join.right (Join.left Pivot.here) : Pieces x)) := by
    funext i
    rw [Fin.eq_zero i]
    change partition x x = _
    exact partition_same x
  have ey : (partitionIso y).equiv ∘ Fin.snoc Fin.elim0 y =
      (fun _ : Fin 1 => (Join.right (Join.left Pivot.here) : Pieces y)) := by
    funext i
    rw [Fin.eq_zero i]
    change partition y y = _
    exact partition_same y
  rw [ex,ey]
  exact whole

/-- Equal or matching finite remainders give winning pure-order
games up to the prescribed depth. -/
theorem cut_game {u v : O} (n : ℕ) (h : CutEq n u v) :
    Game (emptyRows (Set.Iio u)) (emptyRows (Set.Iio v)) n Fin.elim0 Fin.elim0 := by
  induction n generalizing u v with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ _ => Iff.rfl⟩
  | succ n ih =>
    refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ _ => Iff.rfl⟩,?_,?_⟩
    · intro x
      obtain ⟨y,yv,l,r⟩ := cut_split h x.prop
      exact ⟨⟨y,yv⟩,game_at_pivot x ⟨y,yv⟩ (ih l) (ih r)⟩
    · intro y
      obtain ⟨x,xu,l,r⟩ := cut_split h.symm y.prop
      exact ⟨⟨x,xu⟩,game_at_pivot ⟨x,xu⟩ y (ih l.symm) (ih r.symm)⟩

/-- The sole pure-order hypothesis of ordinary wave construction,
now supplied by the finite remainder games on the actual ordinals. -/
theorem rho_equiv : PureTailChart.PureOrdinalEquivalent (ω^(ω:O)) (ω^(ω:O)*2) := by
  intro φ
  have lt : (qrank φ : O)<ω := natCast_lt_omega0 _
  let r := ω-(qrank φ:O)
  have ar : (qrank φ:O)+r=ω := Ordinal.add_sub_cancel_of_le lt.le
  have pos : 0<ω^r := opow_pos _ omega0_pos
  have e : unit (qrank φ)*(ω^r)=ω^(ω:O) := by rw [unit,←opow_add,ar]
  have h : CutEq (qrank φ) (ω^(ω:O)) (ω^(ω:O)*2) := by
    refine Or.inr ⟨ω^r,(ω^r)*2,0,pos,mul_pos pos ?_,unit_pos _,?_ ,?_⟩
    · exact_mod_cast (by decide : (0:ℕ)<2)
    · simpa using e.symm
    · rw [add_zero,←mul_assoc,e]
  exact game_realize φ le_rfl (cut_game (qrank φ) h)


/-- The ordinary-wave step now has no semantic game assumption.
Its remaining hypotheses are just the older-roof cutoff and the
absence of a step-one fact at this cap. -/
theorem ordinary_wave_checked {base : O} {xs : List O} {l : ℕ}
    (head : xs.head?=some (base+ω^(ω:O)))
    (last : xs.getLast?=some (base+ω^(ω:O)+ω^(ω:O)))
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2≤l)
    (older : ∀ ys k z, Fact ys k → ys.getLast?=some z →
      z<base+ω^(ω:O)+ω^(ω:O) → z≤base)
    (noOne : ∀ ys, Fact ys 1 → ys.getLast?=some (base+ω^(ω:O)+ω^(ω:O)) → False) :
    Fact xs l :=
  PureTailChart.ordinary_wave head last inc len l2 older noOne rho_equiv

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame.cut_split

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame.join_game


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame.cut_game
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame.rho_equiv


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalSplitGame.ordinary_wave_checked

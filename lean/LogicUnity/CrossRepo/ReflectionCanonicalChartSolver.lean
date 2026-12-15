import LogicUnity.CrossRepo.ReflectionCanonicalWaveInduction
import LogicUnity.CrossRepo.ReflectionFirstWaveCharts

/-! Soundness of the executable least-chart solver against the
actual masked full diagram, not just the numeric wave test. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalChartSolver

open Ordinal Order FirstWaveCharts CanonicalWaveInduction

abbrev O := Ordinal.{0}

private theorem H_formula (j : ℕ) : H j=rho*((2*j+1:ℕ):O) := by
  simp only [H,D,Nat.cast_add,Ordinal.natCast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_ofNat,mul_add,mul_one]

private theorem D_formula (j : ℕ) : D j=rho*((2*j:ℕ):O) := by
  simp only [D,Ordinal.natCast_mul,Nat.cast_ofNat]

/-- Every finite-block coordinate is strictly inside the proved
diagram segment. -/
theorem coordinate_lt_cut (p : Coord) : ordinal p<cut := by
  let b : O := p.1
  have r : (p.2:O)<rho :=
    (natCast_lt_omega0 _).trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  change rho*b+(p.2:O)<rho*ω
  have f := (isNormal_add_right (rho*b)).strictMono r
  have k : rho*b+rho=rho*(b+1) := by rw [mul_add,mul_one]
  rw [k] at f
  have t : b+1<ω := by
    dsimp [b]
    simpa only [Nat.cast_succ] using natCast_lt_omega0 (p.1+1)
  exact f.trans ((isNormal_mul_right WaveGeometry.rho_pos).strictMono t)

private theorem coord_anchor {p : Coord} {m : ℕ} :
    ordinal p=rho*(m:O) ↔ p.1=m ∧ p.2=0 := by
  constructor
  · intro e
    have flat : p.2=0 := by
      by_contra h
      exact WaveGeometry.passive_not_multiple (p.1:O) (m:O) (Nat.pos_of_ne_zero h) e
    refine ⟨?_,flat⟩
    have eq : rho*(p.1:O)=rho*(m:O) := by simpa [ordinal,flat] using e
    exact Nat.cast_injective ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq)
  · rintro ⟨rfl,eq⟩
    simp [ordinal,eq]

private theorem grid_endpoints (a b : Coord) :
    (∃ j : ℕ, ordinal a=H j ∧ ordinal b=D (j+1)) ↔
      a.1%2=1 ∧ a.2=0 ∧ b.1=a.1+1 ∧ b.2=0 := by
  constructor
  · rintro ⟨j,ha,hb⟩
    rw [H_formula,coord_anchor] at ha
    rw [D_formula,coord_anchor] at hb
    exact ⟨by omega,ha.2,by omega,hb.2⟩
  · rintro ⟨q,az,bp,bz⟩
    refine ⟨a.1/2,?_ ,?_⟩
    · rw [H_formula,coord_anchor]
      exact ⟨by omega,az⟩
    · rw [D_formula,coord_anchor]
      exact ⟨by omega,bz⟩

/-- The executable wave test agrees with actual row membership,
including negative rows and malformed input row lists. -/
theorem waveFact_eq_canonical (p : ℕ → Coord) (mono : StrictMono (ordinal ∘ p)) (r : Row) :
    waveFact p r = true ↔ Fact (r.pins.map (ordinal ∘ p)) r.step := by
  let xs := r.pins
  let f := ordinal ∘ p
  change waveFact p r=true ↔ Fact (xs.map f) r.step
  by_cases ne : xs=[]
  · have e : r.pins=[] := ne
    simp [waveFact,e,xs,Fact]
  · cases he : xs.head? with
    | none => exact (ne (List.head?_eq_none_iff.mp he)).elim
    | some a =>
      cases hl : xs.getLast? with
      | none => exact (ne (List.getLast?_eq_none_iff.mp hl)).elim
      | some b =>
        have ea : r.pins.head?=some a := he
        have eb : r.pins.getLast?=some b := hl
        have last : (xs.map f).getLast?=some (f b) := by rw [List.getLast?_map,hl]; rfl
        have head : (xs.map f).head?=some (f a) := by rw [List.head?_map,he]; rfl
        rw [(exact_first_waves (f b) (coordinate_lt_cut _).le) _ _ last]
        simp only [waveFact,ea,eb,Bool.and_eq_true,decide_eq_true_eq,
          CanonicalWaveInduction.Formula,List.length_map,head,Option.some.injEq]
        have sorted : (xs.map f).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) :=
          List.pairwise_map.trans
            ⟨fun h => h.imp mono.lt_iff_lt.mp,fun h => h.imp (fun x => mono x)⟩
        rw [sorted]
        have edge := grid_endpoints (p a) (p b)
        change ((2≤r.step ∧ xs.length=r.step+1 ∧ xs.Pairwise (· < ·)) ∧ _) ↔ _
        constructor
        · rintro ⟨⟨ls,len,inc⟩,edgeTest⟩
          obtain ⟨j,ha,hb⟩ := edge.mpr edgeTest
          exact ⟨inc,len,ls,j,hb,ha⟩
        · rintro ⟨inc,len,ls,j,hb,ha⟩
          exact ⟨⟨ls,len,inc⟩,edge.mp ⟨j,ha,hb⟩⟩

/-- A returned chart satisfies all specified signs in the actual
canonical diagram, and no row mentions a point outside its domain. -/
theorem solve_canonical_sound {n : ℕ} {rows : List Row} {cs : List Coord}
    (h : solve n rows=some cs) :
    ∃ f : ℕ → O, StrictMono f ∧ (∀ i, f i<cut) ∧
      cs.map ordinal = (List.range n).map f ∧
      ∀ r∈rows, (∀ i∈r.pins, i<n) ∧
        (Fact (r.pins.map f) r.step ↔ r.present=true) := by
  obtain ⟨e,ok⟩ := solve_sound h
  let p := chart (marked rows)
  let f := ordinal ∘ p
  have mono : StrictMono f := chart_increasing _
  refine ⟨f,mono,fun i => coordinate_lt_cut _,by rw [e,List.map_map],?_⟩
  intro r hr
  have x := List.all_eq_true.mp ok r hr
  rw [Bool.and_eq_true] at x
  refine ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp x.1 i hi),?_⟩
  have y : waveFact p r = r.present := beq_iff_eq.mp x.2
  rw [←waveFact_eq_canonical p mono,y]


def SignedRealization (n : ℕ) (rows : List Row) (a : ℕ → O) : Prop :=
  (∀ i, i+1<n → a i<a (i+1)) ∧
  (∀ i<n, a i≤cut) ∧
  ∀ r∈rows, (∀ k∈r.pins, k<n) ∧ (Fact (r.pins.map a) r.step ↔ r.present=true)

private theorem marked_anchor {n : ℕ} {rows : List Row} {a : ℕ → O}
    (real : SignedRealization n rows a) {i : ℕ} (mark : marked rows i=true) :
    ∃ j : ℕ, 0<j ∧ a i=rho*(j:O) := by
  obtain ⟨r,hr,t⟩ := List.any_eq_true.mp mark
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at t
  obtain ⟨positive,atEnd⟩ := t
  obtain ⟨inRange,realizes⟩ := real.2.2 _ hr
  have h := realizes.mpr positive
  have ne : r.pins≠[] := by
    intro e
    simp [e,Fact] at h
  obtain ⟨b,hb⟩ : ∃ b, r.pins.getLast?=some b := by
    cases e : r.pins.getLast? with
    | none => exact (ne (List.getLast?_eq_none_iff.mp e)).elim
    | some b => exact ⟨b,rfl⟩
  have hl : (r.pins.map a).getLast?=some (a b) := by rw [List.getLast?_map,hb]; rfl
  have bc := real.2.1 b (inRange b (List.mem_of_getLast? hb))
  obtain ⟨_,_,_,j,root,head⟩ := (exact_first_waves (a b) bc _ _ hl).mp h
  rcases atEnd with start|end'
  · have ea : a i=H j := by
      rw [List.head?_map,start] at head
      exact Option.some.inj head
    exact ⟨2*j+1,by omega,ea.trans (H_formula j)⟩
  · have e := Option.some.inj (end'.symm.trans hb)
    subst i
    exact ⟨2*(j+1),by omega,root.trans (D_formula (j+1))⟩

/-- Even when a signed diagram is not supplied in greedy form,
every alternative realization dominates the greedy chart at
every declared point. No completeness claim is needed for this
pointwise bound. -/
theorem greedy_le_realization {n : ℕ} {rows : List Row} {a : ℕ → O}
    (real : SignedRealization n rows a) :
    ∀ i<n, ordinal (chart (marked rows) i) ≤ a i := by
  intro i
  induction i with
  | zero =>
    intro hi
    by_cases m : marked rows 0=true
    · obtain ⟨j,jp,eq⟩ := marked_anchor real m
      simp only [chart,m,if_true,ordinal,Nat.cast_one,Nat.cast_zero,mul_one,add_zero]
      rw [eq]
      have jj : (1:O)≤(j:O) := by exact_mod_cast (show 1≤j by omega)
      simpa only [mul_one,WaveGeometry.ρ] using (isNormal_mul_right WaveGeometry.rho_pos).strictMono.monotone jj
    · have off : marked rows 0=false := Bool.eq_false_iff.mpr m
      simp [chart,off,ordinal]
  | succ i ih =>
    intro hi
    have before := ih (by omega)
    have move := real.1 i hi
    by_cases m : marked rows (i+1)=true
    · obtain ⟨j,_,eq⟩ := marked_anchor real m
      let old := chart (marked rows) i
      have pure : rho*(old.1:O) ≤ ordinal old := le_self_add
      have lt : rho*(old.1:O)<rho*(j:O) := eq ▸ (pure.trans before).trans_lt move
      have idx : old.1 < j := Nat.cast_lt.mp ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.lt_iff_lt.mp lt)
      rw [chart,if_pos m,ordinal]
      simp only [Nat.cast_zero,add_zero,eq]
      exact (isNormal_mul_right WaveGeometry.rho_pos).strictMono.monotone
        (by exact_mod_cast (show old.1+1≤j by omega))
    · have off : marked rows (i+1)=false := Bool.eq_false_iff.mpr m
      have e : ordinal (chart (marked rows) (i+1)) = ordinal (chart (marked rows) i)+1 := by
        rw [chart,if_neg (by simp [off])]
        simp [ordinal,Nat.cast_succ,add_assoc]
      rw [e]
      exact (add_le_add_left before 1).trans (add_one_le_iff.mpr move)

theorem solve_returns_least {n : ℕ} {rows : List Row} {cs : List Coord}
    (h : solve n rows=some cs) :
    SignedRealization n rows (ordinal ∘ chart (marked rows)) ∧
      ∀ a, SignedRealization n rows a →
        ∀ i<n, ordinal (chart (marked rows) i)≤a i := by
  obtain ⟨_,ok⟩ := solve_sound h
  let p := chart (marked rows)
  let f := ordinal ∘ p
  have mono : StrictMono f := chart_increasing _
  refine ⟨⟨fun i _ => mono (by omega),fun i _ => (coordinate_lt_cut _).le,?_⟩,?_⟩
  · intro r hr
    have x := List.all_eq_true.mp ok r hr
    rw [Bool.and_eq_true] at x
    refine ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp x.1 i hi),?_⟩
    have y : waveFact p r = r.present := beq_iff_eq.mp x.2
    rw [←waveFact_eq_canonical p mono,y]
  · intro a ha
    exact greedy_le_realization ha


private def endpoints (r : Row) : Option (ℕ × ℕ) :=
  if r.present then do
    let a ← r.pins.head?
    let b ← r.pins.getLast?
    pure (a,b)
  else none

def pairs (rows : List Row) : Finset (ℕ × ℕ) := (rows.filterMap endpoints).toFinset

private theorem pair_iff {rows : List Row} {p : ℕ × ℕ} :
    p ∈ pairs rows ↔ ∃ r ∈ rows, r.present=true ∧
      r.pins.head?=some p.1 ∧ r.pins.getLast?=some p.2 := by
  rw [pairs,List.mem_toFinset,List.mem_filterMap]
  apply exists_congr
  intro r
  apply and_congr Iff.rfl
  rcases p with ⟨a,b⟩
  unfold endpoints
  cases r.present <;> cases r.pins.head? <;> cases r.pins.getLast? <;> simp

private theorem real_pin_lt {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {i j : ℕ} (ij : i<j) (jn : j<n) : f i<f j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have e := real.1 j jn
    rcases eq_or_lt_of_le (show i≤j by omega) with eq|lt
    · subst i; exact e
    · exact (ih lt (by omega)).trans e

private theorem real_reflect_lt {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {i j : ℕ} (iN : i<n) (lt : f i<f j) : i<j := by
  by_contra! h
  rcases eq_or_lt_of_le h with eq|h
  · subst j; exact (lt_irrefl _) lt
  · exact (not_lt_of_ge ((real_pin_lt real h iN).le)) lt

private theorem real_inj {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {i j : ℕ} (iN : i<n) (jN : j<n) (eq : f i=f j) :
    i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((ne_of_lt (real_pin_lt real h jN)) eq).elim
  · exact h
  · exact ((ne_of_lt (real_pin_lt real h iN)) eq.symm).elim

private theorem pair_data {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p : ℕ × ℕ} (hp : p ∈ pairs rows) :
    p.1<n ∧ p.2<n ∧ ∃ j, f p.1=H j ∧ f p.2=D (j+1) := by
  obtain ⟨r,hr,yes,ha,hb⟩ := pair_iff.mp hp
  obtain ⟨bd,sign⟩ := real.2.2 r hr
  have haN := bd p.1 (List.mem_of_head? ha)
  have hbN := bd p.2 (List.mem_of_getLast? hb)
  have roof : (r.pins.map f).getLast?=some (f p.2) := by rw [List.getLast?_map,hb]; rfl
  have hh : (r.pins.map f).head?=some (f p.1) := by rw [List.head?_map,ha]; rfl
  obtain ⟨_,_,_,j,end',start⟩ :=
    (exact_first_waves _ (real.2.1 _ hbN) _ _ roof).mp (sign.mpr yes)
  exact ⟨haN,hbN,j,Option.some.inj (hh.symm.trans start),end'⟩

private theorem separated {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p q : ℕ × ℕ} (hp : p ∈ pairs rows)
    (hq : q ∈ pairs rows) : p=q ∨ p.2<q.1 ∨ q.2<p.1 := by
  obtain ⟨pa,pb,i,ha,hb⟩ := pair_data real hp
  obtain ⟨qa,qb,j,sa,sb⟩ := pair_data real hq
  have before (i j : ℕ) (lt : i<j) : D (i+1)<H j :=
    (D_mono.monotone (by omega : i+1≤j)).trans_lt (H_gt_D j)
  rcases lt_trichotomy i j with lt|eq|gt
  · exact .inr (.inl (real_reflect_lt real pb (by rw [hb,sa]; exact before i j lt)))
  · subst j
    exact .inl (Prod.ext (real_inj real pa qa (ha.trans sa.symm))
      (real_inj real pb qb (hb.trans sb.symm)))
  · exact .inr (.inr (real_reflect_lt real qb (by rw [sb,ha]; exact before j i gt)))

private theorem ordered_pair {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p : ℕ × ℕ} (hp : p ∈ pairs rows) : p.1<p.2 := by
  obtain ⟨pa,_,i,ha,hb⟩ := pair_data real hp
  exact real_reflect_lt real pa (by rw [ha,hb]; exact H_lt_next i)

private theorem marked_iff_pair {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) (i : ℕ) :
    marked rows i=true ↔ ∃ p ∈ pairs rows, i=p.1 ∨ i=p.2 := by
  constructor
  · intro h
    obtain ⟨r,hr,pol⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pol
    obtain ⟨yes,e⟩ := pol
    have fact := ((real.2.2 r hr).2).mpr yes
    have ne : r.pins≠[] := by intro hf; simp [hf,Fact] at fact
    obtain ⟨a,ha⟩ : ∃ a, r.pins.head?=some a := by
      cases hh : r.pins.head? with
      | none => exact (ne (List.head?_eq_none_iff.mp hh)).elim
      | some a => exact ⟨a,rfl⟩
    obtain ⟨b,hb⟩ : ∃ b, r.pins.getLast?=some b := by
      cases hh : r.pins.getLast? with
      | none => exact (ne (List.getLast?_eq_none_iff.mp hh)).elim
      | some b => exact ⟨b,rfl⟩
    refine ⟨(a,b),pair_iff.mpr ⟨r,hr,yes,ha,hb⟩,?_⟩
    rcases e with e|e
    · exact .inl (Option.some.inj (e.symm.trans ha))
    · exact .inr (Option.some.inj (e.symm.trans hb))
  · rintro ⟨p,hp,atEnd⟩
    obtain ⟨r,hr,yes,ha,hb⟩ := pair_iff.mp hp
    apply List.any_eq_true.mpr
    refine ⟨r,hr,?_⟩
    simp [yes,ha,hb]
    exact atEnd.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)


def marks (rows : List Row) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => marked rows i=true)

@[simp] theorem mem_marks {rows : List Row} {n i : ℕ} :
    i ∈ marks rows n ↔ i<n ∧ marked rows i=true := by simp [marks]

private theorem marks_succ (rows : List Row) (n : ℕ) :
    marks rows (n+1) = if marked rows n then insert n (marks rows n) else marks rows n := by
  ext x
  rw [mem_marks]
  by_cases m : marked rows n=true
  · rw [if_pos m,Finset.mem_insert,mem_marks]
    have e : x<n+1 ↔ x=n ∨ x<n := by omega
    rw [e,or_and_right]
    exact or_congr ⟨And.left, fun eq => ⟨eq,eq.symm ▸ m⟩⟩ Iff.rfl
  · rw [if_neg m,mem_marks]
    constructor
    · rintro ⟨l,h⟩
      have e : x≠n := fun e => m (e ▸ h)
      exact ⟨by omega,h⟩
    · exact fun ⟨l,h⟩ => ⟨by omega,h⟩

private theorem card_marks_succ (rows : List Row) (n : ℕ) :
    (marks rows (n+1)).card=(marks rows n).card + if marked rows n then 1 else 0 := by
  rw [marks_succ]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem chart_count (rows : List Row) (i : ℕ) :
    (chart (marked rows) i).1=(marks rows (i+1)).card := by
  induction i with
  | zero =>
    rw [card_marks_succ]
    simp [chart,marks]
  | succ i ih =>
    rw [chart,card_marks_succ]
    split <;> simp_all

private theorem marked_offset_zero {rows : List Row} {i : ℕ} (h : marked rows i=true) :
    (chart (marked rows) i).2=0 := by
  cases i with
  | zero => rfl
  | succ i => simp [chart,h]

private theorem marked_of_source_coord {rows : List Row} {i : ℕ}
    (pos : 0<(chart (marked rows) i).1) (zero : (chart (marked rows) i).2=0) :
    marked rows i=true := by
  cases e : marked rows i
  · cases i with
    | zero => simp [chart,e] at pos
    | succ i => simp [chart,e] at zero
  · rfl

private theorem earlier_marks {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p : ℕ × ℕ} (hp : p ∈ pairs rows) :
    let old := (pairs rows).filter (fun q => q.2<p.1)
    marks rows p.1 = old.image Prod.fst ∪ old.image Prod.snd := by
  intro old
  ext i
  rw [mem_marks,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨ip,m⟩
    obtain ⟨q,hq,eq⟩ := (marked_iff_pair real i).mp m
    have oldq : q ∈ old := by
      change q ∈ (pairs rows).filter (fun q => q.2<p.1)
      refine Finset.mem_filter.mpr ⟨hq,?_⟩
      rcases separated real hp hq with rfl|pq|qp
      · rcases eq with h|h
        · omega
        · have o := ordered_pair real hp
          omega
      · have o := ordered_pair real hp
        have o' := ordered_pair real hq
        omega
      · exact qp
    exact eq.elim (fun h => Or.inl ⟨q,oldq,h.symm⟩) (fun h => Or.inr ⟨q,oldq,h.symm⟩)
  · rintro (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
    · obtain ⟨inP,qp⟩ := Finset.mem_filter.mp hq
      exact ⟨(ordered_pair real inP).trans qp,
        (marked_iff_pair real _).mpr ⟨q,inP,Or.inl rfl⟩⟩
    · obtain ⟨inP,qp⟩ := Finset.mem_filter.mp hq
      exact ⟨qp,(marked_iff_pair real _).mpr ⟨q,inP,Or.inr rfl⟩⟩

private theorem earlier_card_even {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p : ℕ × ℕ} (hp : p ∈ pairs rows) :
    ∃ k, (marks rows p.1).card=2*k := by
  let old := (pairs rows).filter (fun q => q.2<p.1)
  have both : ∀ q ∈ old, q ∈ pairs rows := fun _ h => (Finset.mem_filter.mp h).1
  have first : Set.InjOn Prod.fst (old : Set (ℕ×ℕ)) := by
    intro a ha b hb eq
    have aa := ordered_pair real (both a ha)
    have bb := ordered_pair real (both b hb)
    rcases separated real (both a ha) (both b hb) with rfl|ab|ba
    · rfl
    · omega
    · omega
  have last : Set.InjOn Prod.snd (old : Set (ℕ×ℕ)) := by
    intro a ha b hb eq
    have aa := ordered_pair real (both a ha)
    have bb := ordered_pair real (both b hb)
    rcases separated real (both a ha) (both b hb) with rfl|ab|ba
    · rfl
    · omega
    · omega
  have disj : Disjoint (old.image Prod.fst) (old.image Prod.snd) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,eq'⟩ := Finset.mem_image.mp hj
    have aa := ordered_pair real (both a ha)
    have bb := ordered_pair real (both b hb)
    rcases separated real (both a ha) (both b hb) with rfl|ab|ba <;> omega
  refine ⟨old.card,?_⟩
  rw [earlier_marks real hp,Finset.card_union_of_disjoint disj,
    Finset.card_image_of_injOn first,Finset.card_image_of_injOn last]
  omega

private theorem no_between_mark {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p : ℕ × ℕ} (hp : p ∈ pairs rows)
    {i : ℕ} (lo : p.1 < i) (hi : i < p.2) : marked rows i≠true := by
  intro m
  obtain ⟨q,hq,e⟩ := (marked_iff_pair real i).mp m
  have pa := ordered_pair real hp
  have qa := ordered_pair real hq
  rcases separated real hp hq with rfl|lt|lt <;> rcases e with e|e <;> omega

private theorem pair_greedy {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {p : ℕ × ℕ} (hp : p ∈ pairs rows) :
    let a := chart (marked rows) p.1
    let b := chart (marked rows) p.2
    a.1%2=1 ∧ a.2=0 ∧ b.1=a.1+1 ∧ b.2=0 := by
  have ha := (marked_iff_pair real p.1).mpr ⟨p,hp,Or.inl rfl⟩
  have hb := (marked_iff_pair real p.2).mpr ⟨p,hp,Or.inr rfl⟩
  have lt := ordered_pair real hp
  obtain ⟨k,hk⟩ := earlier_card_even real hp
  have ha' : (chart (marked rows) p.1).1=2*k+1 := by
    rw [chart_count,card_marks_succ,hk,if_pos ha]
  have span : marks rows p.2 = insert p.1 (marks rows p.1) := by
    ext i
    rw [mem_marks,Finset.mem_insert,mem_marks]
    constructor
    · rintro ⟨lt',m⟩
      rcases lt_trichotomy i p.1 with h|h|h
      · exact Or.inr ⟨h,m⟩
      · exact Or.inl h
      · exact (no_between_mark real hp h lt' m).elim
    · rintro (rfl|⟨h,m⟩)
      · exact ⟨lt,ha⟩
      · exact ⟨h.trans lt,m⟩
  have hb' : (chart (marked rows) p.2).1=2*k+1+1 := by
    rw [chart_count,card_marks_succ,if_pos hb,span,
      Finset.card_insert_of_notMem (by simp),hk]
  exact ⟨by omega,marked_offset_zero ha,by omega,marked_offset_zero hb⟩


private theorem test_with_ends {r : Row} {a b : ℕ} (ha : r.pins.head?=some a)
    (hb : r.pins.getLast?=some b) (p : ℕ → Coord) :
    waveFact p r=true ↔
      (2≤r.step ∧ r.pins.length=r.step+1 ∧ r.pins.Pairwise (· < ·)) ∧
      (p a).1%2=1 ∧ (p a).2=0 ∧ (p b).1=(p a).1+1 ∧ (p b).2=0 := by
  simp only [waveFact,ha,hb,Bool.and_eq_true,decide_eq_true_eq]

private theorem greedy_test_backward {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {r : Row} (hr : r∈rows) :
    r.present=true → waveFact (chart (marked rows)) r=true := by
  intro yes
  have fact := ((real.2.2 r hr).2).mpr yes
  have ne : r.pins≠[] := by intro e; simp [e,Fact] at fact
  obtain ⟨a,ha⟩ : ∃ a, r.pins.head?=some a := by
    cases h : r.pins.head? with
    | none => exact (ne (List.head?_eq_none_iff.mp h)).elim
    | some a => exact ⟨a,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, r.pins.getLast?=some b := by
    cases h : r.pins.getLast? with
    | none => exact (ne (List.getLast?_eq_none_iff.mp h)).elim
    | some b => exact ⟨b,rfl⟩
  have roof : (r.pins.map f).getLast?=some (f b) := by rw [List.getLast?_map,hb]; rfl
  have bn := (real.2.2 r hr).1 b (List.mem_of_getLast? hb)
  obtain ⟨sorted,len,l2,_,_,_⟩ := (exact_first_waves _ (real.2.1 b bn) _ _ roof).mp fact
  have ir : r.pins.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have s := List.pairwise_iff_getElem.mp sorted i j (by simpa using hi) (by simpa using hj) ij
    rw [List.getElem_map,List.getElem_map] at s
    exact real_reflect_lt real ((real.2.2 r hr).1 _ (List.getElem_mem (l:=r.pins) hi)) s
  apply (test_with_ends ha hb _).mpr
  exact ⟨⟨l2,by simpa using len,ir⟩,pair_greedy real
    (pair_iff.mpr ⟨r,hr,yes,ha,hb⟩ : (a,b) ∈ pairs rows)⟩

private theorem greedy_test_forward {n : ℕ} {rows : List Row} {f : ℕ → O}
    (real : SignedRealization n rows f) {r : Row} (hr : r∈rows) :
    waveFact (chart (marked rows)) r=true → r.present=true := by
  intro test
  obtain ⟨a,ha⟩ : ∃ a, r.pins.head?=some a := by
    cases h : r.pins.head? with
    | none => simp [waveFact,h] at test
    | some a => exact ⟨a,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, r.pins.getLast?=some b := by
    cases h : r.pins.getLast? with
    | none => simp [waveFact,ha,h] at test
    | some b => exact ⟨b,rfl⟩
  let p := chart (marked rows)
  obtain ⟨⟨l2,len,inc⟩,pa,za,pb,zb⟩ := (test_with_ends ha hb p).mp test
  have ma := marked_of_source_coord (by omega : 0<(p a).1) za
  obtain ⟨q,hq,atEnd⟩ := (marked_iff_pair real a).mp ma
  obtain ⟨pq,qa,pr,qr⟩ := pair_greedy real hq
  change (p q.1).1%2=1 at pq
  change (p q.1).2=0 at qa
  change (p q.2).1=(p q.1).1+1 at pr
  change (p q.2).2=0 at qr
  have ea : a=q.1 := by
    rcases atEnd with e|e
    · exact e
    · rw [e,pr] at pa
      omega
  have same : p b=p q.2 := by
    apply Prod.ext
    · rw [pb,ea,pr]
    · rw [zb,qr]
  have eb : b=q.2 := (chart_increasing (marked rows)).injective (congrArg ordinal same)
  obtain ⟨_,qn,j,ja,jb⟩ := pair_data real hq
  have hl : (r.pins.map f).getLast?=some (f b) := by rw [List.getLast?_map,hb]; rfl
  have hhead : (r.pins.map f).head?=some (H j) := by
    rw [List.head?_map,ha,ea,Option.map_some,ja]
  have sorted : (r.pins.map f).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk ik
    rw [List.getElem_map,List.getElem_map]
    have hk' : k<r.pins.length := by simpa using hk
    have hn := (real.2.2 r hr).1 _ (List.getElem_mem (l:=r.pins) hk')
    exact real_pin_lt real (List.pairwise_iff_getElem.mp inc i k (by simpa using hi) hk' ik) hn
  have zc : f b≤cut := eb.symm ▸ real.2.1 _ qn
  have fact := (exact_first_waves _ zc _ _ hl).mpr
    ⟨sorted,by simpa using len,l2,j,eb.symm ▸ jb,hhead⟩
  exact ((real.2.2 r hr).2).mp fact

/-- Complete decision procedure for signed realizability in the
actual first-wave segment; a successful chart is simultaneously
least on all declared coordinates. -/
theorem solve_complete {n : ℕ} {rows : List Row} :
    (∃ cs, solve n rows=some cs) ↔ ∃ a, SignedRealization n rows a := by
  constructor
  · rintro ⟨cs,h⟩
    exact ⟨_,(solve_returns_least h).1⟩
  · rintro ⟨a,real⟩
    let p := chart (marked rows)
    have ok : fits n rows p=true := by
      apply List.all_eq_true.mpr
      intro r hr
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
      refine ⟨(real.2.2 r hr).1,?_⟩
      exact Bool.eq_iff_iff.mpr ⟨greedy_test_forward real hr,greedy_test_backward real hr⟩
    exact ⟨(List.range n).map p,by simp [solve,p,ok]⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalChartSolver

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalChartSolver.waveFact_eq_canonical
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalChartSolver.solve_canonical_sound

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalChartSolver.solve_returns_least




#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalChartSolver.solve_complete

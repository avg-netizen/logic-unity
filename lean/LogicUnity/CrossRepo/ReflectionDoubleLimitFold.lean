import LogicUnity.CrossRepo.ReflectionFirstDoubleLimit

/-! Every finite choice of points below the first doubled cap can be
folded into the single cap, preserving the exact signed diagram and
specified old points. This supplies the existential fragment, not
an alternating back-and-forth strategy. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.DoubleLimitFold

open PureTailChart (pushCap pushCap_old pushCap_top)
open Ordinal Order TaggedSumGame FiniteScaleGeometry FiniteScaleGrid FiniteScaleTranslation
open AllFiniteScales PostLimitUniform FirstDoubleLimit
open LimitTailShift (cut cut_lt cut_cofinal add_limit pair_shift no_cross_cut)
abbrev O := Ordinal.{0}

theorem no_cross_limit {a c : O} (ac : PairAtSomeScale a c) (small : a < limit) : c < limit := by
  obtain ⟨h,i,rfl,rfl⟩ := ac
  have il : i < limit := by
    by_contra! li
    have g := (grid_normal h).strictMono.monotone li
    rw [grid_limit] at g
    have lg : grid h i < low h i := (isNormal_mul_right (width_pos h)).strictMono (lt_add_one _)
    exact (not_lt_of_ge (g.trans lg.le)) small
  rw [←successor,←grid_limit h]
  have st := limit_isLimit.isSuccPrelimit.succ_lt il
  rw [succ_eq_add_one] at st
  -- Only the bound is moved to the h-th grid.
  have q := (grid_normal h).strictMono st
  rw [grid_limit] at q
  simpa only [grid_limit] using q

theorem pair_shift_limit (a c : O) :
    PairAtSomeScale (limit+a) (limit+c) ↔ PairAtSomeScale a c := by
  constructor
  · rintro ⟨h,i,ha,hc⟩
    have step : ∃ j, limit+a=grid h limit+low h j ∧ limit+c=grid h limit+high h j := by
      apply (translated_pair_iff (h:=h) (k:=h) le_rfl limit _).mp ⟨i,ha,hc⟩
      simpa only [grid_limit] using (show limit ≤ limit+a from le_self_add)
    obtain ⟨j,lo,hi⟩ := step
    rw [grid_limit] at lo hi
    exact ⟨h,j,(isNormal_add_right _).strictMono.injective lo,
      (isNormal_add_right _).strictMono.injective hi⟩
  · rintro ⟨h,i,rfl,rfl⟩
    refine ⟨h,limit+i,?_,?_⟩
    · simpa only [grid_limit] using low_translate h limit i
    · simpa only [grid_limit] using high_translate h limit i

noncomputable def fold (h : ℕ) (x : Point target) : Point limit := by
  classical
  by_cases old : x.val < cut h
  · exact ⟨x.val,old.le.trans (cut_lt h).le⟩
  by_cases cap : x.val=target
  · exact ⟨limit,(show limit≤limit from le_rfl)⟩
  have short : x.val-limit < limit := by
    rcases le_total x.val limit with le|le
    · rw [Ordinal.sub_eq_zero_iff_le.mpr le]
      exact limit_isLimit.pos
    · apply (isNormal_add_right limit).strictMono.lt_iff_lt.mp
      rw [Ordinal.add_sub_cancel_of_le le]
      exact lt_of_le_of_ne x.prop cap
  have b := (isNormal_add_right (cut h)).strictMono short
  rw [add_limit] at b
  exact ⟨cut h+(x.val-limit),b.le⟩

theorem fold_old {h : ℕ} {x : Point target} (old : x.val < cut h) : (fold h x).val=x.val := by
  simp [fold,old]

theorem fold_cap (h : ℕ) : (fold h ⟨target,(show target≤target from le_rfl)⟩).val=limit := by
  have nt : ¬ target < cut h := not_lt_of_ge ((cut_lt h).le.trans source_lt.le)
  simp [fold,nt]

theorem fold_new {h : ℕ} {x : Point target} (lx : limit ≤ x.val) (xt : x.val < target) :
    (fold h x).val=cut h+(x.val-limit) := by
  simp [fold,not_lt_of_ge ((cut_lt h).le.trans lx),ne_of_lt xt]

def Allowed (h : ℕ) (x : Point target) : Prop := x.val < cut h ∨ limit ≤ x.val

theorem fold_below {h : ℕ} {x : Point target} (ax : Allowed h x) :
    (fold h x).val < limit ↔ x.val < target := by
  rcases lt_or_eq_of_le (show x.val≤target from x.prop) with lt|eq
  · refine iff_of_true ?_ lt
    rcases ax with old|new
    · rw [fold_old old]; exact old.trans (cut_lt h)
    · rw [fold_new new lt]
      have v := (isNormal_add_right limit).strictMono.lt_iff_lt.mp
        (show limit+(x.val-limit) < limit+limit by rwa [Ordinal.add_sub_cancel_of_le new])
      have z := (isNormal_add_right (cut h)).strictMono v
      rwa [add_limit] at z
  · have eql : x=(⟨target,(show target≤target from le_rfl)⟩ : Point target) := Subtype.ext eq
    rw [eql,fold_cap]; simp

theorem fold_strict {h : ℕ} {x y : Point target} (ax : Allowed h x) (ay : Allowed h y)
    (xy : x.val<y.val) : (fold h x).val<(fold h y).val := by
  have xt : x.val<target := xy.trans_le y.prop
  rcases lt_or_eq_of_le (show y.val≤target from y.prop) with yt|yt
  · rcases ax with xo|xn <;> rcases ay with yo|yn
    · simpa only [fold_old xo,fold_old yo] using xy
    · rw [fold_old xo,fold_new yn yt]
      exact xo.trans_le le_self_add
    · exact ((not_lt_of_ge (xn.trans' (cut_lt h).le)) (xy.trans yo)).elim
    · rw [fold_new xn xt,fold_new yn yt]
      apply (isNormal_add_right _).strictMono
      apply (isNormal_add_right limit).strictMono.lt_iff_lt.mp
      rwa [Ordinal.add_sub_cancel_of_le xn,Ordinal.add_sub_cancel_of_le yn]
  · have eq : y=(⟨target,(show target≤target from le_rfl)⟩ : Point target) := Subtype.ext yt
    rw [eq,fold_cap]
    exact (fold_below ax).mpr xt

theorem fold_order {h : ℕ} {x y : Point target} (ax : Allowed h x) (ay : Allowed h y) :
    x<y ↔ fold h x<fold h y := by
  constructor
  · exact fold_strict ax ay
  · intro lt
    by_contra! le
    rcases lt_or_eq_of_le le with gt|eq
    · exact (not_lt_of_ge (fold_strict ay ax (show y.val<x.val from gt)).le) lt
    · subst y; exact (lt_irrefl _) lt

theorem fold_eq {h : ℕ} {x y : Point target} (ax : Allowed h x) (ay : Allowed h y) :
    x=y ↔ fold h x=fold h y := by
  refine ⟨congrArg _,?_⟩
  intro eq
  rcases lt_trichotomy x y with lt|same|gt
  · exact ((ne_of_lt ((fold_order ax ay).mp lt)) eq).elim
  · exact same
  · exact ((ne_of_gt ((fold_order ay ax).mp gt)) eq).elim

theorem fold_pair {h : ℕ} {x y : Point target} (ax : Allowed h x) (ay : Allowed h y)
    (xt : x.val<target) (yt : y.val<target) :
    PairAtSomeScale x.val y.val ↔ PairAtSomeScale (fold h x).val (fold h y).val := by
  rcases ax with xo|xn <;> rcases ay with yo|yn
  · rw [fold_old xo,fold_old yo]
  · rw [fold_old xo,fold_new yn yt]
    refine iff_of_false ?_ ?_
    · exact fun p => (not_lt_of_ge yn) (no_cross_limit p (xo.trans (cut_lt h)))
    · exact fun p => (not_lt_of_ge le_self_add) (no_cross_cut xo p)
  · rw [fold_new xn xt,fold_old yo]
    refine iff_of_false ?_ ?_
    · rintro ⟨k,i,a,b⟩
      exact (not_lt_of_ge (yo.le.trans ((cut_lt h).le.trans xn))) (a.trans_lt ((low_lt_high k i).trans_eq b.symm))
    · rintro ⟨k,i,a,b⟩
      exact (not_lt_of_ge (yo.le.trans le_self_add)) (a.trans_lt ((low_lt_high k i).trans_eq b.symm))
  · rw [fold_new xn xt,fold_new yn yt,pair_shift]
    nth_rw 1 [←Ordinal.add_sub_cancel_of_le xn,←Ordinal.add_sub_cancel_of_le yn]
    exact pair_shift_limit _ _


def RowShape {b : O} (xs : List (Point b)) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
    ∃ a c, xs.head?=some a ∧ xs.getLast?=some c ∧ PairAtSomeScale a.val c.val

theorem masked_shape {b : O} (exact : ∀ z < b, UnboundedScaleCore.Exact z)
    (high : Bool) (xs : List (Point b)) (l : ℕ) :
    view Fact b high xs l ↔ (∀ x ∈ xs, x.val < b) ∧ RowShape xs l := by
  cases xs with
  | nil => simp [view,Fact,RowShape]
  | cons a as =>
    let xs := a::as
    have non : xs ≠ [] := by simp [xs]
    let c := xs.getLast non
    have lc : xs.getLast?=some c := List.getLast?_eq_some_getLast non
    have ll : (xs.map Subtype.val).getLast?=some c.val := by simp only [List.getLast?_map,lc,Option.map_some]
    change view Fact b high xs l ↔ _
    have hs (cb : c.val < b) : Fact (xs.map Subtype.val) l ↔ RowShape xs l := by
      rw [exact _ cb _ _ ll]
      have pi : (xs.map Subtype.val).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) := by
        rw [List.pairwise_map]; rfl
      simp only [ShapeAtSomeScale,RowShape,pi,List.length_map,List.head?_map,xs,List.head?_cons,
        Option.map_some,Option.some.injEq,exists_eq_left',lc]
      constructor
      · rintro ⟨p,q,r,ep⟩
        exact ⟨p,q,r,a,c,rfl,rfl,ep⟩
      · rintro ⟨p,q,r,u,v,rfl,rfl,ep⟩
        exact ⟨p,q,r,ep⟩
    constructor
    · rintro ⟨f,all|⟨_,rfl⟩⟩
      · exact ⟨all,(hs (all c (List.getLast_mem non))).mp f⟩
      · exact (UnboundedScaleCore.no_one (fun z zc => exact z (zc.trans_le c.prop)) _ ll f).elim
    · rintro ⟨all,form⟩
      exact ⟨(hs (all c (List.getLast_mem non))).mpr form,Or.inl all⟩

private theorem head_mem {A : Type*} {xs : List A} {a : A} (ha : xs.head?=some a) : a ∈ xs := by
  cases xs <;> simp_all

private theorem last_mem {A : Type*} {xs : List A} {a : A} (ha : xs.getLast?=some a) : a ∈ xs := by
  have ne : xs ≠ [] := by intro e; simp [e] at ha
  rw [List.getLast?_eq_some_getLast ne] at ha
  rw [←Option.some.inj ha]
  exact List.getLast_mem ne

theorem rows_fold (h : ℕ) (xs : List (Point target)) (l : ℕ)
    (allowed : ∀ x ∈ xs, Allowed h x) :
    view Fact target true xs l ↔ view Fact limit true (xs.map (fold h)) l := by
  rw [masked_shape FirstDoubleLimit.older,masked_shape (fun _ zc _ _ last => exact_below_limit zc last)]
  have all : (∀ x ∈ xs.map (fold h), x.val < limit) ↔ ∀ x ∈ xs, x.val < target := by
    constructor
    · intro hi x hx
      exact (fold_below (allowed x hx)).mp (hi _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    · intro hi y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact (fold_below (allowed x hx)).mpr (hi x hx)
  rw [all]
  apply and_congr_right
  intro bd
  have inc : (xs.map (fold h)).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    apply List.Pairwise.iff_of_mem
    intro x y hx hy
    exact (fold_order (allowed x hx) (allowed y hy)).symm
  unfold RowShape
  rw [inc,List.length_map]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨a,b,ha,hb,ep⟩
    have am := head_mem ha
    have bm := last_mem hb
    exact ⟨fold h a,fold h b,by simp [List.head?_map,ha],by simp [List.getLast?_map,hb],
      (fold_pair (allowed a am) (allowed b bm) (bd a am) (bd b bm)).mp ep⟩
  · rintro ⟨a,b,ha,hb,ep⟩
    rw [List.head?_map] at ha
    rw [List.getLast?_map] at hb
    obtain ⟨p,hp,pa⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨q,hq,qb⟩ := Option.map_eq_some_iff.mp hb
    subst a b
    have pm := head_mem hp
    have qm := last_mem hq
    exact ⟨p,q,hp,hq,(fold_pair (allowed p pm) (allowed q qm) (bd p pm) (bd q qm)).mpr ep⟩

/-- Every finite target tuple preserves all signed atoms after folding,
not just three-pin positive rows. -/
theorem atomic_fold {n : ℕ} (h : ℕ) (a : Fin n → Point target)
    (allowed : ∀ i, Allowed h (a i)) :
    Atomic (view Fact target true) (view Fact limit true) a (fold h ∘ a) := by
  refine ⟨fun i j => fold_eq (allowed i) (allowed j),fun i j => fold_order (allowed i) (allowed j),?_⟩
  intro k l ids
  have f := rows_fold h (List.ofFn (a ∘ ids)) l (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact allowed (ids i))
  simpa only [List.map_ofFn,Function.comp_assoc] using f


theorem some_cut_allows {n : ℕ} (u : Fin n → Point target) :
    ∃ h, ∀ i, Allowed h (u i) := by
  classical
  let p : Fin n → Point limit := fun i =>
    if hi : (u i).val < limit then ⟨(u i).val,hi.le⟩ else ⟨limit,(show limit≤limit from le_rfl)⟩
  obtain ⟨d,dl,prop⟩ := FirstLongWave.pin_bound limit_isLimit.pos n p
  obtain ⟨h,dh⟩ := LimitTailShift.cut_cofinal dl
  refine ⟨h,fun i => ?_⟩
  by_cases lt : (u i).val < limit
  · have pp := prop i
    simp only [p,lt,dif_pos] at pp
    exact Or.inl (pp.resolve_right (ne_of_lt lt) |>.trans_lt dh)
  · exact Or.inr (le_of_not_gt lt)

theorem fold_push {h : ℕ} {x : Point limit} (use : Allowed h (pushCap source_lt x)) :
    fold h (pushCap source_lt x)=x := by
  apply Subtype.ext
  rcases lt_or_eq_of_le (show x.val≤limit from x.prop) with old|top
  · have eq := pushCap_old source_lt x old
    have small : (pushCap source_lt x).val < cut h :=
      use.resolve_right (by rw [eq]; exact not_le_of_gt old)
    rw [fold_old small,eq]
  · have xx : x=(⟨limit,(show limit≤limit from le_rfl)⟩ : Point limit) := Subtype.ext top
    rw [xx,pushCap_top,fold_cap]

/-- Arbitrarily many existential witnesses lift back across the
cap-push, with arbitrary named source parameters and exact signs. -/
theorem existential_atomic {n m : ℕ} (a : Fin n → Point limit) (v : Fin m → Point target) :
    ∃ u : Fin m → Point limit,
      Atomic (view Fact limit true) (view Fact target true)
        (Fin.append a u) (Fin.append (pushCap source_lt ∘ a) v) := by
  let b := Fin.append (pushCap source_lt ∘ a) v
  obtain ⟨h,use⟩ := some_cut_allows b
  refine ⟨fold h ∘ v,?_⟩
  have atom := atomic_fold h b use
  have eq : fold h ∘ b = Fin.append a (fold h ∘ v) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have ha := use (Fin.castAdd m j)
      have ax : Allowed h (pushCap source_lt (a j)) := by
        simpa [b,Function.comp_def] using ha
      simpa [b,Function.comp_def] using fold_push ax
    · simp [b,Function.comp_def]
  rw [eq] at atom
  exact ⟨fun i j => (atom.1 i j).symm,fun i j => (atom.2.1 i j).symm,
    fun k l ids => (atom.2.2 k l ids).symm⟩


theorem atomic_push {n : ℕ} (a : Fin n → Point limit) :
    Atomic (view Fact limit true) (view Fact target true) a (pushCap source_lt ∘ a) := by
  obtain ⟨h,use⟩ := some_cut_allows (pushCap source_lt ∘ a)
  have atom := atomic_fold h (pushCap source_lt ∘ a) use
  have eq : fold h ∘ (pushCap source_lt ∘ a)=a := by
    funext i
    exact fold_push (use i)
  rw [eq] at atom
  exact ⟨fun i j => (atom.1 i j).symm,fun i j => (atom.2.1 i j).symm,
    fun k l ids => (atom.2.2 k l ids).symm⟩

/-- The candidate cap push passes the one-round game over every
source tuple, including the named cap when present. -/
theorem game_one {n : ℕ} (a : Fin n → Point limit) :
    Game (view Fact limit true) (view Fact target true) 1 a (pushCap source_lt ∘ a) := by
  refine ⟨atomic_push a,?_,?_⟩
  · intro x
    refine ⟨pushCap source_lt x,?_⟩
    change Atomic _ _ _ _
    simpa only [Fin.comp_snoc] using atomic_push (Fin.snoc a x)
  · intro y
    let b : Fin (n+1) → Point target := Fin.snoc (pushCap source_lt ∘ a) y
    obtain ⟨h,use⟩ := some_cut_allows b
    have atom := atomic_fold h b use
    have eq : fold h ∘ b=Fin.snoc a (fold h y) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [b,Function.comp_def]
      · have ax : Allowed h (pushCap source_lt (a j)) := by simpa [b] using use j.castSucc
        simpa [b,Function.comp_def] using fold_push ax
    rw [eq] at atom
    refine ⟨fold h y,?_⟩
    change Atomic _ _ _ _
    exact ⟨fun i j => (atom.1 i j).symm,fun i j => (atom.2.1 i j).symm,
      fun k l ids => (atom.2.2 k l ids).symm⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.DoubleLimitFold

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.DoubleLimitFold.fold_pair

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.DoubleLimitFold.atomic_fold

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.DoubleLimitFold.existential_atomic

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.DoubleLimitFold.game_one

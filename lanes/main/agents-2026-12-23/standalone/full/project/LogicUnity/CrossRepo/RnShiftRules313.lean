-- Origin: logic-unity, module LogicUnity.CrossRepo.RnShiftRules313; 440 of 462 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Alexander313.Carlson.GeneratingRules
import LogicUnity.CrossRepo.RnShiftLift313

/-! # RnShiftRules313

12 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnShift313:
`Frame.below`, `firstPos`, `generatesShift`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnShift313

open Alexander313.Carlson Alexander313.Carlson.Str

variable {P Q T : Str O} {a b p q : O} {d : O → ℕ} {h g cut : O → O} {X Y N : Finset O}

def Spread (P : Str O) (X Y : Finset O) (h : O → O) (a : O) :=
  ∀ ξ : O, ξ < a → ∃ r, (P.restrict (X ∪ Y)).CoveringR r ∧
    (∀ x ∈ X, r x = h x) ∧ ∀ y ∈ Y, ξ < r y ∧ r y < a

theorem boundCut (X : Finset O) (h : O → O) (l : ∀ x ∈ X, h x < a)
    (ξ : O) (e : ξ < a) : ∃ η, η < a ∧ ξ ≤ η ∧ ∀ x ∈ X, h x ≤ η := by
  let S := insert ξ (X.image h)
  have ne : S.Nonempty := ⟨ξ,Finset.mem_insert_self _ _⟩
  refine ⟨S.max' ne,?_,S.le_max' _ (Finset.mem_insert_self _ _),
    fun _ hx => S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))⟩
  rcases Finset.mem_insert.mp (S.max'_mem ne) with eq|m
  · exact eq.trans_lt e
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp m
  exact eq.symm.trans_lt (l x hx)

theorem Spread.up (s : Spread P X Y h a) (r : R2 a b)
    (l : ∀ x ∈ X, h x < a) (sep : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (mo : ∀ x ∈ X, ∀ y ∈ X, x < y → h x < h y) : Spread P X Y h b := by
  let A := P.restrict (X ∪ Y)
  have co : CofinalCopies R1 R2 (X.image h) A.indexedFirst A.indexedSecond a := by
    intro ξ t
    obtain ⟨f,c,w,u⟩ := s ξ t
    refine ⟨Y.image f,?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact u y hy
    · have cov := IsCovering.coversStructure_image c
      have eq : X.image f = X.image h := Finset.image_congr w
      change CoversStructure R1 R2 ((X ∪ Y).image f) A.indexedFirst A.indexedSecond at cov
      rwa [Finset.image_union,eq] at cov
  have co' := R2_cofinal r _ (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact l x hx) _ _ co
  intro ξ t
  obtain ⟨η,e,w,u⟩ := boundCut X h (fun x hx => (l x hx).trans_le (R2_le r)) ξ t
  obtain ⟨Z,hZ,c⟩ := co' η e
  obtain ⟨f,cov,fix,mem⟩ := exists_covering_extension_of_coversStructure
    (A := A) (X := X) (Y := Z) (h := h) Finset.subset_union_left
    (fun x hx y hy n => sep x hx y ((Finset.mem_union.mp hy).resolve_left n))
    mo (fun x hx z hz => (u x hx).trans_lt (hZ z hz).1) c
  refine ⟨f,cov,fix,fun y hy => ?_⟩
  have hz := hZ _ (mem y (Finset.mem_union_right _ hy) (fun e => (sep y e y hy).false))
  exact ⟨w.trans_lt hz.1,hz.2⟩

/-- Reflect an already covered diagram, retaining all lower parameters. -/
theorem backCopy (c : P.CoveringR g) (l : ∀ x ∈ P.U, g x < b)
    (r : R1 a b) (ξ : O) (t : ξ < a) (flag : Prop) (s : flag → R2 a b) :
    ∃ f, P.CoveringR f ∧ (∀ x ∈ P.U, f x < a) ∧
    (∀ x ∈ P.U, g x < a → f x = g x) ∧ (∀ x ∈ P.U, a ≤ g x → ξ < f x) ∧
    (flag → ∀ x ∈ P.U, a ≤ g x → R1 (g x) b → R1 (f x) a) := by
  have m (x) (hx : x ∈ P.U) := Finset.mem_image_of_mem g hx
  have w : ∀ z ∈ P.U.image g, z < b := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact l x hx
  have e : ∃ f, CoveringCopy R1 R2 (P.U.image g) f a ∧
      (∀ z ∈ P.U.image g, a ≤ z → ξ < f z) ∧
      (flag → ∀ z ∈ P.U.image g, a ≤ z → R1 z b → R1 (f z) a) := by
    by_cases i : flag
    · obtain ⟨f,u,v,j⟩ := R2_copy (s i) _ w ξ t
      exact ⟨f,u,v,fun _ => j⟩
    · obtain ⟨f,u,v⟩ := R1_copy r _ w ξ t
      exact ⟨f,u,v,fun j => (i j).elim⟩
  obtain ⟨f,u,v,j⟩ := e
  exact ⟨f ∘ g,⟨fun x hx y hy l => u.2.2.1 _ (m x hx) _ (m y hy) (c.1 x hx y hy l),
    fun x hx y hy l => u.2.2.2.1 _ (m x hx) _ (m y hy) (c.2.1 x hx y hy l),
    fun x hx y hy l => u.2.2.2.2 _ (m x hx) _ (m y hy) (c.2.2 x hx y hy l)⟩,
    fun x hx => u.1 _ (m x hx),fun x hx => u.2.1 _ (m x hx),fun x hx => v _ (m x hx),
    fun i x hx => j i _ (m x hx)⟩

/-- First reflect the accessible part into a, then use the second row
from a to b to place it cofinally below b over the same fixed prefix. -/
theorem Frame.tail (f : Frame a b P d h) (hq : q ∈ P.U) (z : d q = 2)
    (xl : ∀ x ∈ X, x ∈ P.U ∧ d x = 0)
    (yl : ∀ y ∈ Y, y ∈ P.U ∧ 2 ≤ d y ∧ y < q) :
    Spread P X Y h b := by
  have sep (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : x < y := by
    obtain ⟨u,n⟩ := xl x hx
    obtain ⟨v,m,_⟩ := yl y hy
    exact lt_of_not_ge fun l => by have := f.mono _ v _ u l; omega
  have lx (x) (hx : x ∈ X) := f.lo x (xl x hx).1 (xl x hx).2
  apply Spread.up _ f.two lx sep (fun x hx y hy =>
    f.ord _ (xl x hx).1 _ (xl y hy).1 (by rw [(xl y hy).2]; decide))
  intro ξ t
  obtain ⟨g,c,fix,lo,hi,ac⟩ := f.family ξ t
  have sub : X ∪ Y ⊆ P.U := fun x hx =>
    (Finset.mem_union.mp hx).elim (fun l => (xl _ l).1) (fun r => (yl _ r).1)
  have lt (y) (hy : y ∈ Y) := c.1 y (yl _ hy).1 q hq (yl _ hy).2.2
  have cg := c.mono (P.restrict_isSub sub)
  have fx (x) (hx : x ∈ X) := fix _ (xl x hx).1 (xl x hx).2
  rcases lt_or_ge (g q) a with l|l
  · exact ⟨g,cg,fx,fun y hy => ⟨hi _ (yl _ hy).1 (yl _ hy).2.1,(lt _ hy).trans l⟩⟩
  have low : ∀ x ∈ X ∪ Y, g x < g q := by
    intro x hx
    rcases Finset.mem_union.mp hx with u|u
    · rw [fx x u]; exact (lx x u).trans_le l
    · exact lt x u
  obtain ⟨w,cw,u,v,j,_⟩ := backCopy cg low (ac _ hq z _ l le_rfl) ξ t False False.elim
  refine ⟨w,cw,?_,?_⟩
  · intro x hx
    rw [v _ (Finset.mem_union_left _ hx) ((fx x hx).trans_lt (lx x hx)),fx x hx]
  · intro y hy
    have m := Finset.mem_union_right X hy
    refine ⟨?_,u y m⟩
    rcases lt_or_ge (g y) a with e|e
    · rw [v y m e]; exact hi _ (yl _ hy).1 (yl _ hy).2.1
    · exact j y m e

/-- Restore a genuine covering of the entire prefix below q. The last
region below q can be placed above all the shifted values at once. -/
theorem Frame.below (pat : P.IsPattern) (f : Frame a b P d h) (hq : q ∈ P.U) (z : d q ≤ 2)
    (l : 0 < h q) :
    ∃ v, (P.restrict (P.U.filter (· < q))).CoveringR v ∧ (∀ x ∈ P.U, x < q → v x < h q) ∧
      (∀ x ∈ P.U, x < q → d x ≤ 1 → v x = h x) ∧
      (∀ x ∈ P.U, ∀ y ∈ P.U, d x ≤ 1 → x < q → 2 ≤ d y → y < q → h x < v y) := by
  let X := P.U.filter (fun x => d x = 0)
  let Y := P.U.filter (fun y => 2 ≤ d y ∧ y < q)
  let M := P.U.filter (fun x => d x ≤ 1 ∧ x < q)
  have eq (x) (hx : x ∈ P.U) (n : x < q) (w : d x ≤ 1) : h x < h q := by
    rcases lt_or_ge (d q) 2 with u|u
    · exact f.ord _ hx _ hq (by omega) n
    rw [f.high _ hq u]
    rcases (show d x = 0 ∨ d x = 1 by omega) with e|e
    · exact (f.lo x hx e).trans f.ab
    · exact f.mid x hx e
  by_cases top : d q = 2
  · obtain ⟨ξ,t,_,w⟩ := boundCut M h (fun x hx =>
      eq x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.2
        (Finset.mem_filter.mp hx).2.1) 0 l
    have bq := f.high q hq top.ge
    obtain ⟨g,c,fix,hi⟩ := f.tail (X := X) (Y := Y) hq top
      (fun _ hx => Finset.mem_filter.mp hx) (fun _ hy => Finset.mem_filter.mp hy) ξ (t.trans_eq bq)
    let v := fun x => if d x ≤ 1 then h x else g x
    have lo (x) (n : d x ≤ 1) : v x = h x := if_pos n
    have up' (x) (n : 2 ≤ d x) : v x = g x := if_neg (by omega)
    have sep (x) (hx : x ∈ P.U) (y) (hy : y ∈ P.U) (dx : d x ≤ 1) (xq : x < q)
        (dy : 2 ≤ d y) (yq : y < q) : h x < v y := by
      rw [up' y dy]
      exact (w _ (Finset.mem_filter.mpr ⟨hx,dx,xq⟩)).trans_lt
        (hi _ (Finset.mem_filter.mpr ⟨hy,dy,yq⟩)).1
    have low (x) (hx : x ∈ P.U) (xq : x < q) : v x < h q := by
      by_cases dx : d x ≤ 1
      · rw [lo x dx]; exact eq x hx xq dx
      rw [up' x (by omega),bq]
      exact (hi _ (Finset.mem_filter.mpr ⟨hx,by omega,xq⟩)).2
    have big (x) (hx : x ∈ P.U) (xq : x < q) (dx : d x ≠ 1) :
        x ∈ X ∪ Y ∧ v x = g x := by
      rcases (show d x = 0 ∨ 2 ≤ d x by omega) with e|e
      · have m : x ∈ X := Finset.mem_filter.mpr ⟨hx,e⟩
        exact ⟨Finset.mem_union_left _ m,(lo _ (by omega)).trans (fix _ m).symm⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,e,xq⟩),up' _ e⟩
    let B := P.U.filter (· < q)
    have rel (k) (x) (hx : x ∈ B) (y) (hy : y ∈ B) (r : P.rel k x y) : edge k (v x) (v y) := by
      obtain ⟨xP,xq⟩ := Finset.mem_filter.mp hx
      obtain ⟨yP,yq⟩ := Finset.mem_filter.mp hy
      have le := f.mono _ xP _ yP (pat.rel_le k xP yP r)
      by_cases dy : d y ≤ 1
      · rw [lo _ dy,lo _ (le.trans dy)]
        exact f.holds xP yP (by omega) r
      by_cases dx : d x = 1
      · cases k
        · have r' := f.one _ xP _ yP r
          rw [f.high _ yP (by omega)] at r'
          rw [lo _ dx.le]
          exact R1_between r' (sep x xP y yP dx.le xq (by omega) yq).le ((low _ yP yq).trans_eq bq).le
        · exact (f.stop x xP y yP dx (by omega) r).elim
      obtain ⟨mx,ex⟩ := big x xP xq dx
      obtain ⟨my,ey⟩ := big y yP yq (by omega)
      rw [ex,ey]
      exact covRel c k mx my r
    refine ⟨v,⟨?_,rel .one,rel .two⟩,low,fun x _ _ => lo x,sep⟩
    intro x hx y hy xy
    obtain ⟨xP,xq⟩ := Finset.mem_filter.mp hx
    obtain ⟨yP,yq⟩ := Finset.mem_filter.mp hy
    have l := f.mono _ xP _ yP xy.le
    by_cases dy : d y ≤ 1
    · rw [lo _ dy,lo _ (l.trans dy)]; exact f.ord x xP y yP dy xy
    by_cases dx : d x ≤ 1
    · rw [lo _ dx]; exact sep x xP y yP dx xq (by omega) yq
    obtain ⟨mx,ex⟩ := big x xP xq (by omega)
    obtain ⟨my,ey⟩ := big y yP yq (by omega)
    rw [ex,ey]; exact c.1 _ mx _ my xy
  · have u (x) (hx : x ∈ P.U) (xq : x < q) : d x ≤ 1 :=
      (f.mono x hx q hq xq.le).trans (by omega)
    refine ⟨h,⟨?_,?_,?_⟩,fun x hx n => eq _ hx n (u _ hx n),fun _ _ _ _ => rfl,?_⟩
    · intro x hx y hy
      obtain ⟨yP,yq⟩ := Finset.mem_filter.mp hy
      exact f.ord _ (Finset.mem_filter.mp hx).1 _ yP (u _ yP yq)
    · exact fun x hx y hy => f.one _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1
    · intro x hx y hy
      obtain ⟨yP,yq⟩ := Finset.mem_filter.mp hy
      exact f.rel _ (Finset.mem_filter.mp hx).1 _ yP ((u _ yP yq).trans (by decide : 1 ≤ 2))
    · intro x hx y hy _ _ n t
      have := u y hy t
      omega

/-- Place one new block. All old-to-new first edges follow by convexity. -/
theorem attach (f : Frame a b P d h) (c : P.Continuous Q) (pat : Q.IsPattern)
    (hp : p ∈ P.U) (_z : d p = 1) (eq : Q.U = P.U ∪ N)
    (jn : ∀ x ∈ N, JustBelow P.U p x)
    (lo : ∀ x ∈ N, cut p < g x ∧ g x < h p)
    (sep : ∀ x ∈ P.U, x < p → ∀ y ∈ N, h x < g y)
    (mo : ∀ x ∈ N, ∀ y ∈ N, x < y → g x < g y)
    (rel : ∀ k, ∀ x ∈ N, ∀ y ∈ N, Q.rel k x y → edge k (g x) (g y))
    (into : ∀ x ∈ P.U, ∀ y ∈ N, Q.r₂ x y → R2 (h x) (g y))
    (out : ∀ x ∈ N, Q.r₁ x p → R1 (g x) (h p))
    (no : ∀ x ∈ N, ∀ y ∈ P.U, Q.r₂ x y → False) :
    ∃ m, Middle P Q d h cut m := by
  let m (x) := if x ∈ N then g x else h x
  have old (x) (hx : x ∈ P.U) : m x = h x :=
    if_neg fun t => (jn x t).not_mem hx
  have new (x) (hx : x ∈ N) : m x = g x := if_pos hx
  have split (x) (hx : x ∈ Q.U) := Finset.mem_union.mp (eq ▸ hx : x ∈ P.U ∪ N)
  have cap (x) (hx : x ∈ N) : LeastGE P.U x p :=
    ⟨hp,(jn x hx).2.1.le,fun y hy n => le_of_not_gt fun l => n.not_gt ((jn x hx).2.2 y hy l)⟩
  have ord (x) (hx : x ∈ Q.U) (y) (hy : y ∈ Q.U) (w : placed P d y = 1) (l : x < y) :
      m x < m y := by
    rcases split x hx with u|u <;> rcases split y hy with v|v
    · rw [old _ u,old _ v]; exact f.ord _ u _ v ((atOld v).symm.trans w).le l
    · rw [old _ u,new _ v]; exact sep _ u (l.trans (jn y v).2.1) y v
    · rw [new _ u,old _ v]
      rcases ((cap x u).2.2 y v l.le).lt_or_eq with t|rfl
      · exact (lo x u).2.trans (f.ord _ hp _ v ((atOld v).symm.trans w).le t)
      · exact (lo x u).2
    · rw [new _ u,new _ v]; exact mo x u y v l
  have rr (k) (x) (hx : x ∈ Q.U) (y) (hy : y ∈ Q.U) (w : placed P d y = 1)
      (r : Q.rel k x y) : edge k (m x) (m y) := by
    have l := pat.rel_le k hx hy r
    rcases split x hx with u|u <;> rcases split y hy with v|v
    · rw [old _ u,old _ v]
      exact f.holds u v (((atOld v).symm.trans w).le.trans (by decide : 1 ≤ 2)) ((c.1.rel_iff u v k).mpr r)
    · rw [old _ u,new _ v]
      cases k
      · have t := c.rel_up_of_rel pat .one hx hy (show LeastGE P.U x x from
          ⟨u,le_rfl,fun _ _ s => s⟩) (cap _ v) r
        exact R1_between (f.one _ u _ hp t) (sep x u (l.trans_lt (jn y v).2.1) y v).le (lo _ v).2.le
      · exact into x u y v r
    · rw [new _ u,old _ v]
      cases k
      · have e := c.factor_rel_to_old pat (k := .one) hx v (cap _ u) r
        exact R1_trans (out x u e.1) (f.one _ hp _ v e.2)
      · exact (no _ u _ v r).elim
    · rw [new _ u,new _ v]; exact rel k _ u _ v r
  refine ⟨m,old,?_,fun x hx y hy _ => ord _ hx _ hy,fun k x hx y hy _ => rr k _ hx _ hy,?_,?_⟩
  · intro q x hx w _
    have n := (split x hx).resolve_left w.not_mem
    rw [w.unique (jn x n),new x n]; exact (lo x n).1
  · intro x hx y hy l w
    rw [← old x hx]
    exact ord x (c.1.1 hx) y hy w (lt_of_not_ge fun t => by
      have := ((placemono f c hy (c.1.1 hx) t).trans_eq (atOld hx)).trans_eq l
      omega)
  · intro k x hx y hy _ w
    rw [← old x hx]; exact rr k x (c.1.1 hx) y hy w

theorem firstPos {s t : O} (l : s < t) (r : R1 s t) : 0 < s := by
  obtain ⟨g,c⟩ := R1_copy' r {s} (by simpa using l)
  exact lt_of_le_of_lt (show 0 ≤ g s from bot_le) (c.1 s (by simp))

theorem downShift {k : Lvl} (D : P.DownData k p q X N g) :
    Shift a b P (P.downward k p q N g) := by
  intro d h f cut lim
  let T := P.downward k p q N g
  by_cases z : d p = 1
  swap
  · refine ⟨h,unchanged D.isSub f ?_⟩
    intro x hx dx
    exact (Finset.mem_union.mp hx).resolve_right fun n => z ((atNew (D.leastGE_new n)).symm.trans dx)
  have dq := f.reach _ D.ha _ D.hb z D.ab₁
  have hpq : h p < h q := by
    by_cases l : 2 ≤ d q
    · rw [f.high _ D.hb l]; exact f.mid _ D.ha z
    · exact f.ord _ D.ha _ D.hb (by omega) D.hab
  have r := f.one _ D.ha _ D.hb D.ab₁
  have pos := firstPos hpq r
  obtain ⟨v,c,w,fix,sep⟩ := f.below D.pat D.hb dq (pos.trans hpq)
  let B := P.U.filter (· < q)
  have mp : p ∈ B := Finset.mem_filter.mpr ⟨D.ha,D.hab⟩
  have mg (x) (hx : x ∈ N) : g x ∈ B :=
    Finset.mem_filter.mpr ⟨(D.g_props hx).1,(D.g_props hx).2.2⟩
  have fp := fix p D.ha D.hab z.le
  have ge (x) (hx : x ∈ N) : h p ≤ v (g x) :=
    fp.symm.le.trans (IsCovering.le_of_le c mp (mg x hx) (D.g_props hx).2.1)
  obtain ⟨u,cu,lo,fu,hi,links⟩ := backCopy c (fun x hx =>
    w x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2) r (cut p) (lim p D.ha z pos)
    (k = .two) (by intro eq; subst k; exact f.rel _ D.ha _ D.hb dq D.hrel)
  refine attach (g := u ∘ g) f D.continuous D.isPattern D.ha z rfl
    (fun x hx => ⟨D.ha,D.hNa x hx,D.hNL x hx⟩)
    (fun x hx => ⟨hi _ (mg x hx) (ge x hx),lo _ (mg x hx)⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx l y hy
    have m : x ∈ B := Finset.mem_filter.mpr ⟨hx,l.trans D.hab⟩
    have e := fix x hx (l.trans D.hab) ((f.mono _ hx _ D.ha l.le).trans z.le)
    have v' := cu.1 _ m _ (mg y hy) (l.trans_le (D.g_props hy).2.1)
    rw [fu x m (e.trans_lt (f.ord x hx p D.ha z.le l)),e] at v'
    exact v'
  · exact fun x hx y hy l => cu.1 _ (mg x hx) _ (mg y hy) (D.hmono _ hx _ hy l)
  · intro i x hx y hy e
    apply covRel cu i (mg x hx) (mg y hy)
    cases i
    · change P.r₁ (g x) (g y); simpa only [D.back_N hx,D.back_N hy] using (D.r₁_low (D.low_of_N hx) (D.low_of_N hy)).mp e
    · change P.r₂ (g x) (g y); simpa only [D.back_N hx,D.back_N hy] using (D.r₂_low (D.low_of_N hx) (D.low_of_N hy)).mp e
  · intro x hx y hy e
    have l : x < p := (D.isPattern.le₁ _ (D.isSub.1 hx) _ (Finset.mem_union_right _ hy)
      (D.isPattern.sub₂ _ (D.isSub.1 hx) _ (Finset.mem_union_right _ hy) e)).trans_lt (D.hNa y hy)
    have m : x ∈ B := Finset.mem_filter.mpr ⟨hx,l.trans D.hab⟩
    have fx := fix x hx (l.trans D.hab) ((f.mono _ hx _ D.ha l.le).trans z.le)
    have er := (D.r₂_low (D.low_of_L hx l) (D.low_of_N hy)).mp e
    rw [D.back_L hx,D.back_N hy] at er
    have v' := cu.2.2 _ m _ (mg y hy) er
    rw [fu x m (fx.trans_lt (f.ord x hx p D.ha z.le l)),fx] at v'
    exact v'
  · intro x hx e
    obtain ⟨k2,u',_⟩ := (D.r₁_NH hx D.ha le_rfl).mp e
    apply links k2 _ (mg x hx) (ge x hx)
    have d1 : d q ≤ 1 := by
      by_contra! bad
      subst k; exact f.stop _ D.ha _ D.hb z bad D.hrel
    rw [fix _ (D.g_props hx).1 (D.g_props hx).2.2
      ((f.mono _ (D.g_props hx).1 _ D.hb (D.g_props hx).2.2.le).trans d1)]
    exact f.one _ (D.g_props hx).1 _ D.hb u'
  · intro x hx y hy e
    exact D.not_r₂_NH hx hy ((D.leastGE_new hx).2.2 y hy
      (D.isPattern.le₁ _ (Finset.mem_union_right _ hx) _ (D.isSub.1 hy)
        (D.isPattern.sub₂ _ (Finset.mem_union_right _ hx) _ (D.isSub.1 hy) e))) e

theorem upShift (D : P.UpData Q p q N g) (cv : P.CofinallyValid Q) (ih : Shift a b P Q) :
    Shift a b P (P.upward Q p q N g) := by
  intro d h f cut lim
  by_cases z : d q = 1
  swap
  · refine ⟨h,unchanged D.isSub f ?_⟩
    intro x hx dx
    exact (Finset.mem_union.mp hx).resolve_right fun n => z ((atNew (D.leastGE_new n)).symm.trans dx)
  let L := P.U.filter (· < p)
  let M := Q.U \ P.U
  let B := P.U.filter (· < q)
  have ml (x) (hx : x ∈ L) := Finset.mem_filter.mp hx
  have mb (x) (hx : x ∈ B) := Finset.mem_filter.mp hx
  have xm (x) (hx : x ∈ M) := Finset.mem_sdiff.mp hx
  have sub : L ∪ M ⊆ Q.U := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun l => D.cont.1.1 (ml x l).1) (fun n => (xm x n).1)
  have less (x) (hx : x ∈ P.U) (l : x < q) := f.ord x hx _ D.hb z.le l
  have lp := less p D.ha D.hab
  have low (x) (hx : x ∈ L) := f.ord x (ml x hx).1 p D.ha
    ((f.mono p D.ha q D.hb D.hab.le).trans z.le) (ml x hx).2
  have dp := (f.mono p D.ha q D.hb D.hab.le).trans z.le
  have S : Spread Q L M h (h p) := by
    intro ξ l
    rcases (show d p = 0 ∨ d p = 1 by omega) with w|w
    · obtain ⟨k,ck,fk,_,_,_⟩ := f.family 0 f.pos
      have kp := fk p D.ha w
      obtain ⟨r,cr,fr,hr⟩ := cv.2 k ck (fun x => if x = p then ξ else 0) (by
        intro x hx t
        split
        · subst x; rwa [kp]
        · exact t)
      refine ⟨r,cr.mono (Q.restrict_isSub sub),?_,?_⟩
      · intro x hx
        obtain ⟨u,n⟩ := ml x hx
        rw [fr x u,fk x u (Nat.eq_zero_of_le_zero ((f.mono _ u _ D.ha n.le).trans w.le))]
      · intro y hy
        obtain ⟨u,n⟩ := xm y hy
        have j := D.ext.2.2.2 y u n
        have t := cr.1 y u _ (D.cont.1.1 D.ha) j.2.1
        rw [fr p D.ha,kp] at t
        exact ⟨by simpa using hr _ _ u j,t⟩
    · obtain ⟨r,j⟩ := ih _ _ f (fun x => if x = p then ξ else 0) (by
        intro x hx _ t
        split
        · subst x; exact l
        · exact t)
      obtain ⟨t,f',fix,e⟩ := f.extend D.cont D.pat cv j
      have tag (x) (hx : x ∈ M) : placed P d x = 1 := by
        have h' := D.ext.2.2.2 x (xm x hx).1 (xm x hx).2
        exact (atNew ⟨D.ha,h'.2.1.le,fun y hy l => le_of_not_gt fun a => l.not_gt (h'.2.2 _ hy a)⟩).trans w
      have valid (x) (hx : x ∈ L ∪ M) : placed P d x ≤ 1 := by
        rcases Finset.mem_union.mp hx with u|u
        · rw [atOld (ml _ u).1]
          exact (f.mono x (ml x u).1 p D.ha (ml x u).2.le).trans dp
        · exact (tag _ u).le
      refine ⟨t,⟨fun x hx y hy => f'.ord _ (sub hx) _ (sub hy) (valid _ hy),
        fun x hx y hy => f'.one _ (sub hx) _ (sub hy),
        fun x hx y hy => f'.rel _ (sub hx) _ (sub hy) ((valid _ hy).trans (by decide : 1 ≤ 2))⟩,
        fun _ hx => fix _ (ml _ hx).1,?_⟩
      intro x hx
      have j' := D.ext.2.2.2 x (xm x hx).1 (xm x hx).2
      have t' := f'.ord x (xm x hx).1 _ (D.cont.1.1 D.ha) ((atOld D.ha).le.trans dp) j'.2.1
      rw [fix _ D.ha] at t'
      refine ⟨?_,t'⟩
      rw [e _ (xm x hx).1 (tag _ hx)]
      simpa using j.above _ _ (xm x hx).1 j' w
  have sep (x) (hx : x ∈ L) (y) (hy : y ∈ M) :=
    (D.ext.2.2.2 y (xm _ hy).1 (xm _ hy).2).2.2 _ (ml x hx).1 (ml x hx).2
  have co := S.up (f.rel _ D.ha _ D.hb (by omega) D.hrel) low sep (fun x hx y hy =>
    f.ord _ (ml x hx).1 _ (ml y hy).1 ((f.mono _ (ml y hy).1 _ D.ha (ml y hy).2.le).trans dp))
  obtain ⟨ξ,l,t,o⟩ := boundCut B h (fun x hx => less _ (mb x hx).1 (mb x hx).2)
    (cut q) (lim q D.hb z ((show 0 ≤ h p from bot_le).trans_lt lp))
  obtain ⟨u,cu,fix,hi⟩ := co ξ l
  have m (x) (hx : x ∈ N) : g x ∈ M := Finset.mem_sdiff.mpr (D.g_mem hx)
  have mm (x) (hx : x ∈ N) := Finset.mem_union_right L (m x hx)
  have above (x) (hx : x ∈ P.U) (e : x < q) (y) (hy : y ∈ N) :=
    (o _ (Finset.mem_filter.mpr ⟨hx,e⟩)).trans_lt (hi _ (m y hy)).1
  refine attach (g := u ∘ g) f D.continuous D.isPattern D.hb z rfl
    (fun x hx => ⟨D.hb,D.hNb x hx,D.hNL x hx⟩)
    (fun x hx => ⟨t.trans_lt (hi _ (m x hx)).1,(hi _ (m x hx)).2⟩) above
    (fun x hx y hy l => cu.1 _ (mm _ hx) _ (mm _ hy) (D.hmono _ hx _ hy l)) ?_ ?_ ?_ ?_
  · intro i x hx y hy r
    cases i
    · exact cu.2.1 _ (mm _ hx) _ (mm _ hy) ((D.r₁_NN hx hy).mp r)
    · exact cu.2.2 _ (mm _ hx) _ (mm _ hy) ((D.r₂_NN hx hy).mp r)
  · intro x hx y hy r
    obtain ⟨l,e⟩ := (D.r₂_PN hx hy).mp r
    have u' : x ∈ L := Finset.mem_filter.mpr ⟨hx,l⟩
    rw [← fix _ u']
    exact cu.2.2 _ (Finset.mem_union_left _ u') _ (mm _ hy) e
  · exact fun _ hx r => (D.not_r₁_NP hx D.hb r).elim
  · exact fun _ hx _ hy => D.not_r₂_NP hx hy

theorem ruleShift (r : P.GeneratingRule Q) : Shift a b P Q := by
  induction r using GeneratingRule.rec (motive_2 := fun P Q _ => Shift a b P Q)
  · rename_i pat sub eq
    exact fun _ h f _ _ => ⟨h,unchanged sub f fun _ hx _ => eq ▸ hx⟩
  · exact downShift (by assumption)
  · rename_i rule D ih
    exact upShift D rule.cofinallyValid ih
  · rename_i chain sub ext ih
    exact ih.restrict sub ext.1.1
  · rename_i rule emb L min ih
    exact ih.lift rule.continuous rule.cofinallyValid L min
      (min.continuous_of_continuous_source L rule.continuous emb)
  · exact fun _ h f _ _ => ⟨h,unchanged (IsSub.refl _) f fun _ hx _ => hx⟩
  · rename_i chain rule ih jh
    exact ih.chain jh chain.continuous rule.continuous chain.target_pattern chain.cofinallyValid

/-- The shift survives an arbitrary finite generating chain and its
final restriction, including points introduced only in the derivation. -/
theorem generatesShift (r : P.Generates Q) : Shift a b P Q := by
  obtain ⟨T,c,i,l⟩ := r
  suffices Shift a b P T from this.restrict i l
  clear i l
  induction c using ExactlyGenerates.rec (motive_1 := fun _ _ _ => True)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rename_i pat; exact ruleShift (.refl pat)
  · rename_i chain rule ih _
    exact ih.chain (ruleShift rule) chain.continuous rule.continuous chain.target_pattern chain.cofinallyValid

end LogicUnity.CrossRepo.RnShift313

end

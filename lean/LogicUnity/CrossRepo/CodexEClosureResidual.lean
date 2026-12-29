import LogicUnity.CrossRepo.CodexEClosurePins
import LogicUnity.CrossRepo.CodexEClosureCubic
import LogicUnity.CrossRepo.CodexEClosureBarriers
import LogicUnity.CrossRepo.CodexEClosureMinimum

/-! ## Held -/

/-! The first address forced above y by bounded positive maps fixing
the root. All earlier addresses of a given finite diagram can be
moved below y simultaneously. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (BoundedPos unguarded_bounded)
open scoped Ordinal

namespace UnblockedRoot
variable {L M y J : Point} (H : UnblockedRoot L M y J)

private def RootHeld (J M y z : Point) : Prop :=
  ∃ D : Finset Point, (∀ a ∈ D, a ≤ M) ∧
    ∀ f, BoundedPos M D f → f J = J → y ≤ f z

include H

/-- A strict interior point reaching M would already be forced by a
test strictly below y, contrary to its own width-zero response. -/
theorem no_interior_root (tests : BelowTests J y)
    {p : Point} (jp : J < p) (py : p < y) (r : Reach p M) : False := by
  classical
  obtain ⟨V,vl,test⟩ := tests p jp.le py
  let A := insert J (insert p V)
  have ja : J ∈ A := by simp [A]
  have pa : p ∈ A := by simp [A]
  have sub : V ⊆ A := by intro z hz; simp [A,hz]
  obtain ⟨f,R⟩ := r.respond A (by
    intro z hz
    simp only [A,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|h
    exacts [H.jm,py.trans H.below,(vl _ h).trans H.below])
  exact (R.bound _ pa).not_ge (test f ((posMap_of_response R).sub sub) (R.fix _ ja jp).ge)

private theorem root_free (gl : Guard M L) (tests : BelowTests J y) :
    ¬RootHeld J M y y := by
  classical
  rintro ⟨D,dl,test⟩
  have jy : J < y :=
    (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_le (H.interval gl)
  obtain ⟨V,jv,vl,guard⟩ := H.first J jy
  let F := insert M (insert y (D ∪ V))
  have low : ∀ a ∈ F, a ≤ M := by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|rfl|h|h
    exacts [le_rfl,H.below.le,dl _ h,vl _ h]
  have df : D ⊆ F := by intro z hz; simp [F,hz]
  have vf : V ⊆ F := by intro z hz; simp [F,hz]
  have jf := vf jv
  have yf : y ∈ F := by simp [F]
  have mf : M ∈ F := by simp [F]
  obtain ⟨f,P,drop⟩ := unguarded_bounded H.base.toTop H.end_reach gl H.roof
    (H.lower.trans_lt jy) H.below H.bad low
  have lo := guard f (P.pos.sub vf)
  have hi := (P.pos.mono _ jf _ yf jy).trans drop
  have r : Reach (f J) (f M) := P.pos.keep 0 _ _ H.root (fun _ _ => ⟨jf,mf⟩)
  rw [P.fixRoof] at r
  have eq : f J = J := (lo.eq_of_not_lt fun lt => H.no_interior_root tests lt hi r).symm
  exact drop.not_ge (test f (P.sub df) eq)

theorem first_held (gl : Guard M L) (tests : BelowTests J y) :
    ∃ z, y < z ∧ z ≤ M ∧ ∀ G : Finset Point, (∀ a ∈ G, a ≤ M) →
      ∃ f, PosMap G f ∧ f J = J ∧ y ≤ f z ∧ (∀ a ∈ G, f a ≤ M) ∧
        ∀ a ∈ G, a < z → f a < y := by
  classical
  have top : RootHeld J M y M :=
    ⟨∅,by simp,fun _ P _ => H.below.le.trans_eq P.fixRoof.symm⟩
  obtain ⟨z,⟨yz,zm,held⟩,least⟩ := (@wellFounded_lt Point _ _).has_min
    {t | y ≤ t ∧ t ≤ M ∧ RootHeld J M y t} ⟨M,H.below.le,le_rfl,top⟩
  have lt : y < z := yz.lt_of_ne fun eq => H.root_free gl tests (eq.symm ▸ held)
  refine ⟨z,lt,zm,?_⟩
  intro G low
  obtain ⟨D,dl,test⟩ := held
  let A := insert y (G.filter (· < z))
  have ya : y ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,ya⟩
  let t := A.max' ne
  have yt : y ≤ t := A.le_max' _ ya
  have tz : t < z := by
    have ta : t ∈ A := A.max'_mem ne
    rcases Finset.mem_insert.mp ta with eq|h
    exacts [eq.trans_lt lt,(Finset.mem_filter.mp h).2]
  have no : ¬RootHeld J M y t := fun h => least t ⟨yt,tz.le.trans zm,h⟩ tz
  let V := insert t (D ∪ G)
  have vl : ∀ a ∈ V, a ≤ M := by
    intro a ha
    simp only [V,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|h|h
    exacts [tz.le.trans zm,dl _ h,low _ h]
  unfold RootHeld at no
  push Not at no
  obtain ⟨f,P,fix,drop⟩ := no V vl
  have dv : D ⊆ V := by intro a ha; simp [V,ha]
  have gv : G ⊆ V := by intro a ha; simp [V,ha]
  have tv : t ∈ V := Finset.mem_insert_self _ _
  refine ⟨f,P.pos.sub gv,fix,test f (P.sub dv) fix,(P.sub gv).bound,?_⟩
  intro a ha az
  have small : a ≤ t := A.le_max' _ (by simp [A,ha,az])
  rcases small.eq_or_lt with rfl|h
  exacts [drop,(P.pos.mono _ (gv ha) _ tv h).trans drop]

#print axioms no_interior_root
#print axioms first_held

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## NoTests -/

/-! A failure of local tests before the first globally unguarded point.
The anchor is a proper pin in a width-three row. Thus the row only
requires fixing zero in addition to the anchor. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (flatPin)
open CodexEClosureCut (Quiet Forces Control)
open scoped Ordinal

namespace UnblockedRoot
variable {J L M y K p : Point} {n i : ℕ} {u v : ℕ → Point}
  {F : Finset Point} {f : Point → Point}

/-- The obstruction to a tested movement needs just one forced anchor. -/
theorem BelowTests.fixed (tests : BelowTests J K) (e : E n u v)
    (kv : K ≤ v n) (hi : i < n) (ju : J ≤ u i) (uk : u i < K)
    (force : Forces J J n u v) : u i = v i := by
  classical
  rcases (e.shape.le _ hi.le).eq_or_lt with h|mv
  · exact h
  obtain ⟨D,dl,test⟩ := tests _ ju uk
  obtain ⟨V,vl,up⟩ := force
  let G := insert (u i) (insert (v i) (D ∪ V))
  have sub : D ⊆ G := by intro a h; simp [G,h]
  have inc : V ⊆ G := by intro a h; simp [G,h]
  obtain ⟨g,r⟩ := e.respond G (by
    intro a ha
    have vt := e.shape.right _ _ hi le_rfl
    simp only [G,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|rfl|h|h
    exacts [mv.trans vt,vt,(dl _ h).trans_le kv,vl _ h])
  have x := test g ((posMap_of_response r).sub sub) (up G inc g r)
  have a : u i ∈ G := by simp [G]
  have b : v i ∈ G := by simp [G]
  exact ((x.trans_lt (r.mono _ a _ b mv)).ne (r.pin _ hi.le b).symm).elim

variable (H : UnblockedRoot L M y J)
include H

/-- A row ending above the limit cannot move a proper pin if its
target is below the limit. All tests on its source then fit. -/
theorem fixed_under (jk : J < K) (lim : ∀ a < K, a+1 < K)
    (tests : BelowTests J K) (e : E n u v) (kv : K ≤ v n) (vm : v n ≤ M)
    (hi : i < n) (vk : v i < K) : u i = v i := by
  rcases lt_or_ge (u i) J with l|l
  · exact H.quiet n u v e (jk.le.trans kv) vm i hi l
  exact tests.fixed e kv hi l ((e.shape.le _ hi.le).trans_lt vk)
    (H.quiet.force H.pos e vm hi l ((lim _ vk).trans_le kv))

/-- On a compressed test, one may lower the final image to the limit.
Only same-roof image rows with proper targets strictly below the limit
need the preceding fixed-pin result. -/
theorem lower_held (jk : J < K) (lim : ∀ a < K, a+1 < K)
    (tests : BelowTests J K) (P : PosMap F f) (low : ∀ z ∈ F, z ≤ p)
    (small : ∀ z ∈ F, z < p → f z < K) (high : K ≤ f p) (bd : f p ≤ M) :
    PosMap F (Function.update f p K) := by
  classical
  let g := Function.update f p K
  have eq (z : Point) (h : z < p) : g z = f z := Function.update_of_ne h.ne _ _
  have gp : g p = K := Function.update_self ..
  have ord : ∀ z ∈ F, ∀ w ∈ F, z < w → g z < g w := by
    intro z hz w hw zw
    have zp := zw.trans_le (low _ hw)
    rw [eq z zp]
    rcases (low _ hw).eq_or_lt with h|h
    · rw [h,gp]; exact small _ hz zp
    · rw [eq w h]; exact P.mono _ hz _ hw zw
  refine ⟨ord,?_⟩
  intro k u v e mem
  have h := P.keep k u v e mem
  rcases (low _ (mem _ le_rfl).2).eq_or_lt with top|top
  · have vb (i) (hi : i < k) := (e.shape.right i k hi le_rfl).trans_eq top
    have ub (i) (hi : i < k) := (e.shape.le i hi.le).trans_lt (vb _ hi)
    rcases ((e.shape.le k le_rfl).trans_eq top).eq_or_lt with same|lt
    · have sh := shape_map ord e.shape mem
      refine (E.refl sh.left).congr (fun _ _ => rfl) ?_
      intro i hi
      change g (u i) = g (v i)
      rcases hi.eq_or_lt with rfl|hi
      · rw [top,same]
      · rw [eq _ (ub _ hi),eq _ (vb _ hi)]
        exact H.fixed_under jk lim tests h (by simpa [top] using high) (by simpa [top] using bd)
          hi (small _ (mem i hi.le).2 (vb _ hi))
    · have w := h.weaken (e := f (u k)) (c := K) le_rfl
        (small _ (mem k le_rfl).1 lt).le (by simpa [top] using high)
        (fun i hi => small _ (mem i hi.le).2 (vb _ hi)) (.inr rfl)
      refine w.congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|hi
        · rw [Function.update_self]; exact (eq _ lt).symm
        · rw [Function.update_of_ne hi.ne]; exact (eq _ (ub _ hi)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|hi
        · rw [Function.update_self]; change K = g (v i); rw [top,gp]
        · rw [Function.update_of_ne hi.ne]; exact (eq _ (vb _ hi)).symm
  · have vb (i) (hi : i ≤ k) : v i < p := by
      rcases hi.eq_or_lt with rfl|hi
      exacts [top,(e.shape.right _ _ hi le_rfl).trans top]
    exact h.congr (fun i hi => (eq _ ((e.shape.le _ hi).trans_lt (vb i hi))).symm)
      (fun i hi => (eq _ (vb i hi)).symm)

private noncomputable def anchored (J a : Point) := cons 0 (flatPin J a (a+1))

/-- The first high image supplies an anchored pin at the limit. -/
private theorem held_pin (jk : J < K) (lim : ∀ a < K, a+1 < K)
    (tests : BelowTests J K) (kp : K < p)
    (compress : ∀ G : Finset Point, (∀ a ∈ G, a ≤ p) →
      ∃ f, PosMap G f ∧ f J = J ∧ K ≤ f p ∧ f p ≤ M ∧
        ∀ a ∈ G, a < p → f a < K) :
    E 3 (anchored J K) (anchored J p) := by
  classical
  have pos := H.pos
  have jp := jk.trans kp
  have zk := pos.trans jk
  have zp := pos.trans jp
  have sk := lt_add_one K
  have sp := lt_add_one p
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,fun D low => ?_⟩
  · intro i j ij hj
    interval_cases j <;> interval_cases i <;>
      simp [anchored,flatPin,cons,pos,jk,zk,zk.trans sk,jk.trans sk]
  · intro i j ij hj
    interval_cases j <;> interval_cases i <;>
      simp [anchored,flatPin,cons,pos,jp,zp,zp.trans sp,jp.trans sp]
  · intro i hi
    interval_cases i
    exacts [le_rfl,le_rfl,kp.le,add_le_add_left kp.le _]
  have dl (a) (ha : a ∈ D) : a ≤ p := Order.le_of_lt_add_one (low _ ha)
  let G := insert (0 : Point) D
  have sub := Finset.subset_insert (0 : Point) D
  have gl (a) (ha : a ∈ G) : a ≤ p :=
    (Finset.mem_insert.mp ha).elim (fun h => h.le.trans zero_le) (dl _)
  obtain ⟨f,P,fj,high,bd,sm⟩ := compress G gl
  let g := reset (Function.update f p K)
  have pm : PosMap D g := (reset_pos (H.lower_held jk lim tests P gl sm high bd)
    (Finset.mem_insert_self _ _)).sub sub
  have gp : g p = K := by simp [g,reset,zp.ne']
  have gj : g J = J := by simp [g,reset,pos.ne',Function.update_of_ne jp.ne,fj]
  have g0 : g 0 = 0 := by simp [g,reset]
  refine ⟨g,pm.mono,fun _ _ h => (not_lt_of_ge zero_le h).elim,?_,?_,pm.keep⟩
  · intro i hi ha
    interval_cases i
    exacts [g0,gj,gp,((lt_irrefl _) (low _ ha)).elim]
  intro a ha
  change g a < K+1
  rcases (dl _ ha).eq_or_lt with rfl|lt
  · rw [gp]; exact lt_add_one _
  have ga : g a < K := by
    simp only [g,reset,Function.update_of_ne lt.ne]
    split
    exacts [zk,sm _ (sub ha) lt]
  exact ga.trans sk

/-- If there is room for the next address, transporting the anchored
pin contradicts the test for the new source of that movement. -/
theorem no_held_inner (jk : J < K) (lim : ∀ a < K, a+1 < K)
    (tests : BelowTests J K) (kp : K < p)
    (compress : ∀ G : Finset Point, (∀ a ∈ G, a ≤ p+1) →
      ∃ f, PosMap G f ∧ f J = J ∧ K ≤ f p ∧ (∀ a ∈ G, f a ≤ M) ∧
        ∀ a ∈ G, a < p → f a < K) : False := by
  classical
  have pin := H.held_pin jk lim tests kp (by
    intro G low
    have inc := Finset.subset_insert p G
    obtain ⟨g,P,fix,up,bd,sm⟩ := compress (insert p G) (by
      intro a ha
      rcases Finset.mem_insert.mp ha with eq|h
      exacts [eq.le.trans (lt_add_one _).le,(low _ h).trans (lt_add_one _).le])
    exact ⟨g,P.sub inc,fix,up,bd _ (Finset.mem_insert_self _ _),fun a ha => sm _ (inc ha)⟩)
  let G : Finset Point := {0,J,K,K+1,p,p+1}
  have low : ∀ a ∈ G, a ≤ p+1 := by
    intro a ha
    have sp := (lt_add_one p).le
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [zero_le,(jk.trans kp).le.trans sp,kp.le.trans sp,
      (Order.add_one_le_of_lt kp).trans sp,sp,le_rfl]
  obtain ⟨f,P,fix,up,_,sm⟩ := compress G low
  have row := P.keep 3 _ _ pin (by
    intro i hi
    interval_cases i <;> simp [G,anchored,flatPin,cons])
  have fk := fix.symm.trans_lt (P.mono J (by simp [G]) K (by simp [G]) jk)
  have lt := sm K (by simp [G]) kp
  have top := up.trans_lt (P.mono p (by simp [G]) (p+1) (by simp [G]) (lt_add_one _))
  have force : Forces J J 3 (f ∘ anchored J K) (f ∘ anchored J p) := by
    refine ⟨{J},?_,?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact jk.trans top
    intro D sub g r
    have m : (f ∘ anchored J p) 1 ∈ D := by
      change f J ∈ D
      rw [fix]
      exact sub (by simp)
    have eq : g (f J) = f J := r.pin 1 (by decide) m
    rw [fix] at eq
    exact eq.ge
  have bad : f K = f p := tests.fixed row top.le (i := 2) (by decide) fk.le lt force
  exact lt.not_ge (up.trans_eq bad.symm)

/-- The first globally unguarded point is a limit. -/
theorem succ_below_first (a : Point) (ay : a < y) : a+1 < y := by
  have C : Control a a := ⟨∅,by simp,fun _ _ high => high⟩
  refine (Order.add_one_le_of_lt ay).lt_of_ne ?_
  intro eq
  have g := C.step.guard (H.first _ ay) (eq.trans_lt H.below)
  exact H.bad (eq ▸ g)

/-- A hypothetical gap must lose relative control of some point strictly
before the first global guard fails. -/
theorem no_tests (gl : Guard M L) : ¬ BelowTests J y := by
  intro tests
  have jy : J < y :=
    (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_le (H.interval gl)
  obtain ⟨z,yz,zm,compress⟩ := H.first_held gl tests
  rcases zm.eq_or_lt with rfl|lt
  · obtain ⟨D,d,lo,guard⟩ := H.roof
    obtain ⟨f,P,_,hi,bd,sm⟩ := compress D lo
    have g := guard _ (H.lower_held jy H.succ_below_first tests P lo sm hi (bd _ d))
    rw [Function.update_self] at g
    exact yz.not_ge g
  exact H.no_held_inner jy H.succ_below_first tests yz
    (fun G low => compress G (fun a ha => (low _ ha).trans (Order.add_one_le_of_lt lt)))

#print axioms no_held_inner
#print axioms no_tests

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Drops -/

/-! Simultaneous compression below a tested limit. Once its own image
can drop on every test through a larger open interval, every finite
diagram from that interval can be sent entirely below the limit. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open scoped Ordinal

namespace UnblockedRoot

variable {J L M y D T p : Point}

private def Hits (J D T p : Point) : Prop :=
  ∃ V : Finset Point, (∀ a ∈ V, a < T) ∧ ∀ f, PosMap V f → J ≤ f J → D ≤ f p

/-- No point strictly inside a tested interval can reach its right endpoint. -/
theorem BelowTests.no_cross (tests : BelowTests J D) (jp : J < p) (pd : p < D)
    (r : Reach p D) : False := by
  classical
  obtain ⟨V,vl,test⟩ := tests p jp.le pd
  let A := insert J (insert p V)
  have ja : J ∈ A := by simp [A]
  have pa : p ∈ A := by simp [A]
  have sub : V ⊆ A := by intro z hz; simp [A,hz]
  obtain ⟨f,R⟩ := r.respond A (by
    intro z hz
    simp only [A,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|h
    exacts [jp.trans pd,pd,vl _ h])
  exact (R.bound _ pa).not_ge (test f ((posMap_of_response R).sub sub) (R.fix _ ja jp).ge)

variable (H : UnblockedRoot L M y J)
include H

private theorem no_hits (jd : J < D) (lim : ∀ a < D, a+1 < D)
    (tests : BelowTests J D) (tm : T ≤ M)
    (step : ∀ a < T, a+1 < T)
    (drop : ∀ V : Finset Point, (∀ a ∈ V, a < T) →
      ∃ f, PosMap V f ∧ J ≤ f J ∧ f D < D)
    (dp : D ≤ p) (pt : p < T) : ¬ Hits J D T p := by
  classical
  intro hit
  obtain ⟨z,⟨dz,zt,held⟩,least⟩ := (@wellFounded_lt Point _ _).has_min
    {z | D ≤ z ∧ z < T ∧ Hits J D T z} ⟨p,dp,pt,hit⟩
  obtain ⟨A,al,test⟩ := held
  have lt := dz.lt_of_ne (fun eq => by
    obtain ⟨f,P,up,down⟩ := drop A al
    exact down.not_ge ((test f P up).trans_eq (congrArg f eq.symm)))
  apply H.no_held_inner jd lim tests lt
  intro G low
  let B := insert D (G.filter (· < z))
  have db : D ∈ B := Finset.mem_insert_self _ _
  have ne : B.Nonempty := ⟨_,db⟩
  let t := B.max' ne
  have dt : D ≤ t := B.le_max' _ db
  have tz : t < z := by
    rcases Finset.mem_insert.mp (B.max'_mem ne) with eq|h
    exacts [eq.trans_lt lt,(Finset.mem_filter.mp h).2]
  have no : ¬Hits J D T t := fun h => least t ⟨dt,tz.trans zt,h⟩ tz
  let V := insert J (insert t (insert z (A ∪ G)))
  have jv : J ∈ V := by simp [V]
  have tv : t ∈ V := by simp [V]
  have zv : z ∈ V := by simp [V]
  have sub : A ⊆ V := by intro a ha; simp [V,ha]
  have inc : G ⊆ V := by intro a ha; simp [V,ha]
  have vl : ∀ a ∈ V, a < T := by
    intro a ha
    simp only [V,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|rfl|rfl|h|h
    exacts [jd.trans (lt.trans zt),tz.trans zt,zt,al _ h,(low _ h).trans_lt (step _ zt)]
  unfold Hits at no
  push Not at no
  obtain ⟨f,P,fj,ft⟩ := no V vl
  have up := test f (P.sub sub) fj
  have jm := (P.mono _ jv _ tv (jd.trans_le dt)).trans ft
  have rr (a) (ha : a ∈ V) (ja : J ≤ a) : Reach (f J) (f a) :=
    P.keep 0 _ _ (H.root.lower ja ((vl _ ha).le.trans tm)) (fun _ _ => ⟨jv,ha⟩)
  have eq : f J = J := (fj.eq_of_not_lt fun lt' =>
    tests.no_cross lt' jm ((rr _ zv (jd.trans lt).le).lower jm.le up)).symm
  refine ⟨f,P.sub inc,eq,up,?_,?_⟩
  · intro a ha
    rcases lt_or_ge a J with aj|ja
    · exact ((P.mono _ (inc ha) _ jv aj).trans_eq eq).le.trans H.jm.le
    have h := rr a (inc ha) ja
    rw [eq] at h
    exact le_of_not_gt fun bad => H.stop (h.lower
      (H.jm.le.trans (lt_add_one _).le) (Order.add_one_le_of_lt bad))
  intro a ha az
  have at' : a ≤ t := B.le_max' _ (by simp [B,ha,az])
  rcases at'.eq_or_lt with rfl|h
  exacts [ft,(P.mono _ (inc ha) _ tv h).trans ft]

/-- The argument needs only that the larger test interval has no last point. -/
theorem drops_to_limit (jd : J < D) (lim : ∀ a < D, a+1 < D)
    (tests : BelowTests J D) (dt : D < T) (tm : T ≤ M)
    (step : ∀ a < T, a+1 < T)
    (drop : ∀ V : Finset Point, (∀ a ∈ V, a < T) →
      ∃ f, PosMap V f ∧ J ≤ f J ∧ f D < D)
    (V : Finset Point) (low : ∀ a ∈ V, a < T) :
    ∃ f, PosMap V f ∧ J ≤ f J ∧ ∀ a ∈ V, f a < D := by
  classical
  let A := insert D V
  have da : D ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,da⟩
  have sub : V ⊆ A := Finset.subset_insert _ _
  have al : ∀ a ∈ A, a < T := fun a ha =>
    (Finset.mem_insert.mp ha).elim (fun h => h.trans_lt dt) (low a)
  have no := H.no_hits jd lim tests tm step drop (A.le_max' _ da) (al _ (A.max'_mem ne))
  unfold Hits at no
  push Not at no
  obtain ⟨f,P,up,lt⟩ := no A al
  refine ⟨f,P.sub sub,up,?_⟩
  intro a ha
  rcases (A.le_max' _ (sub ha)).eq_or_lt with eq|h
  exacts [(congrArg f eq).trans_lt lt,(P.mono _ (sub ha) _ (A.max'_mem ne) h).trans lt]

theorem drops_below (jd : J < D) (dy : D < y)
    (lim : ∀ a < D, a+1 < D) (tests : BelowTests J D)
    (drop : ∀ V : Finset Point, (∀ a ∈ V, a < D+ω) →
      ∃ f, PosMap V f ∧ J ≤ f J ∧ f D < D) :
    ∀ V : Finset Point, (∀ a ∈ V, a < D+ω) →
      ∃ f, PosMap V f ∧ J ≤ f J ∧ ∀ a ∈ V, f a < D := by
  have top : D+ω ≤ y := by
    by_contra! lt
    have e := Ordinal.add_sub_cancel_of_le dy.le
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((add_lt_add_iff_left D).mp (e.trans_lt lt))
    have small (i : ℕ) : D + (i : Point) < y := by
      induction i with
      | zero => simpa using dy
      | succ i ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact H.first_limit _ ih
    rw [hn] at e
    exact (small n).ne e
  exact H.drops_to_limit jd lim tests (lt_add_of_pos_right _ omega0_pos)
    (top.trans H.below.le) (fun _ => CodexEClosureCut.succ_below) drop

#print axioms drops_to_limit
#print axioms drops_below

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## DropTest -/

namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

namespace UnblockedRoot
variable {Y D : Point} (H : UnblockedRoot L M Y J)

theorem finite_advance (tests : BelowTests J D)
    (base : ∃ V : Finset Point, (∀ x ∈ V, x < D+ω) ∧
      ∀ f, PosMap V f → J ≤ f J → D ≤ f D) : BelowTests J (D+ω) := by
  classical
  have high := lt_add_of_pos_right D omega0_pos
  have finite (n : ℕ) : ∃ V : Finset Point, (∀ x ∈ V, x < D+ω) ∧
      ∀ f, PosMap V f → J ≤ f J → D+(n:Point) ≤ f (D+(n:Point)) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      let a := D+(n:Point)
      have low : a < D+ω := add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
      obtain ⟨V,vl,guard⟩ := ih
      let W := insert a (insert (a+1) V)
      have sub : V ⊆ W := by intro t ht; simp [W,ht]
      refine ⟨W,?_,fun f P fj => ?_⟩
      · intro t ht
        simp only [W,Finset.mem_insert] at ht
        rcases ht with rfl|rfl|ht
        exacts [low,CodexEClosureCut.succ_below low,vl _ ht]
      exact Order.add_one_le_of_lt ((guard f (P.sub sub) fj).trans_lt
        (P.mono a (by simp [W]) (a+1) (by simp [W]) (lt_add_one _)))
  intro t jt tl
  rcases lt_or_ge t D with td|td
  · obtain ⟨V,vl,c⟩ := tests _ jt td
    exact ⟨V,fun a ha => (vl _ ha).trans high,c⟩
  have e := Ordinal.add_sub_cancel_of_le td
  obtain ⟨i,hi⟩ := Ordinal.lt_omega0.mp ((add_lt_add_iff_left D).mp (e.trans_lt tl))
  rw [hi] at e
  exact e ▸ finite i

include H

theorem plus_omega (dy : D < Y) : D+ω ≤ Y := by
  have c : CodexEClosureCut.Control D D := ⟨∅,by simp,fun _ _ h => h⟩
  exact le_of_not_gt fun lt => H.bad ((c.extend Y dy.le lt).guard (H.first _ dy) H.below)

theorem ceiling_drop (dy : D < Y) (tests : BelowTests J D)
    (last : ∀ t, D < t → t ≤ Y → ¬BelowTests J t)
    (V : Finset Point) (low : ∀ a ∈ V, a < D+ω) :
    ∃ f, PosMap V f ∧ J ≤ f J ∧ f D < D := by
  by_contra! bad
  exact last _ (lt_add_of_pos_right _ omega0_pos) (H.plus_omega dy)
    (finite_advance tests ⟨V,low,bad⟩)

theorem cut_reach (jd : J < D) (dy : D < Y)
    (lim : ∀ a < D, a+1 < D) (tests : BelowTests J D) :
    Reach D (D+1) := by
  apply DotEAdjacentSplice.reach_succ_of_same_roof_flat (H.pos.trans jd)
    (fun t h => ⟨t+1,lt_add_one _,lim t h⟩)
  intro n u v e _ top i hi
  exact H.fixed_under jd lim tests e top.ge (top.le.trans (dy.trans H.below).le)
    hi ((e.shape.right i n hi le_rfl).trans_eq top)

#print axioms ceiling_drop
#print axioms cut_reach
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Force -/

/-! Carrying forced lower bounds across a tested limit. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Forces)
open scoped Ordinal

namespace UnblockedRoot
variable {J L M y D : Point} {n : ℕ} {u v : ℕ → Point}
  (H : UnblockedRoot L M y J)
include H

/-- If a response is forced above both J at J and D at some p, then
it is forced above D at D. A first later forced image would produce
the forbidden anchored pin. -/
theorem force_cut_of (jd : J < D) (lim : ∀ a < D, a+1 < D)
    (tests : BelowTests J D) (e : E n u v) (vm : v n ≤ M)
    (forced : Forces J J n u v) {p : Point} (dp : D ≤ p) (gap : p+1 < v n)
    (hit : Forces D p n u v) : Forces D D n u v := by
  classical
  obtain ⟨z,⟨dz,zp,held⟩,least⟩ := (@wellFounded_lt Point _ _).has_min
    {z | D ≤ z ∧ z ≤ p ∧ Forces D z n u v} ⟨p,dp,le_rfl,hit⟩
  rcases dz.eq_or_lt with eq|dz
  · exact eq.symm ▸ held
  exfalso
  apply H.no_held_inner jd lim tests dz
  intro G low
  obtain ⟨A,al,test⟩ := held
  obtain ⟨B,bl,high⟩ := forced
  let W := insert D (G.filter (· < z))
  have dw : D ∈ W := Finset.mem_insert_self _ _
  have ne : W.Nonempty := ⟨_,dw⟩
  let t := W.max' ne
  have dt : D ≤ t := W.le_max' _ dw
  have tz : t < z := by
    rcases Finset.mem_insert.mp (W.max'_mem ne) with eq|h
    exacts [eq.trans_lt dz,(Finset.mem_filter.mp h).2]
  have no : ¬Forces D t n u v :=
    fun h => least t ⟨dt,tz.le.trans zp,h⟩ tz
  have zv := (add_le_add_left zp (1 : Point)).trans_lt gap
  have small := (lt_add_one z).trans zv
  let V := insert J (insert t (insert z (A ∪ B ∪ G)))
  have vl : ∀ a ∈ V, a < v n := by
    intro a ha
    simp only [V,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|rfl|rfl|(h|h)|h
    exacts [jd.trans (dz.trans small),tz.trans small,small,al _ h,bl _ h,(low _ h).trans_lt zv]
  unfold Forces at no
  push Not at no
  obtain ⟨F,sub,f,r,ft⟩ := no V vl
  have jf : J ∈ F := sub (by simp [V])
  have tf : t ∈ F := sub (by simp [V])
  have zf : z ∈ F := sub (by simp [V])
  have inc : G ⊆ F := by intro a ha; exact sub (by simp [V,ha])
  have fj := high F (by intro a ha; exact sub (by simp [V,ha])) f r
  have up := test F (by intro a ha; exact sub (by simp [V,ha])) f r
  have jm := (r.mono _ jf _ tf (jd.trans_le dt)).trans ft
  have rz : Reach (f J) (f z) := r.keep 0 _ _
    (H.root.lower (jd.trans dz).le (small.le.trans vm)) (fun _ _ => ⟨jf,zf⟩)
  have eq : f J = J := (fj.eq_of_not_lt fun a =>
    tests.no_cross a jm (rz.lower jm.le up)).symm
  refine ⟨f,(posMap_of_response r).sub inc,eq,up,
    fun a ha => (r.bound _ (inc ha)).le.trans ((e.shape.le _ le_rfl).trans vm),?_⟩
  intro a ha az
  have at' : a ≤ t := W.le_max' _ (by simp [W,ha,az])
  rcases at'.eq_or_lt with rfl|h
  exacts [ft,(r.mono _ (inc ha) _ tf h).trans ft]

/-- A proper pair in the upper interval, with space after its target,
forces the tested cut in every sufficiently large response. -/
theorem force_cut (jd : J < D) (lim : ∀ a < D, a+1 < D)
    (tests : BelowTests J D) (e : E n u v) (vm : v n ≤ M)
    {i : ℕ} (hi : i < n) (di : D ≤ u i) (gap : v i+1 < v n) :
    Forces D D n u v := by
  have forced := H.quiet.force H.pos e vm hi (jd.le.trans di) gap
  exact H.force_cut_of jd lim tests e vm forced (di.trans (e.shape.le i hi.le)) gap
    ⟨{v i},by simp [e.shape.right _ _ hi le_rfl],
      fun _ sub _ r => di.trans_eq (r.pin i hi.le (sub (by simp))).symm⟩

#print axioms force_cut_of
#print axioms force_cut

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Step -/

namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Control Under succ_below)
open DotEAdjacentSplice (reach_succ_of_same_roof_flat)
namespace UnblockedRoot
variable {Y D t : Point} (H : UnblockedRoot L M Y J)
variable (jd : J < D) (lim : ∀ a < D, a+1 < D) (tests : BelowTests J D)
include H jd lim tests

theorem fixed_again (dt : D ≤ t) (tm : t ≤ M) (step : ∀ a < t, a+1 < t)
    (ctrl : Under D M t)
    {n : ℕ} {u v : ℕ → Point} (e : E n u v) (tv : t ≤ v n) (vm : v n ≤ M)
    {i : ℕ} (hi : i < n) (vt : v i < t) : u i = v i := by
  rcases lt_or_ge (u i) J with l|ju
  · exact H.quiet _ _ _ e (jd.le.trans (dt.trans tv)) vm _ hi l
  have gap := (step _ vt).trans_le tv
  rcases lt_or_ge (u i) D with ud|du
  · exact tests.fixed e (dt.trans tv) hi ju ud (H.quiet.force H.pos e vm hi ju gap)
  have ut := (e.shape.le _ hi.le).trans_lt vt
  exact Control.fixed e hi (H.force_cut jd lim tests e vm hi du gap)
    (ctrl _ du ut (ut.trans_le tm))

theorem repeat_at_limit (dt : D ≤ t) (tm : t ≤ M) (step : ∀ a < t, a+1 < t)
    (ctrl : Under D M t) : Reach t (t+1) := by
  apply reach_succ_of_same_roof_flat ((H.pos.trans jd).trans_le dt)
    (fun z h => ⟨z+1,lt_add_one _,step z h⟩)
  intro n u v e _ top i hi
  exact H.fixed_again jd lim tests dt tm step ctrl e top.ge (top.le.trans tm)
    hi ((e.shape.right i n hi le_rfl).trans_eq top)

theorem blocks_from (n : ℕ) :
    Under D M (D+ω*(n:Point)) ∧ (D+ω*(n:Point) < M → Control D (D+ω*(n:Point))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨fun _ h h' _ => (h'.not_ge h).elim,fun _ =>
      ⟨∅,by simp,fun _ _ k => k⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    let a := D+ω*(n:Point)
    have ab : a < a+ω := lt_add_of_pos_right _ omega0_pos
    have U : Under D M (a+ω) := by
      intro t kt tb tm
      rcases lt_or_ge t a with h|h
      · exact ih.1 t kt h tm
      exact (ih.2 (h.trans_lt tm)).extend _ h tb
    refine ⟨U,fun h => (ih.2 (ab.trans h)).next ?_⟩
    exact H.repeat_at_limit jd lim tests (le_self_add.trans ab.le) h.le (fun _ => succ_below) U

theorem square_from : Under D M (D+ω*ω) := by
  intro t kt tb tm
  have e := Ordinal.add_sub_cancel_of_le kt
  have gap := (add_lt_add_iff_left D).mp (e.trans_lt tb)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : t-D < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod (t-D) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  exact (H.blocks_from jd lim tests (n+1)).1 t kt (e.symm.trans_lt (add_lt_add_right lt D)) tm

theorem past_ceiling (dy : D < Y) : D+ω*ω ≤ Y :=
  le_of_not_gt fun bad => H.bad
    ((H.square_from jd lim tests Y dy.le bad H.below).guard (H.first _ dy) H.below)

theorem next_tests (dy : D < Y) : BelowTests D (D+ω*ω) := by
  intro p dp ps
  obtain ⟨V,vl,test⟩ := H.square_from jd lim tests p dp ps
    (ps.trans_le ((H.past_ceiling jd lim tests dy).trans H.below.le))
  exact ⟨V,fun z hz => (vl _ hz).trans_lt (succ_below_square ps),test⟩

#print axioms past_ceiling
#print axioms next_tests
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## FixD -/

/-!
# The first forced image with an anchor fixed

A finite test fixes D whenever a positive map raises or preserves D and
lowers y. Since D is guarded, y can therefore be lowered while fixing D.
The first point forced above y under this constraint lies strictly beyond y.
-/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (BoundedPos unguarded_bounded)

namespace UnblockedRoot
variable {L M y J D : Point} (H : UnblockedRoot L M y J)

private def AnchorHeld (D M y z : Point) : Prop :=
  ∃ A : Finset Point, (∀ a ∈ A, a ≤ M) ∧
    ∀ f, BoundedPos M A f → f D = D → y ≤ f z

include H

private theorem anchor_free (gl : Guard M L) (jd : J < D) (dy : D < y)
    (pin : ∃ V : Finset Point, (∀ a ∈ V, a ≤ M) ∧
      ∀ f, PosMap V f → D ≤ f D → f y < y → f D = D) : ¬AnchorHeld D M y y := by
  classical
  rintro ⟨A,al,test⟩
  obtain ⟨V,vl,fix⟩ := pin
  obtain ⟨W,_,wl,guard⟩ := H.first D dy
  let F := A ∪ (V ∪ W)
  have low : ∀ a ∈ F, a ≤ M := by
    intro a ha
    simp only [F,Finset.mem_union] at ha
    rcases ha with h|h|h
    exacts [al _ h,vl _ h,wl _ h]
  have af : A ⊆ F := Finset.subset_union_left
  have vf : V ⊆ F := by intro z hz; simp [F,hz]
  have wf : W ⊆ F := by intro z hz; simp [F,hz]
  obtain ⟨f,P,drop⟩ := unguarded_bounded H.base.toTop H.end_reach gl H.roof
    (H.lower.trans_lt (jd.trans dy)) H.below H.bad low
  have eq := fix f (P.pos.sub vf) (guard f (P.pos.sub wf)) drop
  exact drop.not_ge (test f (P.sub af) eq)

/-- The first address forced above y can be held there while compressing
all tested predecessors below y and fixing the prescribed anchor D. -/
theorem anchor_held (gl : Guard M L) (jd : J < D) (dy : D < y)
    (pin : ∃ V : Finset Point, (∀ a ∈ V, a ≤ M) ∧
      ∀ f, PosMap V f → D ≤ f D → f y < y → f D = D) :
    ∃ z, y < z ∧ z ≤ M ∧ ∀ G : Finset Point, (∀ a ∈ G, a ≤ M) →
      ∃ f, PosMap G f ∧ f D = D ∧ y ≤ f z ∧ (∀ a ∈ G, f a ≤ M) ∧
        ∀ a ∈ G, a < z → f a < y := by
  classical
  have top : AnchorHeld D M y M :=
    ⟨∅,by simp,fun _ P _ => H.below.le.trans_eq P.fixRoof.symm⟩
  obtain ⟨z,⟨yz,zm,held⟩,least⟩ := (@wellFounded_lt Point _ _).has_min
    {t | y ≤ t ∧ t ≤ M ∧ AnchorHeld D M y t} ⟨M,H.below.le,le_rfl,top⟩
  have lt : y < z := yz.lt_of_ne fun eq => H.anchor_free gl jd dy pin (eq.symm ▸ held)
  refine ⟨z,lt,zm,?_⟩
  intro G low
  obtain ⟨W,wl,test⟩ := held
  let A := insert y (G.filter (· < z))
  have ya : y ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,ya⟩
  let t := A.max' ne
  have yt : y ≤ t := A.le_max' _ ya
  have tz : t < z := by
    have ta : t ∈ A := A.max'_mem ne
    rcases Finset.mem_insert.mp ta with eq|h
    exacts [eq.trans_lt lt,(Finset.mem_filter.mp h).2]
  have no : ¬AnchorHeld D M y t := fun h => least t ⟨yt,tz.le.trans zm,h⟩ tz
  let V := insert t (W ∪ G)
  have vl : ∀ a ∈ V, a ≤ M := by
    intro a ha
    simp only [V,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|h|h
    exacts [tz.le.trans zm,wl _ h,low _ h]
  unfold AnchorHeld at no
  push Not at no
  obtain ⟨f,P,fix,drop⟩ := no V vl
  have wv : W ⊆ V := by intro a ha; simp [V,ha]
  have gv : G ⊆ V := by intro a ha; simp [V,ha]
  have tv : t ∈ V := Finset.mem_insert_self _ _
  refine ⟨f,P.pos.sub gv,fix,test f (P.sub wv) fix,(P.sub gv).bound,?_⟩
  intro a ha az
  have small : a ≤ t := A.le_max' _ (by simp [A,ha,az])
  rcases small.eq_or_lt with rfl|h
  exacts [drop,(P.pos.mono _ (gv ha) _ tv h).trans drop]

#print axioms anchor_held
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Anchor -/

/-! An anchor for the width-three obstruction need only be fixed by
the compressed maps. The fixed-target hypothesis controls rows at
the upper cut independently of how the anchor was chosen. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (flatPin)
open CodexEClosureCut (Forces)
open scoped Ordinal

namespace UnblockedRoot
namespace AnchorProof
variable {J M K p : Point} {F : Finset Point} {f : Point → Point}

/-- On a compressed test, one may lower the final image to the limit.
Only same-roof image rows with proper targets strictly below the limit
need the preceding fixed-pin result. -/
theorem lower_held (fixed : ∀ (n : ℕ) (u v : ℕ → Point), E n u v → K ≤ v n → v n ≤ M →
      ∀ i < n, v i < K → u i = v i) (P : PosMap F f) (low : ∀ z ∈ F, z ≤ p)
    (small : ∀ z ∈ F, z < p → f z < K) (high : K ≤ f p) (bd : f p ≤ M) :
    PosMap F (Function.update f p K) := by
  classical
  let g := Function.update f p K
  have eq (z : Point) (h : z < p) : g z = f z := Function.update_of_ne h.ne _ _
  have gp : g p = K := Function.update_self ..
  have ord : ∀ z ∈ F, ∀ w ∈ F, z < w → g z < g w := by
    intro z hz w hw zw
    have zp := zw.trans_le (low _ hw)
    rw [eq z zp]
    rcases (low _ hw).eq_or_lt with h|h
    · rw [h,gp]; exact small _ hz zp
    · rw [eq w h]; exact P.mono _ hz _ hw zw
  refine ⟨ord,?_⟩
  intro k u v e mem
  have h := P.keep k u v e mem
  rcases (low _ (mem _ le_rfl).2).eq_or_lt with top|top
  · have vb (i) (hi : i < k) := (e.shape.right i k hi le_rfl).trans_eq top
    have ub (i) (hi : i < k) := (e.shape.le i hi.le).trans_lt (vb _ hi)
    rcases ((e.shape.le k le_rfl).trans_eq top).eq_or_lt with same|lt
    · have sh := shape_map ord e.shape mem
      refine (E.refl sh.left).congr (fun _ _ => rfl) ?_
      intro i hi
      change g (u i) = g (v i)
      rcases hi.eq_or_lt with rfl|hi
      · rw [top,same]
      · rw [eq _ (ub _ hi),eq _ (vb _ hi)]
        exact fixed _ _ _ h (by simpa [top] using high) (by simpa [top] using bd)
          i hi (small _ (mem i hi.le).2 (vb _ hi))
    · have w := h.weaken (e := f (u k)) (c := K) le_rfl
        (small _ (mem k le_rfl).1 lt).le (by simpa [top] using high)
        (fun i hi => small _ (mem i hi.le).2 (vb _ hi)) (.inr rfl)
      refine w.congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|hi
        · rw [Function.update_self]; exact (eq _ lt).symm
        · rw [Function.update_of_ne hi.ne]; exact (eq _ (ub _ hi)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|hi
        · rw [Function.update_self]; change K = g (v i); rw [top,gp]
        · rw [Function.update_of_ne hi.ne]; exact (eq _ (vb _ hi)).symm
  · have vb (i) (hi : i ≤ k) : v i < p := by
      rcases hi.eq_or_lt with rfl|hi
      exacts [top,(e.shape.right _ _ hi le_rfl).trans top]
    exact h.congr (fun i hi => (eq _ ((e.shape.le _ hi).trans_lt (vb i hi))).symm)
      (fun i hi => (eq _ (vb i hi)).symm)

private noncomputable def anchored (J a : Point) := cons 0 (flatPin J a (a+1))

/-- The first high image supplies an anchored pin at the limit. -/
private theorem held_pin (jk : J < K) (pos : 0 < J)
    (fixed : ∀ (n : ℕ) (u v : ℕ → Point), E n u v → K ≤ v n → v n ≤ M →
      ∀ i < n, v i < K → u i = v i) (kp : K < p)
    (compress : ∀ G : Finset Point, (∀ a ∈ G, a ≤ p) →
      ∃ f, PosMap G f ∧ f J = J ∧ K ≤ f p ∧ f p ≤ M ∧
        ∀ a ∈ G, a < p → f a < K) :
    E 3 (anchored J K) (anchored J p) := by
  classical
  have jp := jk.trans kp
  have zk := pos.trans jk
  have zp := pos.trans jp
  have sk := lt_add_one K
  have sp := lt_add_one p
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,fun D low => ?_⟩
  · intro i j ij hj
    interval_cases j <;> interval_cases i <;>
      simp [anchored,flatPin,cons,pos,jk,zk,zk.trans sk,jk.trans sk]
  · intro i j ij hj
    interval_cases j <;> interval_cases i <;>
      simp [anchored,flatPin,cons,pos,jp,zp,zp.trans sp,jp.trans sp]
  · intro i hi
    interval_cases i
    exacts [le_rfl,le_rfl,kp.le,add_le_add_left kp.le _]
  have dl (a) (ha : a ∈ D) : a ≤ p := Order.le_of_lt_add_one (low _ ha)
  let G := insert (0 : Point) D
  have sub := Finset.subset_insert (0 : Point) D
  have gl (a) (ha : a ∈ G) : a ≤ p :=
    (Finset.mem_insert.mp ha).elim (fun h => h.le.trans zero_le) (dl _)
  obtain ⟨f,P,fj,high,bd,sm⟩ := compress G gl
  let g := reset (Function.update f p K)
  have pm : PosMap D g := (reset_pos (lower_held fixed P gl sm high bd)
    (Finset.mem_insert_self _ _)).sub sub
  have gp : g p = K := by simp [g,reset,zp.ne']
  have gj : g J = J := by simp [g,reset,pos.ne',Function.update_of_ne jp.ne,fj]
  have g0 : g 0 = 0 := by simp [g,reset]
  refine ⟨g,pm.mono,fun _ _ h => (not_lt_of_ge zero_le h).elim,?_,?_,pm.keep⟩
  · intro i hi ha
    interval_cases i
    exacts [g0,gj,gp,((lt_irrefl _) (low _ ha)).elim]
  intro a ha
  change g a < K+1
  rcases (dl _ ha).eq_or_lt with rfl|lt
  · rw [gp]; exact lt_add_one _
  have ga : g a < K := by
    simp only [g,reset,Function.update_of_ne lt.ne]
    split
    exacts [zk,sm _ (sub ha) lt]
  exact ga.trans sk

/-- If there is room for the next address, transporting the anchored
pin contradicts the test for the new source of that movement. -/
theorem no_held_inner (jk : J < K) (pos : 0 < J)
    (fixed : ∀ (n : ℕ) (u v : ℕ → Point), E n u v → K ≤ v n → v n ≤ M →
      ∀ i < n, v i < K → u i = v i)
    (tests : BelowTests J K) (kp : K < p)
    (compress : ∀ G : Finset Point, (∀ a ∈ G, a ≤ p+1) →
      ∃ f, PosMap G f ∧ f J = J ∧ K ≤ f p ∧ (∀ a ∈ G, f a ≤ M) ∧
        ∀ a ∈ G, a < p → f a < K) : False := by
  classical
  have pin := held_pin jk pos fixed kp (by
    intro G low
    have inc := Finset.subset_insert p G
    obtain ⟨g,P,fix,up,bd,sm⟩ := compress (insert p G) (by
      intro a ha
      rcases Finset.mem_insert.mp ha with eq|h
      exacts [eq.le.trans (lt_add_one _).le,(low _ h).trans (lt_add_one _).le])
    exact ⟨g,P.sub inc,fix,up,bd _ (Finset.mem_insert_self _ _),fun a ha => sm _ (inc ha)⟩)
  let G : Finset Point := {0,J,K,K+1,p,p+1}
  have low : ∀ a ∈ G, a ≤ p+1 := by
    intro a ha
    have sp := (lt_add_one p).le
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [zero_le,(jk.trans kp).le.trans sp,kp.le.trans sp,
      (Order.add_one_le_of_lt kp).trans sp,sp,le_rfl]
  obtain ⟨f,P,fix,up,_,sm⟩ := compress G low
  have row := P.keep 3 _ _ pin (by
    intro i hi
    interval_cases i <;> simp [G,anchored,flatPin,cons])
  have fk := fix.symm.trans_lt (P.mono J (by simp [G]) K (by simp [G]) jk)
  have lt := sm K (by simp [G]) kp
  have top := up.trans_lt (P.mono p (by simp [G]) (p+1) (by simp [G]) (lt_add_one _))
  have force : Forces J J 3 (f ∘ anchored J K) (f ∘ anchored J p) := by
    refine ⟨{J},?_,?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact jk.trans top
    intro D sub g r
    have m : (f ∘ anchored J p) 1 ∈ D := by
      change f J ∈ D
      rw [fix]
      exact sub (by simp)
    have eq : g (f J) = f J := r.pin 1 (by decide) m
    rw [fix] at eq
    exact eq.ge
  have bad : f K = f p := tests.fixed row top.le (i := 2) (by decide) fk.le lt force
  exact lt.not_ge (up.trans_eq bad.symm)

end AnchorProof

variable {J L M y : Point} (H : UnblockedRoot L M y J)
include H

/-- A tested anchor and compression above y are incompatible whenever
the proper pairs targeting points below y remain fixed. -/
theorem no_anchor {D : Point} (dy : D < y) (dp : 0 < D)
    (tests : BelowTests D y)
    (fixed : ∀ (n : ℕ) (u v : ℕ → Point), E n u v → y ≤ v n → v n ≤ M →
      ∀ i < n, v i < y → u i = v i)
    (compression : ∃ z, y < z ∧ z ≤ M ∧ ∀ G : Finset Point, (∀ a ∈ G, a ≤ M) →
      ∃ f, PosMap G f ∧ f D = D ∧ y ≤ f z ∧ (∀ a ∈ G, f a ≤ M) ∧
        ∀ a ∈ G, a < z → f a < y) : False := by
  obtain ⟨z,yz,zm,compress⟩ := compression
  rcases zm.eq_or_lt with rfl|lt
  · obtain ⟨V,m,low,guard⟩ := H.roof
    obtain ⟨f,P,_,hi,bd,sm⟩ := compress V low
    have g := guard _ (AnchorProof.lower_held fixed P low sm hi (bd _ m))
    rw [Function.update_self] at g
    exact yz.not_ge g
  exact AnchorProof.no_held_inner dy dp fixed tests yz
    (fun G low => compress G (fun a ha => (low _ ha).trans (Order.add_one_le_of_lt lt)))

#print axioms no_anchor
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Boundary -/

/-! At the new cut, a two-step reach excludes equality in the next square bound. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

namespace UnblockedRoot
variable {Y D K : Point} (H : UnblockedRoot L M Y J) (gl : Guard M L)
include H

theorem boundary (jd : J < D) (lim : ∀ a < D, a+1 < D) (tests : BelowTests J D)
    (dy : D < Y) (r : Reach D (D+1+1)) (g : Guard M L) :
    D+ω*ω < Y := by
  classical
  refine (H.past_ceiling jd lim tests dy).lt_of_ne fun eq => ?_
  have next' : BelowTests D Y := eq ▸ H.next_tests jd lim tests dy
  have ctrl : CodexEClosureCut.Under D M Y := eq ▸ H.square_from jd lim tests
  refine H.no_anchor dy (H.pos.trans jd) next' (fun n u v e tv vm i hi vt =>
    H.fixed_again jd lim tests dy.le H.below.le H.first_limit ctrl e tv vm hi vt) ?_
  apply H.anchor_held g jd dy
  let V : Finset Point := {D,D+1,D+1+1,Y}
  have t := lt_add_one D
  have s := lt_add_one (D+1)
  have step := H.first_limit _ dy
  have two := H.first_limit _ step
  refine ⟨V,?_,fun f P up drop => ?_⟩
  · intro a ha
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    exacts [(dy.trans H.below).le,(step.trans H.below).le,(two.trans H.below).le,H.below.le]
  have h : D ∈ V := by simp [V]
  have one : D+1 ∈ V := by simp [V]
  have high : D+1+1 ∈ V := by simp [V]
  have low := (P.mono D h Y (by simp [V]) dy).trans drop
  have gap := (Order.add_one_le_of_lt (P.mono _ h _ one t)).trans_lt (P.mono _ one _ high s)
  have im : Reach (f D) (f (D+1+1)) := P.keep 0 _ _ r (fun _ _ => ⟨h,high⟩)
  exact (up.eq_of_not_lt fun lt => gap.not_ge
    (controlled_short (ctrl _ lt.le low (low.trans H.below)) lt im)).symm

theorem ceiling_separation
    (jk : J < K) (lim : ∀ a < K, a+1 < K) (testK : BelowTests J K)
    (kd : K < D) (dy : D < Y) (tests : BelowTests J D)
    (last : ∀ t, D < t → t ≤ Y → ¬BelowTests J t) :
    K+ω*ω ≤ D := by
  classical
  by_contra! lt
  obtain ⟨A,lo,earlier⟩ := tests K jk.le kd
  obtain ⟨V,vl,newer⟩ := H.square_from jk lim testK D kd.le lt (dy.trans H.below)
  have top := lt_add_of_pos_right D omega0_pos
  obtain ⟨f,P,fj,down⟩ := H.ceiling_drop dy tests last (A ∪ V) (by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (fun h => (lo _ h).trans top)
      (fun h => (vl _ h).trans_lt (CodexEClosureCut.succ_below top)))
  exact down.not_ge (newer f (P.sub Finset.subset_union_right)
    (earlier f (P.sub Finset.subset_union_left) fj))

include gl
theorem cubic_double : Reach (J+ω*ω*ω) (J+ω*ω*ω+1+1) := by
  have pos := mul_pos omega0_pos omega0_pos
  have step : J < J+ω*ω*ω := lt_add_of_pos_right _ (mul_pos pos omega0_pos)
  obtain ⟨cy,prior⟩ := H.cubic gl
  apply H.iterate step (cy.trans_lt H.below) prior
  intro a ja ac
  have eq := Ordinal.add_sub_cancel_of_le ja
  obtain ⟨n,hn⟩ := mul_small pos ((add_lt_add_iff_left J).mp (eq.trans_lt ac))
  let t := J+ω*ω*(n:Point)+ω*ω
  have at' : a < t := (eq.symm.trans_lt (add_lt_add_right hn J)).trans
    (lt_add_of_pos_right _ pos)
  have tc : t < J+ω*ω*ω := by
    have s := add_lt_add_right ((Ordinal.isNormal_mul_right pos).strictMono
      (Ordinal.natCast_lt_omega0 (n+1))) J
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc] at s
    exact s
  exact ⟨t,at',tc,Ordinal.isSuccLimit_add _
    (Ordinal.isSuccLimit_mul_right omega0_pos isSuccLimit_omega0)⟩

theorem beyond_cube : J+ω*ω*ω+ω*ω+ω ≤ Y := by
  obtain ⟨D,cd,dy,tests,last,lim⟩ := H.ceiling gl (H.no_tests gl)
  have jc : J < J+ω*ω*ω := lt_add_of_pos_right _ (mul_pos (mul_pos omega0_pos omega0_pos) omega0_pos)
  apply H.plus_omega
  rcases cd.eq_or_lt with eq|lt
  · subst D
    exact H.boundary jc lim tests dy (H.cubic_double gl) gl
  have step : IsSuccLimit (J+ω*ω*ω) := Ordinal.isSuccLimit_add _
    (Ordinal.isSuccLimit_mul_right (mul_pos omega0_pos omega0_pos) isSuccLimit_omega0)
  exact (H.ceiling_separation jc
    (fun _ h => by simpa only [Order.succ_eq_add_one] using step.succ_lt h)
    (H.cubic_tests gl) lt dy tests last).trans_lt dy

#print axioms boundary
#print axioms ceiling_separation
#print axioms cubic_double
#print axioms beyond_cube
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Pattern -/

/-! The two possible positions of the next unit pin.
The first position is equivalent to the finite-copy property and
forces an earlier linked pair. The second position is its complement. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

namespace UnblockedRoot
variable {Y z t : Point} (H : UnblockedRoot L M Y J) (gl : Guard M L)
include H

theorem not_consecutive (jt : J < t) (pin : UnitPin J t) :
    ¬UnitPin J (t+1) := by
  classical
  intro second
  let F : Finset Point := {J,J+1,t,t+1}
  have a := lt_add_one t
  have b := lt_add_one (t+1)
  have lo : ∀ x ∈ F, x < t+1+1 := by
    intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [jt.trans (a.trans b),(Order.add_one_le_of_lt jt).trans_lt (a.trans b),a.trans b,b]
  obtain ⟨f,R⟩ := second.respond F lo
  have j : J ∈ F := by simp [F]
  have k : J+1 ∈ F := by simp [F]
  have h : t ∈ F := by simp [F]
  have u : t+1 ∈ F := by simp [F]
  have eq : f (t+1) = J := R.pin 0 (by decide) u
  have low := (R.mono _ j _ u (jt.trans a)).trans_eq eq
  have image := R.keep 1 _ _ pin (by
    intro i hi
    interval_cases i
    exacts [⟨j,h⟩,⟨k,u⟩])
  have ne : f J ≠ f t := (R.mono _ j _ h jt).ne
  exact ne (H.quiet 1 _ _ image eq.ge (eq.le.trans H.jm.le) 0 (by decide) low)

include gl

theorem pin_alternatives (cof : Cofinal J M) (hz : z = J+ω*ω) :
    (CopyToRoot J z ∧ UnitPin J (z+1+1) ∧ ¬UnitPin J (z+1+1+1) ∧
       ∃ p < J, Reach p M ∧ LinkedAt p) ∨
    (¬CopyToRoot J z ∧ ¬UnitPin J (z+1+1) ∧ UnitPin J (z+1+1+1)) := by
  classical
  have jz : J < z := (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_eq hz.symm
  have a := lt_add_one z
  have b := lt_add_one (z+1)
  have c := lt_add_one (z+1+1)
  have zm : z+1+1+1 < z+ω := by
    have h := lt_add_of_pos_right z omega0_pos
    exact CodexEClosureCut.succ_below (CodexEClosureCut.succ_below
      (CodexEClosureCut.succ_below h))
  have roof := zm.le.trans ((by rw [hz]; exact H.beyond gl (H.double_free gl) : z+ω ≤ Y).trans H.below.le)
  by_cases second : UnitPin J (z+1+1)
  · left
    refine ⟨(H.copy_iff gl cof hz).mpr second,second,H.not_consecutive (jz.trans (a.trans b)) second,?_⟩
    by_contra! no
    apply H.no_link (z:=z)
    refine ⟨H.pos,jz,hz.le,roof,H.root,H.quiet,?_,?_,?_,second,?_⟩
    · exact fun p pj r => no p pj (reach_trans r H.root)
    · exact fun p jp pz => H.short gl p jp (pz.trans_eq hz)
    · rw [hz]; exact H.pin_at_square gl cof
    rw [hz]; exact H.double_free gl
  right
  refine ⟨fun x => second ((H.copy_iff gl cof hz).mp x),second,H.third_pin gl cof hz second ?_⟩
  intro D low
  exact H.extended_prefix gl D (fun a ha => ((low _ ha).trans zm).trans_eq (congrArg (· + ω) hz))

#print axioms not_consecutive
#print axioms pin_alternatives
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Verified -/

/-! Consequences of the strict E gap on Ordinal.{0}.
The hypotheses of closure_of_local_tests and closure_of_no_compression
are outstanding. No unproved assertion is used as a declaration. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open DotEClosurePrincipalDesert (S C)
open JointPinsCoreLocation
open UnblockedRoot (BelowTests)

/-- A strict gap entails both an unblocked root and an internal limit with
a simultaneous compression property. All quantities refer to the same roof. -/
structure Residual (L M Y J D : Point) : Prop where
  data : UnblockedRoot L M Y J
  guard : Guard M L
  cof : Cofinal J M
  absorbs : ∀ d, Endpoint L M Y d → d < J ∧ d+J=J
  size : L*ω*ω ≤ J
  span : J+ω*ω*ω+ω*ω+ω ≤ Y
  first : J+ω*ω*ω ≤ D
  late : D < Y
  square : D+ω*ω ≤ Y
  boundary : Reach D (D+1+1) → D+ω*ω < Y
  lim : ∀ a < D, a+1 < D
  reach : Reach D (D+1)
  lower : BelowTests J D
  upper : BelowTests D (D+ω*ω)
  last : ∀ t, D < t → t ≤ Y → ¬BelowTests J t
  compress : ∀ V : Finset Point, (∀ a ∈ V, a < D+ω) →
      ∃ f, PosMap V f ∧ J ≤ f J ∧ ∀ a ∈ V, f a < D

theorem gap_residual (gap : S < C) : ∃ L M Y J D, Residual L M Y J D := by
  obtain ⟨L,M,Y,J,A,gm,stop,early,ms,g,ny,ym,lj,bound,jy,Q,R,none,cof,absorb⟩ :=
    gap_endpoints gap
  have H : UnblockedRoot L M Y J :=
    ⟨A,gm,stop,early,ms,g,ny,ym,lj.le,jy,Q,R,none⟩
  have gl := g L (lj.trans_le jy)
  obtain ⟨D,cd,dy,tests,last,lim⟩ := H.ceiling gl (H.no_tests gl)
  have jd : J < D := (lt_add_of_pos_right _
    (mul_pos (mul_pos omega0_pos omega0_pos) omega0_pos)).trans_le cd
  exact ⟨L,M,Y,J,D,H,gl,cof,absorb,bound,H.beyond_cube gl,cd,dy,
    H.past_ceiling jd lim tests dy,fun r => H.boundary jd lim tests dy r gl,lim,
    H.cut_reach jd dy lim tests,tests,H.next_tests jd lim tests dy,last,
    H.drops_below jd dy lim tests (H.ceiling_drop dy tests last)⟩

theorem gap_pins (gap : S < C) :
    ∃ L M Y J D, Residual L M Y J D ∧
      let z := J+ω*ω
      UnitPin J z ∧ ¬UnitPin J (z+1) ∧ Reach z (z+1+1) ∧
      (∀ q, Reach z q → q ≤ z+1+1) ∧
      ((CopyToRoot J z ∧ UnitPin J (z+1+1) ∧ ¬UnitPin J (z+1+1+1) ∧
          ∃ p < J, Reach p M ∧ LinkedAt p) ∨
       (¬CopyToRoot J z ∧ ¬UnitPin J (z+1+1) ∧ UnitPin J (z+1+1+1))) := by
  obtain ⟨L,M,Y,J,D,W⟩ := gap_residual gap
  have P := W.data.pin_at_square W.guard W.cof
  exact ⟨L,M,Y,J,D,W,P,W.data.not_consecutive
    (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)) P,
    W.data.double_free W.guard,W.data.exact_two W.guard,
    W.data.pin_alternatives W.guard W.cof rfl⟩

theorem closure_of_local_tests
    (ok : ∀ L M Y J, UnblockedRoot L M Y J → Guard M L → Cofinal J M → BelowTests J Y) :
    S = C := by
  have le : S ≤ C := iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1
  refine le.eq_of_not_lt fun gap => ?_
  obtain ⟨L,M,Y,J,D,W⟩ := gap_residual gap
  exact W.data.no_tests W.guard (ok L M Y J W.data W.guard W.cof)

theorem closure_of_no_compression
    (ok : ∀ L M Y J D, UnblockedRoot L M Y J → Cofinal J M →
      J+ω*ω*ω ≤ D → D+ω*ω ≤ Y → BelowTests J D → BelowTests D (D+ω*ω) →
      (∀ a < D, a+1 < D) → Reach D (D+1) →
      ∃ V : Finset Point, (∀ a ∈ V, a < D+ω) ∧
        ∀ f, PosMap V f → J ≤ f J → ∃ a ∈ V, D ≤ f a) : S = C := by
  have le : S ≤ C := iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1
  refine le.eq_of_not_lt fun gap => ?_
  obtain ⟨L,M,Y,J,D,W⟩ := gap_residual gap
  obtain ⟨V,lo,test⟩ := ok L M Y J D W.data W.cof W.first W.square W.lower W.upper W.lim W.reach
  obtain ⟨f,P,j,sm⟩ := W.compress V lo
  obtain ⟨a,ha,up⟩ := test f P j
  exact (sm a ha).not_ge up

#print axioms gap_residual
#print axioms gap_pins
#print axioms closure_of_local_tests
#print axioms closure_of_no_compression
#print axioms UnblockedRoot.limit_pin
#print axioms UnblockedRoot.cube_prefix
#print axioms UnblockedRoot.square_roofs
#print axioms LogicUnity.CrossRepo.CodexEClosureMinimum.gap_minimum

end LogicUnity.CrossRepo.CodexEClosure

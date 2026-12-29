import LogicUnity.CrossRepo.CodexEClosurePins

/-! ## Blocks -/

/-! The first square is controlled with a test through its second successor.
This extra point fits strictly below every later limit. All subsequent
points in the next square use ordinary one-successor control. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Quiet Control succ_below)
open DotEAdjacentSplice (reach_succ_of_same_roof_flat)
open scoped Ordinal

variable {J M t a b : Point}

/-- The test may use the second successor of the point it controls. -/
def ControlTwo (J t : Point) : Prop :=
  ∃ V : Finset Point, (∀ z ∈ V, z ≤ t+1+1) ∧
    ∀ f, PosMap V f → J ≤ f J → t ≤ f t

theorem ControlTwo.of_one (c : Control J t) : ControlTwo J t := by
  obtain ⟨V,lo,test⟩ := c
  exact ⟨V,fun z hz => (lo _ hz).trans (lt_add_one _).le,test⟩

theorem ControlTwo.step (c : ControlTwo J t) : Control J (t+1) := by
  classical
  obtain ⟨V,vl,test⟩ := c
  let D := insert t (insert (t+1) V)
  have sub : V ⊆ D := by intro z hz; simp [D,hz]
  refine ⟨D,?_,fun f P j => ?_⟩
  · intro z hz
    simp only [D,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|h
    exacts [((lt_add_one _).trans (lt_add_one _)).le,(lt_add_one _).le,vl _ h]
  · have ft := test f (P.sub sub) j
    exact Order.add_one_le_of_lt (ft.trans_lt
      (P.mono t (by simp [D]) (t+1) (by simp [D]) (lt_add_one _)))

theorem ControlTwo.fixed (Q : Quiet J M) (pos : 0 < J)
    {n : ℕ} {u v : ℕ → Point} (e : E n u v) (vm : v n ≤ M)
    {i : ℕ} (hi : i < n) (ju : J ≤ u i) (gap : v i+1 < v n)
    (c : ControlTwo J (u i)) : u i = v i := by
  classical
  rcases (e.shape.le i hi.le).eq_or_lt with eq|lt
  · exact eq
  obtain ⟨D,dl,force⟩ := Q.force pos e vm hi ju gap
  obtain ⟨V,vl,test⟩ := c
  let F := insert (u i) (insert (v i) (D ∪ V))
  have vn := e.shape.right _ _ hi le_rfl
  have fit : u i+1+1 < v n :=
    (add_le_add_left (Order.add_one_le_of_lt lt) (1 : Point)).trans_lt gap
  obtain ⟨f,R⟩ := e.respond F (by
    intro z hz
    simp only [F,Finset.mem_insert,Finset.mem_union] at hz
    rcases hz with rfl|rfl|h|h
    exacts [lt.trans vn,vn,dl _ h,(vl _ h).trans_lt fit])
  have fj := force F (by intro z hz; simp [F,hz]) f R
  have fu := test f ((posMap_of_response R).sub (by intro z hz; simp [F,hz])) fj
  exact ((R.mono _ (by simp [F]) _ (by simp [F]) lt).not_ge
    ((R.pin _ hi.le (by simp [F])).le.trans fu)).elim

namespace UnblockedRoot

variable {L y : Point} (H : UnblockedRoot L M y J) (gl : Guard M L)
include H gl

theorem square_test : ControlTwo J (J+ω*ω) := by
  classical
  let z := J+ω*ω
  have jz : J < z := lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)
  let F : Finset Point := {J,z,z+1,z+1+1}
  have h : z ∈ F := by simp [F]
  have h' : z+1 ∈ F := by simp [F]
  have h'' : z+1+1 ∈ F := by simp [F]
  refine ⟨F,?_,fun f P fj => ?_⟩
  · intro x hx
    have lt := (lt_add_one z).trans (lt_add_one (z+1))
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [(jz.trans lt).le,lt.le,(lt_add_one _).le,le_rfl]
  · have lo := fj.trans_lt (P.mono J (by simp [F]) z h jz)
    have r : Reach (f z) (f (z+1+1)) :=
      P.keep 0 _ _ (H.double_free gl) (fun _ _ => ⟨h,h''⟩)
    have one := P.mono z h (z+1) h' (lt_add_one _)
    have two := P.mono (z+1) h' (z+1+1) h'' (lt_add_one _)
    exact le_of_not_gt fun lt =>
      ((Order.add_one_le_of_lt one).trans_lt two).not_ge (H.short gl _ lo lt _ r)

/-- At a limit above the first square, use the two-successor test only
at the square itself. -/
theorem second_limit (zb : J+ω*ω < b) (bm : b ≤ M)
    (lim : ∀ t < b, t+1 < b)
    (tests : ∀ t, J+ω*ω < t → t < b → t < M → Control J t) :
    Reach b (b+1) := by
  have jb : J < b := (le_self_add : J ≤ J+ω*ω).trans_lt zb
  apply reach_succ_of_same_roof_flat (H.pos.trans jb)
    (fun t h => ⟨t+1,lt_add_one _,lim t h⟩)
  intro n u v e _ top i hi
  have vt := (e.shape.right i n hi le_rfl).trans_eq top
  have ut := (e.shape.le i hi.le).trans_lt vt
  have um := ut.trans_le bm
  rcases lt_or_ge (u i) J with l|l
  · exact H.quiet _ _ _ e (jb.le.trans_eq top.symm) (top.le.trans bm) i hi l
  apply ControlTwo.fixed H.quiet H.pos e (top.le.trans bm) hi l
    ((lim _ vt).trans_eq top.symm)
  rcases lt_trichotomy (u i) (J+ω*ω) with h|h|h
  · exact .of_one (H.quiet.square H.pos _ l h um)
  · rw [h]; exact H.square_test gl
  exact .of_one (tests _ h ut um)

/-- Ordinary tests restart at the successor of the square. -/
theorem second_blocks (n : ℕ) :
    (∀ t, J+ω*ω < t → t < (J+ω*ω+1)+ω*(n:Point) → t < M → Control J t) ∧
    ((J+ω*ω+1)+ω*(n:Point) < M → Control J ((J+ω*ω+1)+ω*(n:Point))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨fun _ h h' _ => (h.not_ge (Order.le_of_lt_add_one h')).elim,
      fun _ => (H.square_test gl).step⟩
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    let z := J+ω*ω
    let a := z+1+ω*(n:Point)
    have za : z < a := (lt_add_one z).trans_le le_self_add
    have ab : a < a+ω := lt_add_of_pos_right _ omega0_pos
    have U : ∀ t, z < t → t < a+ω → t < M → Control J t := by
      intro t zt tb tm
      rcases lt_or_ge t a with h|h
      · exact ih.1 t zt h tm
      exact (ih.2 (h.trans_lt tm)).extend _ h tb
    refine ⟨U,fun h => (ih.2 (ab.trans h)).next ?_⟩
    exact H.second_limit gl (za.trans ab) h.le (fun _ => succ_below) U

theorem second_control (zt : J+ω*ω < t) (tb : t < J+ω*ω+ω*ω) (tm : t < M) :
    Control J t := by
  let a := J+ω*ω+1
  have at' : a ≤ t := Order.add_one_le_of_lt zt
  have ta : t < a+ω*ω :=
    tb.trans_le (add_le_add_left (lt_add_one _).le (ω*ω : Point))
  have e := Ordinal.add_sub_cancel_of_le at'
  have gap := (add_lt_add_iff_left a).mp (e.trans_lt ta)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : t-a < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod (t-a) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  exact (H.second_blocks gl (n+1)).1 t zt (e.symm.trans_lt (add_lt_add_right lt a)) tm

theorem blocks2 : J+ω*ω+ω*ω ≤ y := by
  have zy : J+ω*ω < y :=
    (lt_add_of_pos_right _ omega0_pos).trans_le (H.beyond gl (H.double_free gl))
  have jy : J < y := (le_self_add : J ≤ J+ω*ω).trans_lt zy
  exact le_of_not_gt fun lt => H.bad
    ((H.second_control gl zy lt H.below).guard (H.first J jy) H.below)

#print axioms square_test
#print axioms second_control
#print axioms blocks2

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Repeat -/

/-! Restarting ordinary tests after an arbitrary segment with tests
through second successors. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Control succ_below)
open DotEAdjacentSplice (reach_succ_of_same_roof_flat)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J a b t : Point} (H : UnblockedRoot L M y J)
include H

theorem repeat_limit (jb : J < b) (bm : b ≤ M)
    (lim : ∀ t < b, t+1 < b)
    (tests : ∀ t, J ≤ t → t < b → ControlTwo J t) : Reach b (b+1) := by
  apply reach_succ_of_same_roof_flat (H.pos.trans jb)
    (fun t h => ⟨t+1,lt_add_one _,lim t h⟩)
  intro n u v e _ top i hi
  have vt := (e.shape.right i n hi le_rfl).trans_eq top
  have ut := (e.shape.le i hi.le).trans_lt vt
  rcases lt_or_ge (u i) J with l|l
  · exact H.quiet _ _ _ e (jb.le.trans_eq top.symm) (top.le.trans bm) i hi l
  exact ControlTwo.fixed H.quiet H.pos e (top.le.trans bm) hi l
    ((lim _ vt).trans_eq top.symm) (tests _ l ut)

/-- The first ordinary test starts at a+1. Each later block starts
at a limit whose strictly earlier tests all fit below it. -/
theorem repeat_steps (ja : J ≤ a)
    (before : ∀ p, J ≤ p → p ≤ a → ControlTwo J p) (n : ℕ) :
    (∀ t, a < t → t < (a+1)+ω*(n:Point) → t < M → Control J t) ∧
    ((a+1)+ω*(n:Point) < M → Control J ((a+1)+ω*(n:Point))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨fun _ h h' _ => (h.not_ge (Order.le_of_lt_add_one h')).elim,
      fun _ => (before a ja le_rfl).step⟩
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    let b := a+1+ω*(n:Point)
    have ab : a < b := (lt_add_one a).trans_le le_self_add
    have bc : b < b+ω := lt_add_of_pos_right _ omega0_pos
    have U : ∀ t, a < t → t < b+ω → t < M → Control J t := by
      intro t at' tc tm
      rcases lt_or_ge t b with h|h
      · exact ih.1 t at' h tm
      exact (ih.2 (h.trans_lt tm)).extend _ h tc
    refine ⟨U,fun h => (ih.2 (bc.trans h)).next ?_⟩
    apply H.repeat_limit (ja.trans_lt (ab.trans bc)) h.le (fun _ => succ_below)
    intro p jp pc
    rcases le_or_gt p a with pa|ap
    · exact before p jp pa
    exact .of_one (U p ap pc (pc.trans h))

theorem repeat_control (ja : J ≤ a)
    (before : ∀ p, J ≤ p → p ≤ a → ControlTwo J p)
    (at' : a < t) (tb : t < a+ω*ω) (tm : t < M) : Control J t := by
  have start := Order.add_one_le_of_lt at'
  have ta : t < (a+1)+ω*ω :=
    tb.trans_le (add_le_add_left (lt_add_one _).le (ω*ω : Point))
  have e := Ordinal.add_sub_cancel_of_le start
  have gap := (add_lt_add_iff_left (a+1)).mp (e.trans_lt ta)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : t-(a+1) < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod (t-(a+1)) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  exact (H.repeat_steps ja before (n+1)).1 t at'
    (e.symm.trans_lt (add_lt_add_right lt (a+1))) tm

theorem repeat_block (ja : J ≤ a) (ay : a < y)
    (before : ∀ p, J ≤ p → p ≤ a → ControlTwo J p) :
    a+ω*ω ≤ y ∧ (∀ p, a < p → p < a+ω*ω → Control J p) := by
  have by' : a+ω*ω ≤ y := le_of_not_gt fun lt => H.bad
    ((H.repeat_control ja before ay lt H.below).guard (H.first J (ja.trans_lt ay)) H.below)
  exact ⟨by',fun p ap pb =>
    H.repeat_control ja before ap pb ((pb.trans_le by').trans H.below)⟩

#print axioms repeat_limit
#print axioms repeat_control
#print axioms repeat_block

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Iterate -/

/-!
# Iterating the two-step reach at a limit of limits

A two-successor test fits strictly below every higher limit. This permits
the finite-copy argument of CodexEClosureDoubleFree to work over an
arbitrary interval of controlled points. The earlier limit used for a
finite copy only needs to lie above its finitely many lower entries.
-/

namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsCoreHardWalls (reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open CodexEClosureCut (Forces)
open DotEAdjacentSplice (fixed_pins_of_reach roof_only reach_succ_of_same_roof_flat)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J z t : Point} {n : ℕ} {u v : ℕ → Point}
  {F : Finset Point} {f : Point → Point}

/-- A forced image of J preserves a controlled point in a suitably enlarged test. -/
private theorem test_two (e : E n u v) (force : Forces J J n u v)
    (c : ControlTwo J t) (fit : t+1+1 < v n) {b : Point} (bn : b < v n) :
    ∃ F f, Response n u v E E F f ∧ t ∈ F ∧ b ∈ F ∧ t ≤ f t := by
  classical
  obtain ⟨D,dl,hold⟩ := force
  obtain ⟨V,vl,test⟩ := c
  let A := insert t (insert b (D ∪ V))
  have tn := ((lt_add_one t).trans (lt_add_one _)).trans fit
  obtain ⟨g,r⟩ := e.respond A (by
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|rfl|h|h
    exacts [tn,bn,dl _ h,(vl _ h).trans_lt fit])
  have fj := hold A (by intro a ha; simp [A,ha]) g r
  exact ⟨A,g,r,by simp [A],by simp [A],
    test g ((posMap_of_response r).sub (by intro a ha; simp [A,ha])) fj⟩

private theorem two_drop (e : E n u v) {i : ℕ} (hi : i < n) (move : u i < v i)
    (c : ControlTwo J (u i)) (fit : u i+1+1 < v n) : ¬Forces J J n u v := by
  intro force
  obtain ⟨_,f,r,U,V,ft⟩ := test_two e force c fit (e.shape.right i n hi le_rfl)
  exact ft.not_gt ((r.mono _ U _ V move).trans_eq (r.pin i hi.le V))

private theorem iter_step (lim : IsSuccLimit z) (tz : t < z) : t+1 < z := by
  simpa only [Order.succ_eq_add_one] using lim.succ_lt tz

/-- All proper coordinates at a limit roof are fixed. -/
theorem iter_fixed (H : UnblockedRoot L M y J) (jt : J < t) (tm : t ≤ M)
    (lim : IsSuccLimit t) (prior : ∀ p, J ≤ p → p < t → ControlTwo J p)
    (e : E n u v) (top : v n = t) (i : ℕ) (hi : i < n) : u i = v i := by
  have vt := (e.shape.right i n hi le_rfl).trans_eq top
  rcases lt_or_ge (u i) J with l|l
  · exact H.quiet _ _ _ e (jt.le.trans_eq top.symm) (top.le.trans tm) i hi l
  exact ControlTwo.fixed H.quiet H.pos e (top.le.trans tm) hi l
    ((iter_step lim vt).trans_eq top.symm) (prior _ l ((e.shape.le _ hi.le).trans_lt vt))

/-- At a limit roof with distinct bounds every proper coordinate lies below J. -/
theorem iter_flat (H : UnblockedRoot L M y J) (jt : J < t) (tm : t ≤ M)
    (lim : IsSuccLimit t) (prior : ∀ p, J ≤ p → p < t → ControlTwo J p)
    (e : E n u v) (top : v n = t) (lt : u n < t) :
    (∀ i < n, u i < J ∧ u i = v i) ∧ (0 < n ∨ u n ≤ J) := by
  have no (jb : J ≤ u n) : ¬Forces J J n u v := by
    intro force
    obtain ⟨_,_,r,U,_,ft⟩ := test_two e force (prior _ jb lt)
      ((iter_step lim (iter_step lim lt)).trans_eq top.symm) (lt.trans_eq top.symm)
    exact ft.not_gt (r.bound _ U)
  constructor
  · intro i hi
    refine ⟨?_,H.iter_fixed jt tm lim prior e top i hi⟩
    by_contra! ji
    have vt := (e.shape.right _ _ hi le_rfl).trans_eq top
    exact no (ji.trans (e.shape.left i n hi le_rfl).le)
      (H.quiet.force H.pos e (top.le.trans tm) hi ji ((iter_step lim vt).trans_eq top.symm))
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · right
    by_contra! jb
    exact no jb.le ⟨{J},by simp [jt.trans_eq top.symm],
      fun _ sub _ r => (r.fix _ (sub (by simp)) jb).ge⟩
  exact .inl pos

theorem iter_one (H : UnblockedRoot L M y J) (jt : J < t) (tm : t ≤ M)
    (lim : IsSuccLimit t) (prior : ∀ p, J ≤ p → p < t → ControlTwo J p) :
    Reach t (t+1) :=
  reach_succ_of_same_roof_flat (H.pos.trans jt)
    (fun a h => ⟨a+1,lt_add_one _,iter_step lim h⟩)
    (fun _ _ _ e _ top => H.iter_fixed jt tm lim prior e top)

private theorem iter_extend (H : UnblockedRoot L M y J)
    {s : Point} (jt : J < t) (tm : t ≤ M) (lim : IsSuccLimit t)
    (prior : ∀ p, J ≤ p → p < t → ControlTwo J p)
    (js : J ≤ s) (D : Finset Point) (low : ∀ z ∈ D, z ≤ t)
    (P : PosMap (insert J (D.filter (· < t))) f)
    (r : Reach (f J) s) (down : ∀ z ∈ insert J (D.filter (· < t)), f z < J) :
    PosMap D (Function.update f t s) := by
  classical
  let A := insert J (D.filter (· < t))
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have mem {z} (hz : z ∈ D) (zt : z < t) : z ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,zt⟩)
  let g := Function.update f t s
  have eq {z} (zt : z < t) : g z = f z := Function.update_of_ne zt.ne _ _
  have gt : g t = s := Function.update_self ..
  have sm (z) (hz : z ∈ D) (zt : z < t) : g z < s :=
    (eq zt).trans_lt ((down z (mem hz zt)).trans_le js)
  have ord : ∀ z ∈ D, ∀ w ∈ D, z < w → g z < g w := by
    intro z hz w hw zw
    have zt := zw.trans_le (low _ hw)
    rcases (low _ hw).eq_or_lt with e|lt
    · rw [e,gt]; exact sm _ hz zt
    rw [eq zt,eq lt]
    exact P.mono _ (mem hz zt) _ (mem hw lt) zw
  change PosMap D g
  refine ⟨ord,?_⟩
  intro n u v e onG
  have sh := shape_map ord e.shape onG
  rcases (low _ (onG n le_rfl).2).eq_or_lt with top|lo
  · rcases ((e.shape.le n le_rfl).trans_eq top).eq_or_lt with ut|ut
    · refine (E.refl sh.left).congr (fun _ _ => rfl) ?_
      intro i h
      apply congrArg g
      rcases h.eq_or_lt with rfl|l
      · exact ut.trans top.symm
      exact H.iter_fixed jt tm lim prior e top i l
    obtain ⟨early,nonempty⟩ := H.iter_flat jt tm lim prior e top ut
    have ua (i) (h : i ≤ n) : u i < t := by
      rcases h.eq_or_lt with rfl|l
      exacts [ut,(early _ l).1.trans jt]
    have va (i) (h : i < n) : v i < J := (early _ h).2.symm.trans_lt (early _ h).1
    rcases le_or_gt (u n) J with uj|ju
    · have a := e.weaken (e := u n) (c := J) le_rfl uj (jt.le.trans_eq top.symm)
        va (.inr rfl)
      have b := P.keep _ _ _ a (by
        intro i hi
        rcases hi.eq_or_lt with rfl|h
        · rw [Function.update_self,Function.update_self]
          exact ⟨mem (onG _ le_rfl).1 ut,ja⟩
        · rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
          exact ⟨mem (onG _ h.le).1 (ua _ h.le),mem (onG _ h.le).2 ((va _ h).trans jt)⟩)
      have rr : Reach ((f ∘ Function.update v n J) n) s := by simpa using r
      refine (b.lift rr).congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self]; exact (eq ut).symm
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq (ua _ h.le)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self,top,gt]
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq ((va _ h).trans jt)).symm
    have hn := nonempty.resolve_right ju.not_ge
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have lk : k < k+1 := Nat.lt_succ_self _
    have mid : f J ≤ g (u (k+1)) := by
      rw [eq ut]
      exact (P.mono _ ja _ (mem (onG _ le_rfl).1 ut) ju).le
    have vk := va k lk
    have pk : g (v k) < f J := by
      rw [eq (vk.trans jt)]
      exact P.mono _ (mem (onG _ lk.le).2 (vk.trans jt)) _ ja vk
    refine E_of_reach_between sh (fun i h => congrArg g (early _ (h.trans_lt lk)).2)
      pk mid ?_
    change Reach (f J) (g (v (k+1)))
    rw [top,gt]
    exact r
  · have va (i) (h : i ≤ n) : v i < t := by
      rcases h.eq_or_lt with rfl|lt
      exacts [lo,(e.shape.right _ _ lt le_rfl).trans lo]
    have ua (i) (h : i ≤ n) := (e.shape.le i h).trans_lt (va _ h)
    have b := P.keep n _ _ e (fun i h =>
      ⟨mem (onG _ h).1 (ua i h),mem (onG _ h).2 (va i h)⟩)
    exact b.congr (fun i h => (eq (ua i h)).symm) (fun i h => (eq (va i h)).symm)

private theorem iter_retarget (H : UnblockedRoot L M y J)
    (jt : J < t) (tz : t < z) (zm : z < M) (lim : IsSuccLimit t)
    (prior : ∀ p, J ≤ p → p < z → ControlTwo J p)
    (no : ¬Forces J J (n+1) u v)
    (e : E (n+1) u v) (sh : Shape (n+1) (f ∘ u) (f ∘ v))
    (fix : ∀ a < z, f a = a) (fz : f z = t) (fs : f (z+1) = t+1)
    (ju : J ≤ u n) (ut : u n < t) (vz : v n = z) (top : v (n+1) = z+1)
    (low : ∀ i < n, u i < J) : E (n+1) (f ∘ u) (f ∘ v) := by
  classical
  have jz := jt.trans tz
  have vm := top.le.trans (Order.add_one_le_of_lt zm)
  have vlarge := (lt_add_one z).trans_eq top.symm
  have notest : ¬Forces J t (n+1) u v := fun h =>
    no (H.quiet.force_of H.pos e vm jt.le ((Order.add_one_le_of_lt tz).trans_lt vlarge) h)
  have u0 : u 0 ≤ J := by
    by_contra! h
    exact no ⟨{J},by simp [jz.trans vlarge],
      fun _ sub _ r => (r.fix _ (sub (by simp)) h).ge⟩
  have eq (i) (hi : i < n) := H.quiet (n+1) u v e (jz.trans vlarge).le vm i
    (hi.trans (Nat.lt_succ_self n)) (low i hi)
  have rhs : (f ∘ v) (n+1) = t+1 := (congrArg f top).trans fs
  refine unfold_E.mpr ⟨sh,?_⟩
  intro D dl
  have le (a) (ha : a ∈ D) : a ≤ t := Order.le_of_lt_add_one ((dl _ ha).trans_eq rhs)
  let A := insert J (D.filter (· < t))
  have sublow (a) (ha : a ∈ A) : a < t := by
    rcases Finset.mem_insert.mp ha with e|mem
    exacts [e.trans_lt jt,(Finset.mem_filter.mp mem).2]
  let V := insert z (insert t A)
  have vl (a) (ha : a ∈ V) : a < v (n+1) := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact vlarge
    rcases Finset.mem_insert.mp ha with rfl|ha
    exacts [tz.trans vlarge,(sublow _ ha).trans (tz.trans vlarge)]

  unfold Forces at notest
  push Not at notest
  obtain ⟨W,sub,g,r,gt⟩ := notest V vl
  have aw : A ⊆ W := by intro a ha; exact sub (by simp [V,ha])
  have tw : t ∈ W := sub (by simp [V])
  have zw : z ∈ W := sub (by simp [V])
  have jw : J ∈ W := aw (Finset.mem_insert_self _ _)
  have gz : g z = u n := (congrArg g vz.symm).trans
    (r.pin n (Nat.le_succ n) (by rwa [vz]))
  have sm (a) (ha : a ∈ A) := (r.mono a (aw ha) _ tw (sublow a ha)).trans gt
  have rr : Reach (g J) (g z) :=
    r.keep _ _ _ (H.root.lower jz.le zm.le) (fun _ _ => ⟨jw,zw⟩)
  rw [gz] at rr
  let h := Function.update g t (u n)
  have P : PosMap D h := H.iter_extend jt (tz.trans zm).le lim
    (fun _ h b => prior _ h (b.trans tz)) ju D le
    ((posMap_of_response r).sub aw) rr sm
  have ta (a) (ha : a ∈ D) (at' : a < t) : a ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,at'⟩)
  have before (a) (at' : a < t) : h a = g a := Function.update_of_ne at'.ne _ _
  have ht : h t = u n := Function.update_self ..
  have left : (f ∘ u) n = u n := fix _ (ut.trans tz)
  refine ⟨h,P.mono,?_,?_,?_,P.keep⟩
  · intro a ha lt
    have l := lt.trans_eq (fix _ (u0.trans_lt jz))
    have at' := (l.trans_le u0).trans jt
    exact (before _ at').trans (r.fix _ (aw (ta _ ha at')) l)
  · intro i hi mem
    rcases hi.eq_or_lt with rfl|hi
    · exact absurd (dl _ mem) (lt_irrefl _)
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · change h (f (v i)) = f (u i)
      rw [vz,fz,ht,fix _ (ut.trans tz)]
    have vt := (eq _ lt).symm.trans_lt ((low _ lt).trans jt)
    have fv : (f ∘ v) i = v i := fix _ (vt.trans tz)
    rw [fv] at mem ⊢
    exact (before _ vt).trans ((r.pin i hi.le (aw (ta _ mem vt))).trans
      (fix _ ((low _ lt).trans jz)).symm)
  intro a ha
  have bound := left.symm.trans_lt (sh.left n (n+1) (Nat.lt_succ_self n) le_rfl)
  rcases (le _ ha).eq_or_lt with eq|lt
  · rw [eq,ht]; exact bound
  exact (before _ lt).trans_lt ((sm _ (ta _ ha lt)).trans_le (ju.trans bound.le))

/-- If all proper pairs are fixed, only the two roof coordinates matter. -/
private theorem iter_static (e : E n u v) (sh : Shape n (f ∘ u) (f ∘ v))
    (top : v n ≤ z+1) (eq : ∀ i < n, u i = v i)
    (fix : ∀ a < z, f a = a) (down : f (v n) ≤ v n)
    (fz : f z = t) (fs : f (z+1) = t+1) (r : Reach t (t+1)) :
    E n (f ∘ u) (f ∘ v) := by
  rcases lt_or_ge (u n) z with lt|zu
  · apply roof_only e sh _ _ down
    · intro i hi
      have h := fix _ ((e.shape.left _ _ hi le_rfl).trans lt)
      exact ⟨h,by rwa [← eq _ hi]⟩
    rw [fix _ lt]
    exact reach_refl _
  apply fixed_pins_of_reach sh _ (fun i hi => congrArg f (eq i hi))
  change Reach (f (u n)) (f (v n))
  rcases (e.shape.le n le_rfl).eq_or_lt with same|lt
  · rw [same]; exact reach_refl _
  have low := (Order.le_of_lt_add_one (lt.trans_le top)).antisymm zu
  have high := top.antisymm (Order.add_one_le_of_lt (zu.trans_lt lt))
  rw [low,high,fz,fs]
  exact r

variable (H : UnblockedRoot L M y J)
include H

private theorem iter_move (jz : J < z) (zm : z < M)
    (prior : ∀ p, J ≤ p → p < z → ControlTwo J p) (step : ∀ a < z, a+1 < z)
     (jt : J < t) (tz : t < z) (tl : IsSuccLimit t)
    (e : E n u v) (sh : Shape n (f ∘ u) (f ∘ v))
    (hi : z ≤ v n) (top : v n ≤ z+1)
    (fix : ∀ a < z, f a = a) (fz : f z = t) (fs : f (z+1) = t+1)
    (early : ∀ i ≤ n, u i < z → u i < t)
    (i : ℕ) (hn : i < n) (move : u i < v i) :
    E n (f ∘ u) (f ∘ v) := by
  have vm := top.trans (Order.add_one_le_of_lt zm)
  have jv := jz.le.trans hi
  have ju : J ≤ u i := le_of_not_gt fun lt =>
    move.ne (H.quiet _ _ _ e jv vm i hn lt)
  have vz := Order.le_of_lt_add_one ((e.shape.right _ _ hn le_rfl).trans_le top)
  have uz := move.trans_le vz
  have no := two_drop e hn move (prior _ ju uz) ((step _ (step _ uz)).trans_le hi)
  have eq : v i = z := vz.eq_of_not_lt (fun lt =>
    no (H.quiet.force H.pos e vm hn ju ((step _ lt).trans_le hi)))
  have last := (Order.add_one_le_of_lt (e.shape.right _ _ hn le_rfl)).antisymm
    (top.trans_eq (congrArg (· + 1) eq.symm))
  have roof : v n = z+1 := last.symm.trans (congrArg (· + 1) eq)
  have low (j) (h : j < i) : u j < J := by
    by_contra! jh
    exact no (H.quiet.force H.pos e vm (h.trans hn) jh
      ((Order.add_one_le_of_lt (e.shape.right j i h hn.le)).trans_lt
        (e.shape.right i n hn le_rfl)))
  have size : n = i+1 := by
    by_contra no
    have j : i+1 < n := by omega
    have a := e.shape.right i (i+1) (Nat.lt_succ_self _) j.le
    have b := e.shape.right (i+1) n j le_rfl
    exact (Order.add_one_le_of_lt a).not_gt (b.trans_eq last.symm)
  subst n
  have ut := early i hn.le uz
  exact H.iter_retarget jt tz zm tl prior no e sh fix fz fs ju ut eq roof low

/-- A cofinal family of limits below z yields a second reach step at z. -/
theorem iterate {z : Point} (jz : J < z) (zm : z < M)
    (before : ∀ p, J ≤ p → p < z → ControlTwo J p)
    (cof : ∀ a, J ≤ a → a < z → ∃ t, a < t ∧ t < z ∧ IsSuccLimit t) :
    Reach z (z+1+1) := by
  classical
  have step (a) (az : a < z) : a+1 < z := by
    rcases lt_or_ge a J with aj|ja
    · exact (Order.add_one_le_of_lt aj).trans_lt jz
    obtain ⟨t,at',tz,_⟩ := cof _ ja az
    exact (Order.add_one_le_of_lt at').trans_lt tz
  have top : z < z+1+1 := (lt_add_one _).trans (lt_add_one _)
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => top.le⟩,?_⟩
  intro D lo
  have low (a) (ha : a ∈ D) : a ≤ z+1 := Order.le_of_lt_add_one (lo a ha)
  let A := insert J (D.filter (· < z))
  have jm : J ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,jm⟩
  have lt : A.max' ne < z := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with e|h
    exacts [e.trans_lt jz,(Finset.mem_filter.mp h).2]
  have ja := A.le_max' _ jm
  obtain ⟨t,at',tz,tl⟩ := cof _ ja lt
  have jt := ja.trans_lt at'
  have r := H.iter_one jt (tz.trans zm).le tl (fun _ h a => before _ h (a.trans tz))
  have early (a) (ha : a ∈ D) (az : a < z) : a < t :=
    (A.le_max' a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,az⟩))).trans_lt at'
  let g (a : Point) := if a < z then a else if a = z then t else t+1
  have fix (a) (h : a < z) : g a = a := if_pos h
  have fz : g z = t := by simp [g]
  have fs : g (z+1) = t+1 := by simp [g,(lt_add_one z).not_gt,(lt_add_one z).ne']
  have mono (a) (ha : a ∈ D) (b) (hb : b ∈ D) (ab : a < b) : g a < g b := by
    rcases lt_or_ge a z with az|za
    · rw [fix _ az]
      rcases lt_or_ge b z with bz|zb
      · rwa [fix _ bz]
      rw [show g b = if b = z then t else t+1 from if_neg zb.not_gt]
      split
      exacts [early _ ha az,(early _ ha az).trans (lt_add_one _)]
    have az := (Order.le_of_lt_add_one (ab.trans_le (low b hb))).antisymm za
    have bz := (low b hb).antisymm (Order.add_one_le_of_lt (za.trans_lt ab))
    rw [az,bz,fz,fs]
    exact lt_add_one _
  have bound (a) (ha : a ∈ D) : g a < z := by
    unfold g
    split
    · assumption
    split
    · exact tz
    exact step t tz
  refine ⟨g,mono,fun _ _ h => fix _ h,fun i _ h => (lt_irrefl _ (lo _ h)).elim,bound,?_⟩
  intro n u v e mem
  have sh := shape_map mono e.shape mem
  have roof := low _ (mem n le_rfl).2
  rcases lt_or_ge (v n) z with vz|zv
  · have low' (i) (hi : i ≤ n) : v i < z := by
      rcases hi.eq_or_lt with rfl|h
      exacts [vz,(e.shape.right _ _ h le_rfl).trans vz]
    exact e.congr (fun i h => (fix _ ((e.shape.le _ h).trans_lt (low' i h))).symm)
      (fun i h => (fix _ (low' i h)).symm)
  by_cases eq : ∀ i < n, u i = v i
  · exact iter_static e sh roof eq fix ((bound _ (mem _ le_rfl).2).le.trans zv) fz fs r
  push Not at eq
  obtain ⟨i,hi,ne⟩ := eq
  exact H.iter_move jz zm before step jt tz tl e sh zv roof fix fz fs
    (fun i h => early _ (mem i h).1) i hi ((e.shape.le i hi.le).lt_of_ne ne)

#print axioms iter_flat
#print axioms iter_one
#print axioms iterate

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Tower -/

/-! Repeated square intervals give a full cubic lower bound. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Control)
variable {Y p t q : Point}

theorem controlled_short (c : Control J p) (jp : J < p) (e : Reach p q) : q ≤ p+1 := by
  classical
  by_contra! h
  obtain ⟨D,lo,g⟩ := c
  let F := insert J (insert p D)
  have sub : D ⊆ F := by intro a ha; simp [F,ha]
  have jf : J ∈ F := by simp [F]
  have pf : p ∈ F := by simp [F]
  obtain ⟨f,P⟩ := e.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    exacts [jp.trans ((lt_add_one _).trans h),(lt_add_one _).trans h,(lo _ ha).trans_lt h])
  exact (P.bound _ pf).not_ge (g f ((posMap_of_response P).sub sub) (P.fix _ jf jp).ge)

theorem two_guard (c : ControlTwo J t) (g : Guard M J) (tm : t+1+1 ≤ M) :
    Guard M t := by
  classical
  obtain ⟨D,lo,test⟩ := c
  obtain ⟨V,_,vl,old⟩ := g
  let F := insert t (D ∪ V)
  have sub : D ⊆ F := by intro a ha; simp [F,ha]
  have inc : V ⊆ F := by intro a ha; simp [F,ha]
  refine ⟨F,by simp [F],?_,fun f P => test f (P.sub sub) (old f (P.sub inc))⟩
  intro a ha
  simp only [F,Finset.mem_insert,Finset.mem_union] at ha
  rcases ha with rfl|h|h
  exacts [((lt_add_one _).trans (lt_add_one _)).le.trans tm,(lo _ h).trans tm,vl _ h]

theorem next_two (c : ControlTwo J a) (ja : J ≤ a) (ab : a < b)
    (mid : ∀ p, a < p → p < b → Control J p)
    (r : Reach b (b+1+1)) : ControlTwo J b := by
  classical
  obtain ⟨D,dl,test⟩ := c
  let F := insert J (insert a (insert b (insert (b+1) (insert (b+1+1) D))))
  have sub : D ⊆ F := by intro x hx; simp [F,hx]
  have af : a ∈ F := by simp [F]
  have bf : b ∈ F := by simp [F]
  have one : b+1 ∈ F := by simp [F]
  have two : b+1+1 ∈ F := by simp [F]
  have h := lt_add_one b
  have k := lt_add_one (b+1)
  refine ⟨F,?_,fun f P fj => ?_⟩
  · intro x hx
    simp only [F,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|hx
    exacts [ja.trans (ab.trans (h.trans k)).le,(ab.trans (h.trans k)).le,(h.trans k).le,
      k.le,le_rfl,(dl _ hx).trans (add_le_add_left (add_le_add_left ab.le _) _)]
  have lo := (test f (P.sub sub) fj).trans_lt (P.mono _ af _ bf ab)
  have up : Reach (f b) (f (b+1+1)) := P.keep 0 _ _ r (fun _ _ => ⟨bf,two⟩)
  have gap := (Order.add_one_le_of_lt (P.mono _ bf _ one h)).trans_lt (P.mono _ one _ two k)
  exact le_of_not_gt fun low => gap.not_ge (controlled_short (mid _ lo low) (ja.trans_lt lo) up)

theorem cofinal_limits (a : Point) (t : Point) (low : t < a+ω*ω) :
    ∃ u, t < u ∧ u < a+ω*ω ∧ IsSuccLimit u := by
  have aj : a < a+ω*ω := lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)
  have v : max a t < a+ω*ω := max_lt aj low
  have e := Ordinal.add_sub_cancel_of_le (le_max_left a t)
  have gap := (add_lt_add_iff_left a).mp (e.trans_lt v)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : max a t-a < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod (max a t-a) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  refine ⟨a+ω*((n+1 : ℕ) : Point),(le_max_right a t).trans_lt
    (e.symm.trans_lt (add_lt_add_right lt a)),add_lt_add_right
      ((Ordinal.isNormal_mul_right omega0_pos).strictMono (Ordinal.natCast_lt_omega0 _)) a,?_⟩
  rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
  exact Ordinal.isSuccLimit_add _ isSuccLimit_omega0

namespace UnblockedRoot
variable (H : UnblockedRoot L M Y J) (gl : Guard M L)
include H

theorem repeat_step (ja : J ≤ a) (ay : a < Y)
    (before : ∀ p, J ≤ p → p ≤ a → ControlTwo J p) :
    a+ω*ω < Y ∧ (∀ p, J ≤ p → p ≤ a+ω*ω → ControlTwo J p) ∧
      Reach (a+ω*ω) (a+ω*ω+1+1) ∧
      (∀ q, Reach (a+ω*ω) q → q ≤ a+ω*ω+1+1) := by
  classical
  let b := a+ω*ω
  have ab : a < b := lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)
  have jb := ja.trans_lt ab
  obtain ⟨by',mid⟩ := H.repeat_block ja ay before
  have bm := by'.trans_lt H.below
  have early (p : Point) (jp : J ≤ p) (pb : p < b) : ControlTwo J p := by
    rcases le_or_gt p a with h|h
    exacts [before p jp h,ControlTwo.of_one (mid p h pb)]
  have r : Reach b (b+1+1) := H.iterate jb bm early (fun t _ lt => cofinal_limits a t lt)
  have test : ControlTwo J b := next_two (before a ja le_rfl) ja ab mid r
  have high : b+1+1 ≤ M := by
    by_contra! out
    exact H.base.stop_at H.end_reach (H.lower.trans jb.le) bm.le
      (r.lower (bm.le.trans (lt_add_one _).le) (Order.add_one_le_of_lt out))
  have gd := two_guard test (H.first _ (ja.trans_lt ay)) high
  refine ⟨by'.lt_of_ne (fun eq => H.bad (eq ▸ gd)),?_,r,
    stop_after_two ab (fun p ap pb q rq => controlled_short (mid p ap pb) (ja.trans_lt ap) rq) r⟩
  intro p jp pb
  rcases pb.eq_or_lt with eq|lt
  · rw [eq]; exact test
  exact early p jp lt

include gl

theorem finite_squares (n : ℕ) :
    J+ω*ω*(n:Point) < Y ∧ (∀ p, J ≤ p → p ≤ J+ω*ω*(n:Point) → ControlTwo J p) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    refine ⟨(lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_le (H.interval gl),?_⟩
    intro p jp pj
    rw [le_antisymm pj jp]
    exact ⟨∅,by simp,fun _ _ h => h⟩
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    have step := H.repeat_step le_self_add ih.1 ih.2
    exact ⟨step.1,step.2.1⟩

theorem square_roofs (n : ℕ) :
    let b := J+ω*ω*(n:Point)+ω*ω
    Reach b (b+1+1) ∧ (∀ q, Reach b q → q ≤ b+1+1) := by
  obtain ⟨ay,before⟩ := H.finite_squares gl n
  exact (H.repeat_step le_self_add ay before).2.2

theorem cubic :
    J+ω*ω*ω ≤ Y ∧ (∀ p, J ≤ p → p < J+ω*ω*ω → ControlTwo J p) := by
  have co (t : Point) (jt : J ≤ t) (tc : t < J+ω*ω*ω) :
      ∃ n : ℕ, t < J+ω*ω*(n:Point) := by
    have eq := Ordinal.add_sub_cancel_of_le jt
    obtain ⟨n,hn⟩ := mul_small (mul_pos omega0_pos omega0_pos)
      ((add_lt_add_iff_left J).mp (eq.trans_lt tc))
    exact ⟨n,eq.symm.trans_lt (add_lt_add_right hn J)⟩
  constructor
  · by_contra! low
    obtain ⟨n,hn⟩ := co _ H.start low
    exact hn.not_ge (H.finite_squares gl n).1.le
  intro p jp pc
  obtain ⟨n,hn⟩ := co _ jp pc
  exact (H.finite_squares gl n).2 _ jp hn.le

#print axioms repeat_step
#print axioms square_roofs
#print axioms cubic
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Ceiling -/

/-! The greatest roof through y below which every point admits a
conditional test strictly below that same roof. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Control)
open scoped Ordinal

namespace UnblockedRoot

variable {J L M y a : Point}

/-- At a successor roof a+1, the test for a already lies below the
roof. Adding both adjacent points controls the roof itself. -/
theorem BelowTests.next (tests : BelowTests J (a+1)) (ja : J ≤ a) :
    BelowTests J (a+1+1) := by
  classical
  intro p jp ph
  rcases (Order.le_of_lt_add_one ph).eq_or_lt with eq|lt
  · subst p
    obtain ⟨V,vl,test⟩ := tests a ja (lt_add_one _)
    let D := insert a (insert (a+1) V)
    have sub : V ⊆ D := by intro z hz; simp [D,hz]
    refine ⟨D,?_,fun f P fj => ?_⟩
    · intro z hz
      simp only [D,Finset.mem_insert] at hz
      rcases hz with rfl|rfl|h
      exacts [(lt_add_one _).trans (lt_add_one _),lt_add_one _,(vl _ h).trans (lt_add_one _)]
    · have fa := test f (P.sub sub) fj
      exact Order.add_one_le_of_lt (fa.trans_lt
        (P.mono a (by simp [D]) (a+1) (by simp [D]) (lt_add_one _)))
  obtain ⟨V,vl,test⟩ := tests p jp lt
  exact ⟨V,fun z hz => (vl _ hz).trans (lt_add_one _),test⟩

variable (H : UnblockedRoot L M y J)
include H

/-- The first unguarded point has no immediate predecessor. -/
theorem first_limit (a : Point) (ay : a < y) : a+1 < y := by
  have c : Control a a := ⟨∅,by simp,fun _ _ h => h⟩
  refine (Order.add_one_le_of_lt ay).lt_of_ne fun eq => H.bad ?_
  exact eq ▸ c.step.guard (H.first a ay) (eq.trans_lt H.below)

theorem cubic_tests (gl : Guard M L) : BelowTests J (J+ω*ω*ω) := by
  have lim : IsSuccLimit (J+ω*ω*ω) := Ordinal.isSuccLimit_add _
    (Ordinal.isSuccLimit_mul_right (mul_pos omega0_pos omega0_pos) isSuccLimit_omega0)
  have step (x : Point) (h : x < J+ω*ω*ω) : x+1 < J+ω*ω*ω := by
    simpa only [Order.succ_eq_add_one] using lim.succ_lt h
  intro p jp pc
  obtain ⟨V,vl,test⟩ := (H.cubic gl).2 p jp pc
  exact ⟨V,fun z hz => (vl _ hz).trans_lt (step _ (step _ pc)),test⟩

theorem ceiling (gl : Guard M L) (bad : ¬ BelowTests J y) :
    ∃ D : Point, J+ω*ω*ω ≤ D ∧ D < y ∧ BelowTests J D ∧
      (∀ t, D < t → t ≤ y → ¬BelowTests J t) ∧ (∀ t < D, t+1 < D) := by
  classical
  let upper (s : Point) := ∀ t, t ≤ y → BelowTests J t → t ≤ s
  have yu : upper y := fun _ h _ => h
  obtain ⟨D,bound,least⟩ := (@wellFounded_lt Point _ _).has_min
    {s | upper s} ⟨y,yu⟩
  change upper D at bound
  have cd := bound _ (H.cubic gl).1 (H.cubic_tests gl)
  have dy : D ≤ y := le_of_not_gt (least _ yu)
  have tests : BelowTests J D := by
    intro p jp pd
    have no : ¬ upper p := fun h => least p h pd
    unfold upper at no
    push Not at no
    obtain ⟨t,ty,ok,pt⟩ := no
    obtain ⟨V,vl,test⟩ := ok p jp pt
    exact ⟨V,fun z hz => (vl _ hz).trans_le (bound _ ty ok),test⟩
  have lt := dy.lt_of_ne fun eq => bad (eq ▸ tests)
  have maximal : ∀ t, D < t → t ≤ y → ¬ BelowTests J t :=
    fun t dt ty ok => dt.not_ge (bound t ty ok)
  refine ⟨D,cd,lt,tests,maximal,?_⟩
  intro t td
  refine (Order.add_one_le_of_lt td).lt_of_ne fun eq => ?_
  have jd : J < D :=
    (lt_add_of_pos_right _ (mul_pos (mul_pos omega0_pos omega0_pos) omega0_pos)).trans_le cd
  have jt : J ≤ t := Order.le_of_lt_add_one (jd.trans_eq eq.symm)
  subst D
  exact maximal _ (lt_add_one _) (H.first_limit _ lt).le (tests.next jt)

#print axioms first_limit
#print axioms cubic_tests
#print axioms ceiling

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Range -/

/-! All finite diagrams below the cubic bound can be moved below J.
In particular every limit there, including the cubic endpoint, is a pin. -/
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
variable {Y d t : Point} (H : UnblockedRoot L M Y J) (gl : Guard M L)
include H gl

theorem cube_escape (D : Finset Point) (lo : ∀ x ∈ D, x < J+ω*ω*ω) :
    ∃ f, PosMap (insert J D) f ∧ f J < J ∧ Reach (f J) J := by
  classical
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,ja⟩
  let p := A.max' ne
  have jp : J ≤ p := A.le_max' _ ja
  have pc : p < J+ω*ω*ω := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with eq|h
    · exact eq.trans_lt (lt_add_of_pos_right _ (mul_pos (mul_pos omega0_pos omega0_pos) omega0_pos))
    exact lo _ h
  let d := p+1+1
  have a := lt_add_one p
  have b := lt_add_one (p+1)
  have pd : p < d := a.trans b
  have dc : d < J+ω*ω*ω := by
    have lim : IsSuccLimit (J+ω*ω*ω) := Ordinal.isSuccLimit_add _
      (Ordinal.isSuccLimit_mul_right (mul_pos omega0_pos omega0_pos) isSuccLimit_omega0)
    simpa only [d,Order.succ_eq_add_one] using lim.succ_lt (lim.succ_lt pc)
  apply H.escape_of_not_relative (jp.trans pd.le) _ D
    (fun z hz => (A.le_max' z (Finset.mem_insert_of_mem hz)).trans pd.le)
  intro test
  apply H.none d
  have prev (t) (jt : J ≤ t) (tp : t ≤ p) : Relative J d M t := by
    obtain ⟨B,jb,_,bd,keep⟩ := test
    obtain ⟨V,vl,g⟩ := (H.cubic gl).2 t jt (tp.trans_lt pc)
    let W := insert t (B ∪ V)
    have bw : B ⊆ W := by intro x hx; simp [W,hx]
    have vw : V ⊆ W := by intro x hx; simp [W,hx]
    refine ⟨W,bw jb,Finset.mem_insert_self _ _,?_,?_⟩
    · intro x hx
      simp only [W,Finset.mem_insert,Finset.mem_union] at hx
      rcases hx with rfl|hx|hx
      exacts [tp.trans pd.le,bd _ hx,(vl _ hx).trans (add_le_add_left (add_le_add_left tp _) _)]
    intro G f sub P z hz jz zm high
    have fj := (keep G f (Finset.Subset.trans bw sub) P z hz jz zm high).1
    exact ⟨fj,g f (P.sub (Finset.Subset.trans vw sub)) fj⟩
  refine ⟨jp.trans_lt pd,dc.le.trans ((H.cubic gl).1.trans H.below.le),H.root,H.quiet,?_⟩
  intro t jt td
  rcases le_or_gt t p with tp|pt
  · exact prev _ jt tp
  have next' := (prev p jp le_rfl).next pd
  rcases (Order.add_one_le_of_lt pt).eq_or_lt with eq|lt
  · rwa [←eq]
  rw [td.antisymm (Order.add_one_le_of_lt lt)]
  exact next'.next b

theorem cube_prefix (D : Finset Point) (lo : ∀ x ∈ D, x < J+ω*ω*ω) :
    ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ x ∈ insert J D, f x < J := by
  have lim : IsSuccLimit (J+ω*ω*ω) := Ordinal.isSuccLimit_add _
    (Ordinal.isSuccLimit_mul_right (mul_pos omega0_pos omega0_pos) isSuccLimit_omega0)
  exact H.prefix_of_escape
    (lt_add_of_pos_right _ (mul_pos (mul_pos omega0_pos omega0_pos) omega0_pos))
    ((H.cubic gl).1.trans H.below.le)
    (fun _ h => by simpa only [Order.succ_eq_add_one] using lim.succ_lt h)
    (H.cube_escape gl) D lo

theorem limit_pin (cof : Cofinal J M) (jt : J < t) (tc : t ≤ J+ω*ω*ω) (lim : IsSuccLimit t) :
    UnitPin J t := by
  have step (a) (lt : a < t) : a+1 < t := by
    simpa only [Order.succ_eq_add_one] using lim.succ_lt lt
  apply H.pin_after_gap cof jt (tc.trans_lt ((H.cubic gl).1.trans_lt H.below))
  · intro p jp pt
    obtain ⟨V,lo,g⟩ := (H.cubic gl).2 p jp (pt.trans_le tc)
    exact ⟨V,fun a ha => (lo _ ha).trans_lt (step _ (step _ pt)),g⟩
  · intro a _ eq
    exact absurd eq (step _ ((lt_add_one a).trans_eq eq)).ne
  intro D low
  exact H.cube_prefix gl D (fun a ha => (low _ ha).trans_le tc)

#print axioms cube_escape
#print axioms cube_prefix
#print axioms limit_pin
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

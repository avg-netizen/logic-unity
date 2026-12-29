import LogicUnity.CrossRepo.CodexEClosureAbsorption
import LogicUnity.CrossRepo.DotEAdjacentSpliceFlat
import LogicUnity.CrossRepo.JointPinsClosureOmegaMulTower
import LogicUnity.CrossRepo.DotEAdjacentSpliceRows

/-! ## Barrier -/

/-! An internal cut from a finite family of relative guard tests.
The left endpoint J still reaches M, so the separating point L
need not be a wall in the absolute structure. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

def Active (J : Point) (n : ℕ) (x : ℕ → Point) : Prop :=
  J < x 0 ∨ ∃ i < n, J ≤ x i

def Relative (J L M t : Point) : Prop :=
  ∃ V : Finset Point, J ∈ V ∧ t ∈ V ∧ (∀ z ∈ V, z ≤ L) ∧
    ∀ (F : Finset Point) (f : Point → Point), V ⊆ F → PosMap F f →
      ∀ b ∈ F, J ≤ b → b ≤ M → J ≤ f b → J ≤ f J ∧ t ≤ f t

structure Barrier (J L M : Point) : Prop where
  lt : J < L
  le : L ≤ M
  root : Reach J M
  quiet : ∀ n x y, E n x y → J ≤ y n → y n ≤ M → ∀ i < n, x i < J → x i = y i
  control : ∀ t, J ≤ t → t ≤ L → Relative J L M t

namespace Barrier

variable (B : Barrier J L M)
include B

theorem low_pin (e : E n x y) (lo : L < y n) (hi : y n ≤ M)
    (i : ℕ) (h : i < n) (small : x i ≤ L) : x i = y i := by
  classical
  rcases lt_or_ge (x i) J with l|l
  · exact B.quiet _ _ _ e (B.lt.trans lo).le hi i h l
  refine (e.shape.le _ h.le).eq_or_lt.resolve_right (fun bad => ?_)
  obtain ⟨V,_,hx,bd,test⟩ := B.control _ l small
  have top := e.shape.right i n h le_rfl
  obtain ⟨g,R⟩ := e.respond (insert (y i) V) (by
    intro z hz
    exact (Finset.mem_insert.mp hz).elim (fun e => e.trans_lt top) fun u => (bd _ u).trans_lt lo)
  have pin := R.pin i h.le (Finset.mem_insert_self _ _)
  have up := (test _ _ (Finset.subset_insert _ _) (posMap_of_response R)
    _ (Finset.mem_insert_self _ _) (l.trans bad.le) (top.le.trans hi) (l.trans_eq pin.symm)).2
  exact (up.trans_lt (R.mono _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ _) bad)).ne pin.symm

theorem respond (e : E n x y) (lo : L < y n) (hi : y n ≤ M) (act : Active J n x)
    (F : Finset Point) (lf : ∀ z ∈ F, z < y n) :
    ∃ D : Finset Point, ∃ g, F ⊆ D ∧ J ∈ D ∧ L ∈ D ∧
      Response n x y E E D g ∧ J ≤ g J ∧ L ≤ g L := by
  classical
  obtain ⟨V,jv,lv,bd,test⟩ := B.control L B.lt.le le_rfl
  have low : ∀ z ∈ F ∪ V, z < y n := fun z hz =>
    (Finset.mem_union.mp hz).elim (lf z) fun u => (bd _ u).trans_lt lo
  have j := Finset.mem_union_right F jv
  have l := Finset.mem_union_right F lv
  rcases act with a|⟨i,h,ji⟩
  · obtain ⟨g,R⟩ := e.respond (F ∪ V) low
    exact ⟨_,_,Finset.subset_union_left,j,l,R,test _ _ Finset.subset_union_right
      (posMap_of_response R) J j le_rfl (B.lt.le.trans B.le) (R.fix _ j a).ge⟩
  have top := e.shape.right _ _ h le_rfl
  obtain ⟨g,R⟩ := e.respond (insert (y i) (F ∪ V)) (by
    intro z hz
    exact (Finset.mem_insert.mp hz).elim (fun e => e.trans_lt top) (low z))
  have a : F ∪ V ⊆ insert (y i) (F ∪ V) := Finset.subset_insert _ _
  have pin := R.pin i h.le (Finset.mem_insert_self _ _)
  exact ⟨_,_,Finset.Subset.trans Finset.subset_union_left a,a j,a l,R,
    test _ _ (Finset.Subset.trans Finset.subset_union_right a) (posMap_of_response R)
      _ (Finset.mem_insert_self _ _) (ji.trans (e.shape.le _ h.le)) (top.le.trans hi) (ji.trans_eq pin.symm)⟩

theorem above (e : E n x y) (lo : L < y n) (hi : y n ≤ M) (act : Active J n x) :
    L < x n := by
  obtain ⟨_,_,_,_,l,R,_,up⟩ := B.respond e lo hi act ∅ (by simp)
  exact up.trans_lt (R.bound _ l)

theorem passive (e : E n x y) (lo : L < y n) (hi : y n ≤ M) (ina : ¬Active J n x)
    (s : Shape n (f ∘ x) (f ∘ y)) (g : L < f (y n)) (h : f (y n) ≤ M)
    (same : ∀ a, a ≤ L → f a = a) (high : L < x n → L < f (x n)) :
    E n (f ∘ x) (f ∘ y) := by
  have low (i) (u : i < n) : x i < J := not_le.mp fun a => ina (.inr ⟨i,u,a⟩)
  have fix (i) (u : i < n) : x i = y i := B.quiet _ _ _ e (B.lt.trans lo).le hi _ u (low i u)
  have ry := B.root.lower (B.lt.trans g).le h
  rcases le_or_gt (x n) J with m|m
  · have A := e.weaken (e:=x n) (c:=J) le_rfl m (B.lt.trans lo).le
      (fun i u => (fix i u).symm.trans_lt (low i u)) (.inr rfl)
    have R : Reach (Function.update y n J n) (f (y n)) := by simpa using ry
    refine (A.lift R).congr ?_ ?_
    · intro i u
      rcases u.eq_or_lt with rfl|a
      · simp [same _ (m.trans B.lt.le)]
      simp [Function.update_of_ne a.ne, same _ ((low _ a).trans B.lt).le]
    intro i u
    rcases u.eq_or_lt with rfl|a
    · simp
    have l := (fix i a).symm.trans_lt ((low i a).trans B.lt)
    simp [Function.update_of_ne a.ne,same _ l.le]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact False.elim (ina (.inl m))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine E_of_reach_between s (fun i u => congrArg f (fix i (Nat.lt_succ_of_le u))) ?_ ?_ ry
  · change f (y j) < J
    rw [←fix j (Nat.lt_succ_self _),same _ ((low _ (Nat.lt_succ_self _)).trans B.lt).le]
    exact low _ (Nat.lt_succ_self _)
  change J ≤ f (x (j+1))
  rcases le_or_gt (x (j+1)) L with k|k
  · rw [same _ k]; exact m.le
  exact (B.lt.trans (high k)).le

theorem exchange : ∀ (c : Point) {n : ℕ} {x y : ℕ → Point}, y n = c → E n x y → L < y n → y n ≤ M → Active J n x →
    ∀ {m : ℕ} {u v : ℕ → Point}, Shape m u v → u m = x n → v m = y n → (u 0 ≤ L ∨ u 0 = x 0) →
      (∀ i ≤ m, (u i = v i ∧ v i ≤ L) ∨ ∃ j ≤ n, L < y j ∧ u i = x j ∧ v i = y j) → E m u v := by
  classical
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro n x y yc r py cap act m u v sh ux vy start ent
  have px := B.above r py cap act
  refine unfold_E.mpr ⟨sh, fun F low => ?_⟩
  rw [vy] at low
  obtain ⟨D,f,FF,jD,pV,R,up,pp⟩ := B.respond r py cap act F low
  have hi (z) (hz : z ∈ F) (l : L < z) : L < f z :=
    pp.trans_lt (R.mono L pV z (FF hz) l)
  let g (z : Point) := if z ≤ L then z else f z
  have gl {z} (l : z ≤ L) : g z = z := if_pos l
  have gh {z} (l : L < z) : g z = f z := if_neg l.not_ge
  have mono : ∀ z ∈ F, ∀ w ∈ F, z < w → g z < g w := by
    intro z hz w hw zw
    rcases le_or_gt w L with l | l
    · rwa [gl l, gl (zw.le.trans l)]
    · rcases le_or_gt z L with k | k
      · rw [gl k, gh l]; exact k.trans_lt (hi w hw l)
      · rw [gh k, gh l]; exact R.mono z (FF hz) w (FF hw) zw
  refine ⟨g, mono, ?_, ?_, ?_, ?_⟩
  · intro z hz l
    rcases le_or_gt z L with k | k
    · exact gl k
    · rw [gh k]
      refine R.fix z (FF hz) ?_
      rcases start with h | h
      exacts [absurd (l.trans_le h) k.not_gt, h ▸ l]
  · intro i im hv
    rcases ent i im with ⟨h, l⟩ | ⟨j, jn, l, hu, hv'⟩
    · rw [gl l, h]
    · rw [hv'] at hv ⊢
      rw [gh l, hu]
      exact R.pin j jn (FF hv)
  · intro z hz
    rw [ux]
    rcases le_or_gt z L with k | k
    · rw [gl k]; exact k.trans_lt px
    · rw [gh k]; exact R.bound z (FF hz)
  · intro k a d t inF
    rcases le_or_gt (d k) L with l | l
    · have dl (i) (hk : i ≤ k) : d i ≤ L := by
        rcases hk.eq_or_lt with rfl | h
        exacts [l, (t.shape.right i k h le_rfl).le.trans l]
      exact t.congr (fun i hk => (gl ((t.shape.le i hk).trans (dl i hk))).symm)
        (fun i hk => (gl (dl i hk)).symm)
    · have dk := (inF k le_rfl).2
      have dm := (low _ dk).le.trans cap
      have fm := ((R.bound _ (FF dk)).le.trans (r.shape.le _ le_rfl)).trans cap
      have sh' : Shape k (g ∘ a) (g ∘ d) := shape_map mono t.shape inF
      by_cases ac : Active J k a
      · have pa := B.above t l dm ac
        have t' : E k (f ∘ a) (f ∘ d) := R.keep k a d t fun i hk => ⟨FF (inF i hk).1, FF (inF i hk).2⟩
        have active : Active J k (f ∘ a) := by
          rcases ac with h|⟨i,ik,h⟩
          · exact .inl (up.trans_lt (R.mono _ jD _ (FF (inF 0 (Nat.zero_le _)).1) h))
          right
          refine ⟨i,ik,?_⟩
          change J ≤ f (a i)
          rcases h.eq_or_lt with e|e
          · rwa [←e]
          exact up.trans (R.mono _ jD _ (FF (inF i ik.le).1) e).le
        refine ih (f (d k)) ?_ rfl t' (hi _ dk l) fm active sh' (gh pa) (gh l) ?_ ?_
        · rw [← yc]
          exact (R.bound _ (FF dk)).trans_le (r.shape.le n le_rfl)
        · rcases le_or_gt (a 0) L with h | h
          · exact .inl (by simpa [Function.comp, gl h] using h)
          · exact .inr (gh h)
        intro i hk
        rcases le_or_gt (a i) L with h|h
        · have eq := B.low_pin t l dm i (hk.lt_of_ne (fun e => pa.not_ge (e ▸ h))) h
          refine .inl ⟨congrArg g eq, ?_⟩
          change g (d i) ≤ L
          rw [gl (eq ▸ h)]; exact eq ▸ h
        · have h' := h.trans_le (t.shape.le i hk)
          exact .inr ⟨i,hk,hi _ (inF i hk).2 h',gh h,gh h'⟩
      exact B.passive t l dm ac sh' (by rw [gh l]; exact hi _ dk l)
        (by rw [gh l]; exact fm) (fun _ h => gl h) fun h => by
          rw [gh h]; exact hi _ (inF k le_rfl).1 h

theorem tail {a d : ℕ → Point} (t : E k a d) (Dk : L < d k) (cap : d k ≤ M) (act : Active J k a) :
    ∃ j ≤ k, (∀ i < j, a i ≤ L ∧ a i = d i) ∧ (∀ i, j ≤ i → i ≤ k → L < a i) ∧
      E (k - j + 1) (cons L fun i => a (j + i)) (cons L fun i => d (j + i)) := by
  classical
  have top := B.above t Dk cap act
  have sp := B.low_pin t Dk cap
  have ex : ∃ i, L < a i := ⟨k, top⟩
  have jk : Nat.find ex ≤ k := Nat.find_min' ex top
  set j := Nat.find ex with hj
  have lo : ∀ i < j, a i ≤ L := fun i hi => not_lt.mp (Nat.find_min ex hi)
  have hi : ∀ i, j ≤ i → i ≤ k → L < a i := fun i ji ik => by
    rcases ji.eq_or_lt with h | h
    · rw [← h]; exact Nat.find_spec ex
    · exact (Nat.find_spec ex).trans (t.shape.left j i h ik)
  have e : j + (k - j) = k := by omega
  refine ⟨j, jk, fun i h => ⟨lo i h, sp i (by omega) (lo i h)⟩, hi, ?_⟩
  refine B.exchange _ rfl t Dk cap act ⟨?_, ?_, ?_⟩ (by simp [cons, e]) (by simp [cons, e])
    (.inl le_rfl) ?_
  · intro r s rs sk
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rcases r with _ | r
    · exact hi _ (by omega) (by omega)
    · exact t.shape.left _ _ (by omega) (by omega)
  · intro r s rs sk
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rcases r with _ | r
    · exact (hi _ (by omega) (by omega)).trans_le (t.shape.le _ (by omega))
    · exact t.shape.right _ _ (by omega) (by omega)
  · rintro (_ | r) rk
    · exact le_rfl
    · exact t.shape.le _ (by omega)
  · rintro (_ | r) rk
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨j + r, by omega,
        (hi _ (by omega) (by omega)).trans_le (t.shape.le _ (by omega)), rfl, rfl⟩

theorem read (I : Local L (v k)) (ym : L+v k ≤ M)
    (e : E k (fun i => L+u i) (fun i => L+v i)) (nz : k = 0 → 0 < u 0) :
    E k u v := by
  classical
  have s : Shape k u v := ⟨fun i j h l => (add_lt_add_iff_left L).mp (e.shape.left _ _ h l),
    fun i j h l => (add_lt_add_iff_left L).mp (e.shape.right _ _ h l),
    fun i h => (add_le_add_iff_left L).mp (e.shape.le _ h)⟩
  have ex : 0 < u k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact nz rfl
    exact zero_le.trans_lt (s.left 0 k h le_rfl)
  have vl := ex.trans_le (s.le _ le_rfl)
  refine unfold_E.mpr ⟨s,fun F lo => ?_⟩
  let G := insert (0 : Point) F
  have G0 : 0 ∈ G := Finset.mem_insert_self _ _
  have inc : F ⊆ G := Finset.subset_insert _ _
  have gl : ∀ t ∈ G, t < v k := by
    intro t ht
    exact (Finset.mem_insert.mp ht).elim (fun a => a.trans_lt vl) (lo _)
  let H := G.image (L + ·)
  have gh : ∀ t ∈ H, t < L+v k := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact add_lt_add_right (gl p hp) L
  have hl : L ∈ H := by simpa only [add_zero] using Finset.mem_image_of_mem (L + ·) G0
  obtain ⟨D,g,sub,_,_,R,_,lg⟩ := B.respond e (lt_add_of_pos_right L vl) ym
    (.inl (B.lt.trans_le le_self_add)) H gh
  have inn {t} (h : t ∈ G) : L+t ∈ H := Finset.mem_image_of_mem _ h
  have bound (t) (h : t ∈ G) : g (L+t) < L+u k := R.bound _ (sub (inn h))
  let p := fun t => g (L+t)-L
  have pm : PosMap G p := subtract_map I ((posMap_of_response R).sub sub) lg G0 gl
    fun t h => (bound t h).trans_le (add_le_add_right (s.le _ le_rfl) L)
  refine ⟨p,(pm.sub inc).mono,?_,?_,?_,(pm.sub inc).keep⟩
  · intro t ht lt
    have a := R.fix _ (sub (inn (inc ht))) (add_lt_add_right lt L)
    simp [p,a]
  · intro i hi hy
    have a := R.pin i hi (sub (inn (inc hy)))
    simp [p,a]
  intro t ht
  have up : L ≤ g (L+t) := by
    rcases (zero_le : 0 ≤ t).eq_or_lt with e|e
    · rwa [←e,add_zero]
    exact lg.trans (R.mono _ (sub hl) _ (sub (inn (inc ht))) (lt_add_of_pos_right L e)).le
  exact sub_lt up (bound _ (inc ht))

theorem paste (I : Local L r) (bound : ∀ t ∈ F, t < L+r)
    (top : ∀ t ∈ F, t ≤ M) (mem : L ∈ F)
    (P : PosMap (part L F) f) (zero : f 0 = 0)
    (range : ∀ t ∈ part L F, f t < r)
    (out : ∀ t ∈ part L F, L+f t ≤ M) :
    PosMap F (glueAt L f) := by
  classical
  let g := glueAt L f
  have mono := glue_mono P
  have zmem : (0 : Point) ∈ part L F := by simpa using mem_part mem (le_refl L)
  have same : g L = L := glue_lo le_rfl zero
  have small {t} (h : t ≤ L) : g t = t := glue_lo h zero
  have high {t} (h : t ∈ F) (l : L < t) : L < g t :=
    same.ge.trans_lt (mono _ mem _ h l)
  refine ⟨mono,?_⟩
  intro n x y e t
  have s : Shape n (g ∘ x) (g ∘ y) := shape_map mono e.shape t
  have ym := top _ (t n le_rfl).2
  have yn := bound _ (t n le_rfl).2
  have yb (i) (h : i ≤ n) : y i ≤ y n :=
    h.eq_or_lt.elim (fun a => a ▸ le_rfl) (fun l => (e.shape.right _ _ l le_rfl).le)
  rcases le_or_gt (y n) L with yl|ly
  · exact e.congr (fun i h => (small ((e.shape.le _ h).trans ((yb i h).trans yl))).symm)
      fun i h => (small ((yb i h).trans yl)).symm
  have gy := high (t n le_rfl).2 ly
  have gy' : g (y n) ≤ M := by
    rw [show g (y n) = L + f (y n-L) from glue_hi ly.le]
    exact out _ (mem_part (t n le_rfl).2 ly.le)
  by_cases act : Active J n x
  · obtain ⟨j,jn,pre,post,tail⟩ := B.tail e ly ym act
    let X := cons L (fun i => x (j+i))
    let Y := cons L (fun i => y (j+i))
    let k := n-j+1
    have last : j + (n-j) = n := by omega
    have xk : X k = x n := congrArg x last
    have yk : Y k = y n := congrArg y last
    have lx : ∀ i ≤ k, L ≤ X i ∧ X i ∈ F ∧ Y i ∈ F := by
      rintro (_|i) h
      · exact ⟨le_rfl,mem,mem⟩
      exact ⟨(post (j+i) (by omega) (by omega)).le,t (j+i) (by omega)⟩
    have full : E k (g ∘ X) (g ∘ Y) := by
      have old : E k X Y := tail
      have hb (i) (h : i ≤ k) := (lx i h).1.trans (old.shape.le _ h)
      have low := sub_lt (hb _ le_rfl) (bound _ (lx _ le_rfl).2.2)
      have raw := (I k (fun i => X i-L) (fun i => Y i-L) low).2
        (old.congr (fun i h => (add_sub (lx i h).1).symm) (fun i h => (add_sub (hb i h)).symm))
        (by omega)
      have image := P.keep k _ _ raw (fun i h => ⟨mem_part (lx i h).2.1 (lx i h).1,
        mem_part (lx i h).2.2 (hb i h)⟩)
      exact ((I k _ _ (range _ (mem_part (lx k le_rfl).2.2 (hb _ le_rfl)))).1 image).congr
        (fun i h => (glue_hi (f:=f) (lx i h).1).symm) (fun i h => (glue_hi (f:=f) (hb i h)).symm)
    have top : L < g (Y k) := yk.symm ▸ gy
    by_cases h0 : L < x 0
    · have j0 : j = 0 := by
        by_contra q
        exact h0.not_ge (pre 0 (Nat.pos_of_ne_zero q)).1
      -- With no lower prefix use the original high row to retain its fixed parameter.
      have l (i) (h : i ≤ n) := (post i (by omega) h).le
      have hb (i) (h : i ≤ n) := (l i h).trans (e.shape.le _ h)
      have low := sub_lt (hb _ le_rfl) yn
      have raw := (I n (fun i => x i-L) (fun i => y i-L) low).2
        (e.congr (fun i h => (add_sub (l i h)).symm) (fun i h => (add_sub (hb i h)).symm))
        (fun _ => (add_lt_add_iff_left L).mp (by rw [add_zero,add_sub h0.le]; exact h0))
      have image := P.keep n _ _ raw (fun i h => ⟨mem_part (t i h).1 (l i h),mem_part (t i h).2 (hb i h)⟩)
      exact ((I n _ _ (range _ (mem_part (t n le_rfl).2 (hb _ le_rfl)))).1 image).congr
        (fun i h => (glue_hi (f:=f) (l i h)).symm) (fun i h => (glue_hi (f:=f) (hb i h)).symm)
    have x0 := le_of_not_gt h0
    have fo : J < (g ∘ X) 0 := B.lt.trans_eq same.symm
    refine B.exchange _ rfl full top (by change g (Y k) ≤ M; rw [yk]; exact gy') (.inl fo)
      s (congrArg g xk.symm) (congrArg g yk.symm) (.inl ((small x0).le.trans x0)) ?_
    intro i h
    rcases lt_or_ge i j with a|a
    · obtain ⟨l,eq⟩ := pre i a
      exact .inl ⟨congrArg g eq,(small (eq ▸ l)).le.trans (eq ▸ l)⟩
    have a' : j + (i-j) = i := by omega
    refine .inr ⟨i-j+1,by omega,?_,?_,?_⟩
    · change L < g (y (j+(i-j)))
      rw [a']
      exact high (t i h).2 ((post i a h).trans_le (e.shape.le _ h))
    · exact congrArg g (congrArg x a'.symm)
    exact congrArg g (congrArg y a'.symm)
  exact B.passive e ly ym act s gy gy' (fun _ h => small h) (high (t n le_rfl).1)

theorem lift_high (I : Local L (v k)) (ym : L+v k ≤ M)
    (e : E k u v) : E k (fun i => L+u i) (fun i => L+v i) := by
  classical
  have s : Shape k (fun i => L+u i) (fun i => L+v i) :=
    ⟨fun i j h l => add_lt_add_right (e.shape.left _ _ h l) L,
     fun i j h l => add_lt_add_right (e.shape.right _ _ h l) L,
     fun i h => add_le_add_right (e.shape.le _ h) L⟩
  rcases (zero_le : 0 ≤ v k).eq_or_lt with z|z
  · have k0 : k = 0 := by
      by_contra no
      exact (e.shape.right 0 k (Nat.pos_of_ne_zero no) le_rfl).not_ge (z.ge.trans zero_le)
    subst k
    have eq := le_antisymm (e.shape.le 0 le_rfl) (z.ge.trans zero_le)
    exact (E.refl s.left).congr (fun _ _ => rfl) (by
      intro i hi; obtain rfl : i = 0 := by omega
      exact congrArg (L+·) eq)
  refine unfold_E.mpr ⟨s,fun F lo => ?_⟩
  let D := insert L F
  have inc : F ⊆ D := Finset.subset_insert _ _
  have hL : L ∈ D := Finset.mem_insert_self _ _
  have h0 : 0 ∈ part L D := by simpa using mem_part hL (le_refl L)
  have low : ∀ t ∈ D, t < L+v k := by
    intro t ht
    exact (Finset.mem_insert.mp ht).elim (fun a => a.trans_lt (lt_add_of_pos_right L z)) (lo _)
  have lim : ∀ t ∈ part L D, t < v k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,al⟩ := Finset.mem_filter.mp ha
    exact sub_lt al (low _ ha)
  obtain ⟨f,R⟩ := e.respond (part L D) lim
  have f0 : f 0 = 0 := by
    rcases (zero_le : 0 ≤ u 0).eq_or_lt with p|p
    · have v0 : v 0 = 0 := by
        by_contra h
        have h' : 0 < v k := z
        exact h (((strongWall_zero.wall.split e h').2 0 (Nat.zero_le _) p.ge).symm.trans p.symm)
      have a := R.pin 0 (Nat.zero_le _) (by rwa [v0])
      rwa [v0,←p] at a
    exact R.fix 0 h0 p
  have bd (t) (ht : t ∈ part L D) := (R.bound _ ht).trans_le (e.shape.le _ le_rfl)
  have pos := (B.paste I low (fun a ha => (low _ ha).le.trans ym) hL
    (posMap_of_response R) f0 bd (fun t ht => (add_lt_add_right (bd t ht) L).le.trans ym)).sub inc
  refine ⟨glueAt L f,pos.mono,?_,?_,?_,pos.keep⟩
  · intro t ht lt
    rcases lt_or_ge t L with a|a
    · exact glue_lo a.le f0
    rw [glue_hi a,R.fix _ (mem_part (inc ht) a) (sub_lt a lt),add_sub a]
  · intro i hi hy
    have h := mem_part (inc hy) (show L ≤ L+v i from le_self_add)
    rw [offset_cancel] at h
    change glueAt L f (L+v i) = L+u i
    rw [glue_hi le_self_add,offset_cancel,R.pin _ hi h]
  intro t ht
  change glueAt L f t < L+u k
  rcases lt_or_ge t L with a|a
  · rw [glue_lo a.le f0]
    exact a.trans_le le_self_add
  rw [glue_hi a]
  exact add_lt_add_right (R.bound _ (mem_part (inc ht) a)) L

theorem local_rows (rm : ∀ a < r, L+a ≤ M) : Local L r := by
  suffices T : ∀ b : Point, L+b ≤ M → Local L b ∧
      ∀ k (u v : ℕ → Point), v k = b →
      (E k u v → E k (fun i => L + u i) (fun i => L + v i)) ∧
      (E k (fun i => L + u i) (fun i => L + v i) → (k = 0 → 0 < u 0) → E k u v) from
    fun k u v h => (T _ (rm _ h)).2 k u v rfl
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro h
    have i : Local L b := fun k u v a => (ih _ a ((add_lt_add_right a L).le.trans h)).2 k u v rfl
    refine ⟨i,?_⟩
    rintro k u v rfl
    exact ⟨B.lift_high i h,B.read i h⟩

theorem offset (vm : L+v k ≤ M) (h : k = 0 → 0 < u 0) :
    E k (fun i => L + u i) (fun i => L + v i) ↔ E k u v := by
  have I : Local L (v k) := B.local_rows (fun a ha => (add_lt_add_right ha L).le.trans vm)
  exact ⟨fun e => B.read I vm e h, B.lift_high I vm⟩

#print axioms offset
end Barrier
end LogicUnity.CrossRepo.CodexEClosure

/-! ## After -/

namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

namespace Barrier

theorem through (B : Barrier J L (L+r)) : Local L (r+1) :=
  B.local_rows (fun _ h => add_le_add_right (Order.le_of_lt_add_one h) L)

theorem down_guard (B : Barrier J L (L+r)) (G : Guard (L+r) (L+r)) :
    Guard r r := by
  classical
  obtain ⟨V,hv,lo,gd⟩ := G
  let D := insert L V
  have incl : V ⊆ D := Finset.subset_insert _ _
  have ld : L ∈ D := Finset.mem_insert_self _ _
  have top : ∀ t ∈ D, t ≤ L+r := by
    intro t ht
    exact (Finset.mem_insert.mp ht).elim (fun e => e.le.trans le_self_add) (lo _)
  have hl : ∀ t ∈ part L D, t ≤ r := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact Ordinal.sub_le.mpr (top _ (Finset.mem_filter.mp hp).1)
  have m0 : 0 ∈ part L D := by simpa using mem_part ld (le_refl L)
  have ha : r ∈ part L D := by
    simpa using mem_part (incl hv) (show L ≤ L+r from le_self_add)
  refine ⟨_,ha,hl,fun f p => ?_⟩
  by_contra! lt
  have q := reset_pos p m0
  have bd : ∀ t ∈ part L D, reset f t ≤ r := by
    intro t ht
    have u : reset f r ≤ r := by unfold reset; split; exact zero_le; exact lt.le
    rcases (hl t ht).eq_or_lt with rfl|h
    exacts [u,(q.mono _ ht _ ha h).le.trans u]
  have pos := B.paste B.through
    (fun t ht => (top _ ht).trans_lt (add_lt_add_right (lt_add_one _) L)) top ld q
    (by simp [reset]) (fun t ht => (bd _ ht).trans_lt (lt_add_one _))
    (fun t ht => add_le_add_right (bd _ ht) L)
  have ng := gd _ (pos.sub incl)
  rw [glue_hi le_self_add,offset_cancel,add_le_add_iff_left] at ng
  rw [reset,if_neg (zero_le.trans_lt lt).ne'] at ng
  exact lt.not_ge ng

theorem guarded (B : Barrier J L M) (G : Guard M M) {t : Point}
    (jt : J ≤ t) (tl : t ≤ L) : Guard M t := by
  classical
  obtain ⟨D,jd,td,low,test⟩ := B.control _ jt tl
  obtain ⟨V,mv,lo,gd⟩ := G
  refine ⟨D ∪ V,Finset.mem_union_left _ td,?_,fun f p => ?_⟩
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (fun h => (low a h).trans B.le) (lo _)
  have jm := B.lt.le.trans B.le
  exact (test _ _ Finset.subset_union_left p M (Finset.mem_union_right _ mv) jm le_rfl
    (jm.trans (gd _ (p.sub Finset.subset_union_right)))).2

theorem up_guard (B : Barrier J L (L+r)) (stop : ¬Reach J (L+r+1))
    (G : Guard (L+r) (L+r)) (g : Guard r a) : Guard (L+r) (L+a) := by
  classical
  have gl := B.guarded G B.lt.le le_rfl
  have gj := B.guarded G le_rfl B.lt.le
  obtain ⟨V,hv,lo,gd⟩ := g
  obtain ⟨H,hl,lw,fix⟩ := gl
  let D := insert (0 : Point) V
  have inc : V ⊆ D := Finset.subset_insert _ _
  have dz : 0 ∈ D := Finset.mem_insert_self _ _
  have low : ∀ t ∈ D, t ≤ r := fun t ht =>
    (Finset.mem_insert.mp ht).elim (fun e => e.le.trans zero_le) (lo _)
  let F := D.image (L+·) ∪ H
  have bd : ∀ t ∈ F, t ≤ L+r := by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      exact add_le_add_right (low _ hs) L
    exact lw _ h
  rcases (add_le_add_right (lo _ hv) L).eq_or_lt with eq|lt
  · rwa [eq]
  by_contra bad
  obtain ⟨f,P,down⟩ := JointPinsClosureSelfGuardedWalls.unguarded_bounded
    B.root stop gj G (B.lt.trans_le le_self_add) lt bad bd
  have mem {t} (h : t ∈ D) : L+t ∈ F := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have lf := fix _ (P.pos.sub Finset.subset_union_right)
  have q := subtract_map B.through (P.pos.sub Finset.subset_union_left) lf dz
    (fun _ h => (low _ h).trans_lt (lt_add_one _)) (fun _ h =>
      (P.bound _ (mem h)).trans_lt (add_lt_add_right (lt_add_one r) L))
  have ng : a ≤ f (L+a)-L := gd _ (q.sub inc)
  have up : L ≤ f (L+a) := by
    rcases (le_self_add : L ≤ L+a).eq_or_lt with e|e
    · rwa [←e]
    exact lf.trans (P.pos.mono _ (Finset.mem_union_right _ hl) _ (mem (inc hv)) e).le
  exact down.not_ge ((add_le_add_right ng L).trans_eq (add_sub up))

theorem absorb (B : Barrier J L M) (stop : ¬Reach J (M+1))
    (gm : Guard M M) (early : ∀ t < M, Guard t t → StrongWall t)
    {y : Point} (jy : J ≤ y) (ym : y < M)
    (ny : ¬Guard M y) (g : ∀ t < y, Guard M t) :
    L+y = y ∧ L+M = M ∧ L * ω ≤ y := by
  have ly : L < y := lt_of_not_ge fun l => ny (B.guarded gm jy l)
  have eq := add_sub B.le
  have B' : Barrier J L (L+(M-L)) := by rw [eq]; exact B
  have gm' : Guard (L+(M-L)) (L+(M-L)) := by rw [eq]; exact gm
  have raw := B'.down_guard gm'
  have sm : M-L = M := by
    have le : M-L ≤ M := Ordinal.sub_le.mpr le_add_self
    refine le.eq_or_lt.resolve_right (fun lt => ?_)
    have sw := early _ lt raw
    apply ny
    have yr : y-L ≤ M-L := Ordinal.sub_le.mpr (ym.le.trans_eq eq.symm)
    have image := B'.up_guard (by rwa [eq]) gm' (sw _ yr)
    rwa [eq,add_sub ly.le] at image
  have sy : y-L = y := by
    have le : y-L ≤ y := Ordinal.sub_le.mpr le_add_self
    refine le.eq_or_lt.resolve_right (fun lt => ?_)
    apply ny
    have image := B'.up_guard (by rwa [eq]) gm'
      (show Guard (M-L) (y-L) from by rw [sm]; exact g _ lt)
    rwa [eq,add_sub ly.le] at image
  have ay : L+y = y := by simpa only [sy] using add_sub ly.le
  exact ⟨ay, by simpa only [sm] using eq,omega_mul_bound (zero_le.trans_lt B.lt) ay⟩

#print axioms absorb
end Barrier
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Cut -/

/-! Finite tests above a quiet cut, without an incoming reach hypothesis. -/
namespace LogicUnity.CrossRepo.CodexEClosureCut

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (flatPin)
open CodexEClosure (reset reset_pos)
open DotEAdjacentSplice (SameRoofFlat reach_succ_of_same_roof_flat)
open JointPinsClosureOmegaMulTower (add_omega_le_of_reach)
open scoped Ordinal

abbrev O := Ordinal.{0}
variable {K m p a b t : O} {n : ℕ} {x y : ℕ → O} {F : Finset O} {f : O → O}

/-- Proper pins below the cut remain fixed for all roofs in the interval. -/
def Quiet (K m : O) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → O), E n x y → K ≤ y n → y n ≤ m →
    ∀ i < n, x i < K → x i = y i

/-- A finite test ensures that the image of p stays above the cut. -/
def Forces (K p : O) (n : ℕ) (x y : ℕ → O) : Prop :=
  ∃ D : Finset O, (∀ z ∈ D, z < y n) ∧
    ∀ G : Finset O, D ⊆ G → ∀ f, Response n x y E E G f → K ≤ f p

theorem Quiet.lower (Q : Quiet K m) (P : PosMap F f) (low : ∀ z ∈ F, z ≤ p)
    (small : ∀ z ∈ F, z < p → f z < K) (high : K ≤ f p) (bd : f p ≤ m) :
    PosMap F (Function.update f p K) := by
  classical
  let g := Function.update f p K
  have eq (z : O) (h : z < p) : g z = f z := Function.update_of_ne h.ne _ _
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
        exact Q k _ _ h (by simpa [top] using high) (by simpa [top] using bd)
          i hi (small _ (mem i hi.le).1 (ub _ hi))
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

theorem Quiet.marker (Q : Quiet K m) (pos : 0 < K) (kp : K < p)
    (compression : ∀ G : Finset O, (∀ z ∈ G, z ≤ p) → ∃ f, PosMap G f ∧
      K ≤ f p ∧ f p ≤ m ∧ ∀ z ∈ G, z < p → f z < K) :
    E 2 (flatPin 0 K (K+1)) (flatPin 0 p (p+1)) := by
  classical
  have pp := pos.trans kp
  have sh : Shape 2 (flatPin 0 K (K+1)) (flatPin 0 p (p+1)) := by
    constructor
    · intro i j ij hj
      interval_cases j <;> interval_cases i <;> simp [flatPin,cons,pos,pos.trans (lt_add_one K)]
    · intro i j ij hj
      interval_cases j <;> interval_cases i <;> simp [flatPin,cons,pp,pp.trans (lt_add_one p)]
    · intro i hi
      interval_cases i <;> simp [flatPin,cons,kp.le,add_le_add_left kp.le (1 : O)]
  refine unfold_E.mpr ⟨sh,fun D low => ?_⟩
  have dl (z) (hz : z ∈ D) : z ≤ p := Order.le_of_lt_add_one (low _ hz)
  let G := insert (0 : O) (insert p D)
  have zG : 0 ∈ G := by simp [G]
  have sub : D ⊆ G := by intro z hz; simp [G,hz]
  have gl : ∀ z ∈ G, z ≤ p := by
    intro z hz
    simp only [G,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|hz
    exacts [zero_le,le_rfl,dl _ hz]
  obtain ⟨f,P,hi,bd,sm⟩ := compression G gl
  let g := reset (Function.update f p K)
  have pm : PosMap D g := (reset_pos (Q.lower P gl sm hi bd) zG).sub sub
  have gp : g p = K := by simp [g,reset,pp.ne']
  have gz : g 0 = 0 := by simp [g,reset]
  refine ⟨g,pm.mono,fun _ _ h => False.elim ((not_lt_of_ge zero_le) h),?_,?_,pm.keep⟩
  · intro i hi ht
    interval_cases i
    · exact gz
    · exact gp
    · exact ((lt_irrefl _) (low _ ht)).elim
  · intro z hz
    change g z < K + 1
    rcases (dl _ hz).eq_or_lt with rfl|lt
    · rw [gp]; exact lt_add_one _
    · have u : g z < K := by
        simp only [g,reset,Function.update_of_ne lt.ne]
        split
        exacts [pos,sm _ (sub hz) lt]
      exact u.trans (lt_add_one _)

/-- The least testable point is the cut itself. Otherwise its compression row
is a test on which a pin below the cut moves. -/
theorem Quiet.force_of (Q : Quiet K m) (pos : 0 < K) (e : E n x y) (ym : y n ≤ m)
    (kp : K ≤ p) (gap : p+1 < y n) (forced : Forces K p n x y) : Forces K K n x y := by
  classical
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    rcases kp.eq_or_lt with rfl|kp
    · exact forced
    by_contra no
    have pn := (lt_add_one p).trans gap
    have kn := kp.trans pn
    have compress (G : Finset O) (gl : ∀ z ∈ G, z < y n) :
        ∃ f, PosMap G f ∧ K ≤ f p ∧ (∀ z ∈ G, f z ≤ m) ∧
          ∀ z ∈ G, z < p → f z < K := by
      obtain ⟨D,dl,test⟩ := forced
      let H := insert K (G.filter (· < p))
      have kh : K ∈ H := Finset.mem_insert_self _ _
      have ne : H.Nonempty := ⟨_,kh⟩
      let t := H.max' ne
      have kt : K ≤ t := H.le_max' _ kh
      have tp : t < p := by
        have tm : t ∈ H := H.max'_mem ne
        rcases Finset.mem_insert.mp tm with eq|mem
        exacts [eq.trans_lt kp,(Finset.mem_filter.mp mem).2]
      have ng : ¬ Forces K t n x y := fun h =>
        no (ih t tp kt ((Order.add_one_le_of_lt tp).trans_lt pn) h)
      let V := insert t (D ∪ G)
      have vl : ∀ z ∈ V, z < y n := by
        intro z hz
        simp only [V,Finset.mem_insert,Finset.mem_union] at hz
        rcases hz with rfl|h|h
        exacts [tp.trans pn,dl _ h,gl _ h]
      unfold Forces at ng
      push Not at ng
      obtain ⟨W,sub,f,r,ft⟩ := ng V vl
      have dg : D ⊆ W := fun z hz => sub (by simp [V,hz])
      have gg : G ⊆ W := fun z hz => sub (by simp [V,hz])
      have tw : t ∈ W := sub (Finset.mem_insert_self _ _)
      refine ⟨f,(posMap_of_response r).sub gg,test W dg f r,
        fun z hz => (r.bound _ (gg hz)).le.trans ((e.shape.le _ le_rfl).trans ym),?_⟩
      intro z hz zp
      have zt : z ≤ t := H.le_max' _ (by simp [H,hz,zp])
      rcases zt.eq_or_lt with rfl|lt
      exacts [ft,(r.mono _ (gg hz) _ tw lt).trans ft]
    have mark := Q.marker pos kp (by
      intro G gl
      let A := insert p G
      have al : ∀ z ∈ A, z < y n := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        exacts [pn,(gl _ hz).trans_lt pn]
      obtain ⟨f,P,hi,bd,lo⟩ := compress A al
      have sub : G ⊆ A := Finset.subset_insert _ _
      exact ⟨f,P.sub sub,hi,bd _ (Finset.mem_insert_self _ _),fun z hz => lo z (sub hz)⟩)
    let A : Finset O := {0,K,K+1,p,p+1}
    have al : ∀ z ∈ A, z < y n := by
      simp [A,pos.trans kn,kn,(Order.add_one_le_of_lt kp).trans_lt pn,pn,gap]
    obtain ⟨f,P,hi,bd,lo⟩ := compress A al
    have v := P.keep _ _ _ mark (by
      intro i hi
      interval_cases i <;> simp [A,flatPin,cons])
    have fp := P.mono p (by simp [A]) (p+1) (by simp [A]) (lt_add_one _)
    have fk := lo K (by simp [A]) kp
    have bad : f K = f p := Q 2 _ _ v (hi.trans fp.le)
      (bd (p+1) (by simp [A])) 1 (by decide) fk
    exact fk.not_ge (hi.trans_eq bad.symm)

theorem Quiet.force (Q : Quiet K m) (pos : 0 < K) (e : E n x y) (ym : y n ≤ m)
    {i : ℕ} (hi : i < n) (kx : K ≤ x i) (gap : y i+1 < y n) :
    Forces K K n x y := by
  refine Q.force_of pos e ym (kx.trans (e.shape.le i hi.le)) gap ?_
  refine ⟨{y i},by simp [e.shape.right i n hi le_rfl],fun G sub f r => ?_⟩
  exact kx.trans_eq (r.pin i hi.le (sub (by simp))).symm

/-- Relative control of t needs tests through its successor only. -/
def Control (K t : O) : Prop := ∃ V : Finset O, (∀ z ∈ V, z ≤ t+1) ∧
  ∀ f, PosMap V f → K ≤ f K → t ≤ f t

theorem Control.guard (G : Guard m K) (C : Control K t) (tm : t < m) :
    Guard m t := by
  classical
  obtain ⟨D,kD,dl,g⟩ := G
  obtain ⟨V,vl,c⟩ := C
  let H := insert t (D ∪ V)
  refine ⟨H,by simp [H],?_,fun f P => ?_⟩
  · intro z hz
    simp only [H,Finset.mem_insert,Finset.mem_union] at hz
    rcases hz with rfl|h|h
    exacts [tm.le,dl _ h,(vl _ h).trans (Order.add_one_le_of_lt tm)]
  · exact c f (P.sub (by intro z hz; simp [H,hz])) (g f (P.sub (by intro z hz; simp [H,hz])))

theorem Control.fixed (e : E n x y)
    {i : ℕ} (hi : i < n) (forced : Forces K K n x y)
    (C : Control K (x i)) : x i = y i := by
  classical
  rcases (e.shape.le _ hi.le).eq_or_lt with eq|lt
  · exact eq
  obtain ⟨D,dl,test⟩ := forced
  obtain ⟨V,vl,c⟩ := C
  let G := insert (x i) (insert (y i) (D ∪ V))
  have yn := e.shape.right _ _ hi le_rfl
  obtain ⟨f,r⟩ := e.respond G (by
    intro z hz
    simp only [G,Finset.mem_insert,Finset.mem_union] at hz
    rcases hz with rfl|rfl|h|h
    exacts [lt.trans yn,yn,dl _ h,((vl _ h).trans (Order.add_one_le_of_lt lt)).trans_lt yn])
  have kk := test G (by intro z hz; simp [G,hz]) f r
  have xx := c f ((posMap_of_response r).sub (by intro z hz; simp [G,hz])) kk
  exact ((r.mono _ (by simp [G]) _ (by simp [G]) lt).not_ge
    ((r.pin _ hi.le (by simp [G])).le.trans xx)).elim

theorem Quiet.fixed (Q : Quiet K m) (pos : 0 < K) (e : E n x y) (ym : y n ≤ m)
    {i : ℕ} (hi : i < n) (kx : K ≤ x i) (gap : y i+1 < y n)
    (C : Control K (x i)) : x i = y i :=
  Control.fixed e hi (Q.force pos e ym hi kx gap) C

/-- Once the source is controlled, movement is possible only as the final
proper pin. Every such movement entails the same width-two test at the cut. -/
theorem Quiet.movement (Q : Quiet K m) (pos : 0 < K) (e : E n x y) (ym : y n ≤ m)
    {i : ℕ} (hi : i < n) (kx : K ≤ x i) (lt : x i < y i) (C : Control K (x i)) :
    y i+1 = y n ∧ (∀ j < i, x j < K) ∧
    E 2 (flatPin 0 K (K+1)) (flatPin 0 (y i) (y i+1)) := by
  classical
  have no : ¬ Forces K K n x y := fun h => lt.ne (Control.fixed e hi h C)
  have yn := e.shape.right _ _ hi le_rfl
  have ky := kx.trans_lt lt
  refine ⟨(Order.add_one_le_of_lt yn).eq_of_not_lt (fun h => no (Q.force pos e ym hi kx h)),?_,
    Q.marker pos ky ?_⟩
  · intro j ji
    exact lt_of_not_ge fun h => no (Q.force pos e ym (ji.trans hi) h
      ((Order.add_one_le_of_lt (e.shape.right _ _ ji hi.le)).trans_lt yn))
  intro G gl
  let H := insert K (G.filter (· < y i))
  have kh : K ∈ H := Finset.mem_insert_self _ _
  have ne : H.Nonempty := ⟨_,kh⟩
  let t := H.max' ne
  have kt : K ≤ t := H.le_max' _ kh
  have ty : t < y i := by
    have tm : t ∈ H := H.max'_mem ne
    rcases Finset.mem_insert.mp tm with eq|mem
    exacts [eq.trans_lt ky,(Finset.mem_filter.mp mem).2]
  have ng : ¬ Forces K t n x y := fun h =>
    no (Q.force_of pos e ym kt ((Order.add_one_le_of_lt ty).trans_lt yn) h)
  let V := insert t (insert (y i) G)
  have vl : ∀ z ∈ V, z < y n := by
    intro z hz
    simp only [V,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|h
    exacts [ty.trans yn,yn,(gl _ h).trans_lt yn]
  unfold Forces at ng
  push Not at ng
  obtain ⟨W,sub,f,r,ft⟩ := ng V vl
  have gg : G ⊆ W := fun z hz => sub (by simp [V,hz])
  have tw : t ∈ W := sub (Finset.mem_insert_self _ _)
  have pin := r.pin i hi.le (sub (by simp [V]))
  refine ⟨f,(posMap_of_response r).sub gg,kx.trans_eq pin.symm,
    pin.le.trans ((lt.trans yn).le.trans ym),?_⟩
  intro z hz zp
  have zt : z ≤ t := H.le_max' _ (by simp [H,hz,zp])
  rcases zt.eq_or_lt with rfl|lt
  exacts [ft,(r.mono _ (gg hz) _ tw lt).trans ft]

theorem Control.step (C : Control K t) : Control K (t+1) := by
  classical
  obtain ⟨V,vl,c⟩ := C
  let H := insert t (insert (t+1) V)
  refine ⟨H,?_,fun f P k => ?_⟩
  · intro z hz
    apply le_trans _ (lt_add_one _).le
    simp only [H,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|h
    exacts [(lt_add_one _).le,le_rfl,vl _ h]
  · have tt := c f (P.sub (by intro z hz; simp [H,hz])) k
    exact Order.add_one_le_of_lt (tt.trans_lt
      (P.mono _ (by simp [H]) _ (by simp [H]) (lt_add_one t)))

theorem Control.nat (C : Control K t) (i : ℕ) : Control K (t+(i : O)) := by
  induction i with
  | zero => simpa using C
  | succ i ih => rw [Nat.cast_succ,← add_assoc]; exact ih.step

theorem Control.extend (C : Control K t) (u : O) (tu : t ≤ u) (ut : u < t+ω) :
    Control K u := by
  have e := Ordinal.add_sub_cancel_of_le tu
  obtain ⟨i,hi⟩ := Ordinal.lt_omega0.mp ((add_lt_add_iff_left t).mp (e.trans_lt ut))
  rw [hi] at e
  exact e ▸ C.nat i

theorem succ_below {u : O} (h : u < a+ω) : u+1 < a+ω := by
  rcases lt_or_ge u a with ua|ua
  · exact (Order.add_one_le_of_lt ua).trans_lt (lt_add_of_pos_right _ omega0_pos)
  have e := Ordinal.add_sub_cancel_of_le ua
  obtain ⟨i,hi⟩ := Ordinal.lt_omega0.mp ((add_lt_add_iff_left a).mp (e.trans_lt h))
  rw [hi] at e
  rw [← e,add_assoc,← Nat.cast_succ]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _

def Under (K m b : O) : Prop := ∀ t, K ≤ t → t < b → t < m → Control K t

theorem Quiet.limit (Q : Quiet K m) (pos : 0 < K) (kb : K ≤ b) (bm : b ≤ m)
    (lim : ∀ t < b, t+1 < b) (U : Under K m b) : Reach b (b+1) := by
  apply reach_succ_of_same_roof_flat (pos.trans_le kb)
    (fun t h => ⟨t+1,lt_add_one _,lim t h⟩)
  intro n x y e _ top i hi
  have yt := (e.shape.right i n hi le_rfl).trans_eq top
  rcases lt_or_ge (x i) K with h|h
  · exact Q n _ _ e (kb.trans_eq top.symm) (top.le.trans bm) _ hi h
  have xt := (e.shape.le _ hi.le).trans_lt yt
  exact Q.fixed pos e (top.le.trans bm) hi h ((lim _ yt).trans_eq top.symm)
    (U _ h xt (xt.trans_le bm))

theorem Control.next (C : Control K a) (R : Reach (a+ω) (a+ω+1)) :
    Control K (a+ω) := by
  classical
  obtain ⟨V,vl,c⟩ := C
  let b := a+ω
  have ab : a < b := lt_add_of_pos_right _ omega0_pos
  let H := insert a (insert b (insert (b+1) V))
  refine ⟨H,?_,fun f P k => ?_⟩
  · intro z hz
    change z ≤ b+1
    simp only [H,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|rfl|h
    exacts [ab.le.trans (lt_add_one _).le,(lt_add_one _).le,le_rfl,
      ((vl _ h).trans (Order.add_one_le_of_lt ab)).trans (lt_add_one _).le]
  · have aa := c f (P.sub (by intro z hz; simp [H,hz])) k
    have fb : Reach (f b) (f (b+1)) := P.keep 0 _ _ R (fun _ _ => by
      simp [H,b])
    exact add_omega_le_of_reach (aa.trans_lt (P.mono a (by simp [H,b]) b (by simp [H,b]) ab))
      fb (P.mono b (by simp [H,b]) (b+1) (by simp [H,b]) (lt_add_one b))

theorem Quiet.blocks (Q : Quiet K m) (pos : 0 < K) (n : ℕ) :
    Under K m (K+ω*(n:O)) ∧ (K+ω*(n:O) < m → Control K (K+ω*(n:O))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨fun _ h h' _ => (h'.not_ge h).elim,fun _ =>
      ⟨∅,by simp,fun _ _ k => k⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    let a := K+ω*(n:O)
    have ab : a < a+ω := lt_add_of_pos_right _ omega0_pos
    have U : Under K m (a+ω) := by
      intro t kt tb tm
      rcases lt_or_ge t a with h|h
      · exact ih.1 t kt h tm
      exact (ih.2 (h.trans_lt tm)).extend _ h tb
    refine ⟨U,fun h => (ih.2 (ab.trans h)).next ?_⟩
    exact Q.limit pos (le_self_add.trans ab.le) h.le (fun _ => succ_below) U

theorem Quiet.square (Q : Quiet K m) (pos : 0 < K) : Under K m (K+ω*ω) := by
  intro t kt tb tm
  have e := Ordinal.add_sub_cancel_of_le kt
  have gap := (add_lt_add_iff_left K).mp (e.trans_lt tb)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : t-K < ω * ((n+1 : ℕ) : O) := by
    rw [← Ordinal.div_add_mod (t-K) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  exact (Q.blocks pos (n+1)).1 t kt (e.symm.trans_lt (add_lt_add_right lt K)) tm

theorem Quiet.guard_square (Q : Quiet K m) (pos : 0 < K) (G : Guard m K)
    (kt : K ≤ t) (tb : t < K+ω*ω) (tm : t < m) : Guard m t :=
  (Q.square pos t kt tb tm).guard G tm

/-- At a first failure of relative control, the canonical moving pin and
successor reach, when present, reflect simultaneously and cofinally below it. -/
theorem Quiet.reflect (Q : Quiet K m) (pos : 0 < K) (ka : K+1 < a) (am : a ≤ m)
    (U : Under K m a) (bad : ¬Control K a) (R : Reach a (a+1))
    (t : O) (kt : K ≤ t) (ta : t < a) :
    ∃ b, t < b ∧ b < a ∧ Reach b (b+1) ∧
      (E 2 (flatPin 0 K (K+1)) (flatPin 0 a (a+1)) →
       E 2 (flatPin 0 K (K+1)) (flatPin 0 b (b+1))) := by
  classical
  obtain ⟨V,vl,c⟩ := U t kt ta (ta.trans_le am)
  let D : Finset O := {0,K,K+1,a,a+1,t} ∪ V
  have dl : ∀ z ∈ D, z ≤ a+1 := by
    intro z hz
    simp only [D,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    have h := lt_add_one a
    rcases hz with (rfl|rfl|rfl|rfl|rfl|rfl)|h'
    exacts [zero_le,(kt.trans ta.le).trans h.le,ka.le.trans h.le,h.le,le_rfl,
      ta.le.trans h.le,((vl _ h').trans (Order.add_one_le_of_lt ta)).trans h.le]
  unfold Control at bad
  push Not at bad
  obtain ⟨f,P,kk,fa⟩ := bad D dl
  have ka' := (lt_add_one K).trans ka
  have ft := c f (P.sub (by intro z hz; simp [D,hz])) kk
  have hi := ft.trans_lt (P.mono t (by simp [D]) a (by simp [D]) ta)
  have step := P.mono a (by simp [D]) (a+1) (by simp [D]) (lt_add_one _)
  have rf : Reach (f a) (f (a+1)) := P.keep 0 _ _ R (fun _ _ => by simp [D])
  refine ⟨f a,hi,fa,rf.lower (lt_add_one _).le (Order.add_one_le_of_lt step),fun row => ?_⟩
  have e := P.keep 2 _ _ row (by
    intro i hi
    interval_cases i <;> simp [flatPin,cons,D])
  have upper := P.mono (K+1) (by simp [D]) a (by simp [D]) ka
  have gap := P.mono K (by simp [D]) a (by simp [D]) ka'
  have w := e.weaken (e := f (K+1)) (c := f a + 1) le_rfl
    (upper.trans (lt_add_one _)).le (Order.add_one_le_of_lt step) (by
      intro i hi
      interval_cases i
      · exact (P.mono 0 (by simp [D]) a (by simp [D]) (pos.trans ka')).trans (lt_add_one _)
      · exact lt_add_one _) (.inr rfl)
  have move : E 2 (flatPin (f 0) (f K) (f (K+1))) (flatPin (f 0) (f a) (f a+1)) := by
    refine w.congr ?_ ?_ <;> intro i hi <;> interval_cases i <;>
      simp [flatPin,cons,Function.update]
  exact (Q.movement pos move ((Order.add_one_le_of_lt fa).trans am) (i := 1)
    (by decide) kk gap (U _ kk (gap.trans fa) ((gap.trans fa).trans_le am))).2.2

#print axioms Quiet.reflect
#print axioms Quiet.force
#print axioms Quiet.movement
#print axioms Quiet.guard_square

end LogicUnity.CrossRepo.CodexEClosureCut

/-! ## Linked -/

/-! Linked targets and an internal restart of the ordinary row structure. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Quiet Control)
variable {z p q t : Point}

/-- Any two-entry row with a strict first pair. The roofs can be arbitrary. -/
def Direct (a b : Point) : Prop :=
  a < b ∧ ∃ u v : Point, E 1 (cons a fun _ => u) (cons b fun _ => v)

def LinkedAt (a : Point) : Prop :=
  ∃ b c : Point, b < c ∧ Direct a b ∧ Direct a c ∧ Reach b c

def UnitPin (a b : Point) : Prop :=
  E 1 (cons a fun _ => a+1) (cons b fun _ => b+1)

theorem UnitPin.map (e : UnitPin a b) (ab : a < b)
    (P : PosMap F f) (ha : a ∈ F) (ha' : a+1 ∈ F) (hb : b ∈ F) (hb' : b+1 ∈ F) :
    Direct (f a) (f b) := by
  refine ⟨P.mono _ ha _ hb ab, f (a+1),f (b+1),?_⟩
  have h := P.keep 1 _ _ e (by
    intro i hi
    interval_cases i
    exacts [⟨ha,hb⟩,⟨ha',hb'⟩])
  exact h.congr (by intro i hi; interval_cases i <;> rfl)
    (by intro i hi; interval_cases i <;> rfl)

noncomputable def six (J z : Point) : Finset Point := {J,J+1,z,z+1,z+1+1,z+1+1+1}

/-- What the earlier row classification needs to provide at the link. -/
structure Link (J z M : Point) : Prop where
  pos : 0 < J
  lt : J < z
  bound : z ≤ J+ω*ω
  top : z+1+1+1 ≤ M
  root : Reach J M
  quiet : Quiet J M
  before : ∀ p < J, Reach p J → ¬ LinkedAt p
  short : ∀ p, J < p → p < z → ∀ q, Reach p q → q ≤ p+1
  first : UnitPin J z
  second : UnitPin J (z+1+1)
  reach : Reach z (z+1+1)

namespace Link
variable (A : Link J z M)
include A

theorem six_le : ∀ x ∈ six J z, x ≤ z+1+1+1 := by
  have b := (lt_add_one z).le
  have c := (lt_add_one (z+1)).le
  have d := (lt_add_one (z+1+1)).le
  intro x hx
  simp only [six,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact A.lt.le.trans (b.trans (c.trans d))
  · exact (Order.add_one_le_of_lt A.lt).trans (b.trans (c.trans d))
  · exact b.trans (c.trans d)
  · exact c.trans d
  · exact d
  exact le_rfl

theorem mapped (P : PosMap F f) (s : six J z ⊆ F) :
    LinkedAt (f J) ∧ Reach (f z) (f (z+1+1)) := by
  have t := (lt_add_one z).trans (lt_add_one (z+1))
  have r : Reach (f z) (f (z+1+1)) :=
    P.keep 0 _ _ A.reach (fun _ _ => ⟨s (by simp [six]),s (by simp [six])⟩)
  refine ⟨⟨f z,f (z+1+1),P.mono _ (s (by simp [six])) _ (s (by simp [six])) t,
    A.first.map A.lt P ?_ ?_ ?_ ?_,A.second.map (A.lt.trans t) P ?_ ?_ ?_ ?_,r⟩,r⟩ <;>
    apply s <;> simp [six]

theorem up (P : PosMap F f) (s : six J z ⊆ F)
    (hb : b ∈ F) (jb : J ≤ b) (bm : b ≤ M) (out : J ≤ f b) :
    J ≤ f J ∧ z ≤ f z := by
  have hj : J ∈ F := s (by simp [six])
  have hz : z ∈ F := s (by simp [six])
  obtain ⟨link,r⟩ := A.mapped P s
  have fj : J ≤ f J := by
    by_contra! lt
    have im : Reach (f J) (f b) :=
      P.keep 0 _ _ (A.root.lower jb bm) (fun _ _ => ⟨hj,hb⟩)
    exact A.before _ lt (im.lower lt.le out) link
  refine ⟨fj,le_of_not_gt (fun lt => ?_)⟩
  have lo := fj.trans_lt (P.mono _ hj _ hz A.lt)
  have u := P.mono z hz (z+1) (s (by simp [six])) (lt_add_one _)
  have v := P.mono (z+1) (s (by simp [six])) (z+1+1) (s (by simp [six])) (lt_add_one _)
  exact ((Order.add_one_le_of_lt u).trans_lt v).not_ge (A.short _ lo lt _ r)

theorem no_four : ¬Reach z (z+1+1+1+1) := by
  intro reach
  obtain ⟨g,R⟩ := reach.respond (six J z) (fun x h => (A.six_le x h).trans_lt (lt_add_one _))
  have j : J ∈ six J z := by simp [six]
  have jm := A.lt.le.trans (A.six_le z (by simp [six]) |>.trans A.top)
  have z' : z ∈ six J z := by simp [six]
  exact (R.bound _ z').not_ge (A.up (posMap_of_response R) (Finset.Subset.refl _) j le_rfl jm
    (R.fix _ j A.lt).ge).2

theorem barrier : Barrier J (z+1+1+1) M := by
  classical
  have zd := A.six_le z (by simp [six])
  refine ⟨A.lt.trans_le zd,A.top,A.root,A.quiet,?_⟩
  intro t jt td
  rcases lt_or_ge t z with l|l
  · obtain ⟨V,lo,force⟩ := A.quiet.square A.pos t jt (l.trans_le A.bound)
      (l.trans_le (zd.trans A.top))
    let D := insert t (six J z ∪ V)
    have sv : six J z ⊆ D := by intro a h; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have vv : V ⊆ D := by intro a h; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    refine ⟨D,sv (by simp [six]),Finset.mem_insert_self _ _,?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact td
      exact (Finset.mem_union.mp h).elim (A.six_le _) fun v =>
        (lo _ v).trans ((Order.add_one_le_of_lt l).trans zd)
    intro F f sub P b hb jb bm out
    have u := (A.up P (Finset.Subset.trans sv sub) hb jb bm out).1
    exact ⟨u,force f (P.sub (Finset.Subset.trans vv sub)) u⟩
  have cases : t = z ∨ t = z+1 ∨ t = z+1+1 ∨ t = z+1+1+1 := by
    rcases l.eq_or_lt with e|e
    · exact .inl e.symm
    rcases (Order.add_one_le_of_lt e).eq_or_lt with h|h
    · exact .inr (.inl h.symm)
    rcases (Order.add_one_le_of_lt h).eq_or_lt with g|g
    · exact .inr (.inr (.inl g.symm))
    exact .inr (.inr (.inr (le_antisymm td (Order.add_one_le_of_lt g))))
  have tm : t ∈ six J z := by rcases cases with rfl|rfl|rfl|rfl <;> simp [six]
  refine ⟨six J z,by simp [six],tm,A.six_le,?_⟩
  intro F f sub P b hb jb bm out
  obtain ⟨fj,fz⟩ := A.up P sub hb jb bm out
  have one := Order.add_one_le_of_lt (fz.trans_lt
    (P.mono z (sub (by simp [six])) (z+1) (sub (by simp [six])) (lt_add_one _)))
  have two := Order.add_one_le_of_lt (one.trans_lt
    (P.mono (z+1) (sub (by simp [six])) (z+1+1) (sub (by simp [six])) (lt_add_one _)))
  have three := Order.add_one_le_of_lt (two.trans_lt
    (P.mono (z+1+1) (sub (by simp [six])) (z+1+1+1) (sub (by simp [six])) (lt_add_one _)))
  refine ⟨fj,?_⟩
  rcases cases with rfl|rfl|rfl|rfl
  exacts [fz,one,two,three]

theorem beyond (stop : ¬Reach J (M+1)) (gm : Guard M M)
    (early : ∀ t < M, Guard t t → StrongWall t)
    {y : Point} (jy : J ≤ y) (ym : y < M)
    (ny : ¬Guard M y) (g : ∀ t < y, Guard M t) :
    ¬Reach z (z+1+1+1+1) ∧ (z+1+1+1)+y = y ∧ (z+1+1+1)+M = M ∧ (z+1+1+1)*ω ≤ y :=
  ⟨A.no_four,A.barrier.absorb stop gm early jy ym ny g⟩

#print axioms no_four
#print axioms barrier
#print axioms beyond
end Link
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Unit -/

/-! The first unit pin above a quiet limit of roots reaching it. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsCoreHardWalls (reach_refl)
open DotEAdjacentSplice (splice splice_at splice_next splice_fixed splice_le
  splice_mono_fin fixed_pins_of_reach roof_only)
open CodexEClosureCut (Quiet)

variable {K m : Point}

theorem first_unit (Q : Quiet K m) (pos : 0 < K) (top : K+1 ≤ m)
    (cof : ∀ e < K, ∃ p, e < p ∧ p < K ∧ Reach p K) : UnitPin K (K+1) := by
  classical
  have k := lt_add_one K
  have k' := lt_add_one (K+1)
  unfold UnitPin
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,fun F low => ?_⟩
  · intro i j ij hj
    interval_cases j <;> interval_cases i
    simp [cons]
  · intro i j ij hj
    interval_cases j <;> interval_cases i
    simp [cons]
  · intro i hi
    interval_cases i
    exacts [k.le,k'.le]
  have upper (z) (h : z ∈ F) : z ≤ K+1 := Order.le_of_lt_add_one (low _ h)
  let H := insert (0 : Point) (F.filter (· < K))
  have ne : H.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have mx : H.max' ne < K := by
    rcases Finset.mem_insert.mp (H.max'_mem ne) with eq|h
    exacts [eq.trans_lt pos,(Finset.mem_filter.mp h).2]
  obtain ⟨p,hp,pk,r⟩ := cof _ mx
  have early (t) (ht : t ∈ F) (tk : t < K) : t < p :=
    (H.le_max' _ (by simp [H,ht,tk])).trans_lt hp
  let g := splice p K
  have fix {z} (h : z < K) : g z = z := splice_fixed h.ne (h.trans k).ne
  have gk : g K = p := splice_at _ _
  have gs : g (K+1) = K := splice_next _ _
  have ord : ∀ a ∈ F, ∀ b ∈ F, a < b → g a < g b :=
    fun _ ha _ hb h => splice_mono_fin pk early ha hb h
  refine ⟨g,ord,fun _ _ h => fix h,?_,?_,?_⟩
  · intro i hi h
    interval_cases i
    · exact gs
    exact False.elim ((lt_irrefl _) (low _ h))
  · intro t ht
    change g t < K+1
    rcases (upper _ ht).eq_or_lt with eq|lt
    · rw [eq,gs]; exact k
    exact (splice_le pk t).trans_lt lt
  intro n x y e mem
  have sh := shape_map ord e.shape mem
  have yn := upper _ (mem n le_rfl).2
  have xn := (e.shape.le n le_rfl).trans yn
  rcases lt_or_ge (y n) K with lo|hi
  · have yl (i) (h : i ≤ n) : y i < K := by
      rcases h.eq_or_lt with rfl|lt
      exacts [lo,(e.shape.right _ _ lt le_rfl).trans lo]
    exact e.congr (fun i h => (fix ((e.shape.le _ h).trans_lt (yl _ h))).symm)
      (fun i h => (fix (yl _ h)).symm)
  have pinned (i) (h : i < n) : x i = y i := by
    rcases lt_or_ge (x i) K with l|l
    · exact Q n x y e hi (yn.trans top) _ h l
    have yk := Order.le_of_lt_add_one ((e.shape.right _ _ h le_rfl).trans_le yn)
    exact le_antisymm (e.shape.le _ h.le) (yk.trans l)
  rcases lt_or_ge (x n) K with lo|hi'
  · apply roof_only e sh _ _ (splice_le pk _)
    · intro i h
      have f := fix ((e.shape.left _ _ h le_rfl).trans lo)
      exact ⟨f,by rw [← pinned _ h]; exact f⟩
    · rw [fix lo]; exact reach_refl _
  apply fixed_pins_of_reach sh _ (fun i h => congrArg g (pinned i h))
  change Reach (g (x n)) (g (y n))
  rcases (e.shape.le _ le_rfl).eq_or_lt with eq|lt
  · rw [eq]; exact reach_refl _
  have xk := le_antisymm (Order.le_of_lt_add_one (lt.trans_le yn)) hi'
  have yk := le_antisymm yn (Order.add_one_le_of_lt (hi'.trans_lt lt))
  rw [xk,yk,gk,gs]
  exact r

theorem first_unit_bound (Q : Quiet K m) (pos : 0 < K) (top : K+1 ≤ m)
    (cof : ∀ e < K, ∃ p, e < p ∧ p < K ∧ Reach p K) (G : Guard m m) :
    K+1+1 ≤ m := by
  apply Order.add_one_le_of_lt
  refine top.lt_of_ne ?_
  intro eq
  subst m
  obtain ⟨V,mem,low,guard⟩ := G
  have u := first_unit Q pos le_rfl cof
  unfold UnitPin at u
  obtain ⟨f,r⟩ := u.respond V (fun z h => (low _ h).trans_lt (lt_add_one _))
  exact (r.bound _ mem).not_ge (guard f (posMap_of_response r))

#print axioms first_unit
#print axioms first_unit_bound

end LogicUnity.CrossRepo.CodexEClosure

/-! ## Roots -/

/-!
# Roots of the first limit of repeated blocks

The positive finite multiples of L reach M. For an arbitrary root below
L·ω, subtract L from both entries of a putative strict unit pin. This
reduces the source strictly and preserves its reach to the limit.
-/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open scoped Ordinal

/-- A test through q sees q sent to p. Every other image is strictly below p. -/
theorem Direct.unit {p q : Point} (D : Direct p q) : UnitPin p q := by
  classical
  obtain ⟨pq,u,v,e⟩ := D
  have qv : q < v := e.shape.right 0 1 (by decide) le_rfl
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j h k
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact lt_add_one _
  · intro i j h k
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact lt_add_one _
  · intro i hi
    interval_cases i
    exacts [pq.le,(Order.add_one_le_of_lt pq).trans (lt_add_one _).le]
  intro F low
  have le (a) (ha : a ∈ F) : a ≤ q := Order.le_of_lt_add_one (low a ha)
  obtain ⟨f,r⟩ := e.respond (insert q F) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    exacts [qv,(le a ha).trans_lt qv])
  have s : F ⊆ insert q F := Finset.subset_insert _ _
  have Q : q ∈ insert q F := Finset.mem_insert_self _ _
  have fq : f q = p := r.pin 0 (by decide) Q
  refine ⟨f,fun _ a _ b => r.mono _ (s a) _ (s b),fun _ a => r.fix _ (s a),?_,?_,
    fun n x y E h => r.keep _ _ _ E fun i hi => ⟨s (h i hi).1,s (h i hi).2⟩⟩
  · intro i hi mem
    interval_cases i
    exacts [fq,(lt_irrefl _ (low _ mem)).elim]
  intro a ha
  rcases (le a ha).eq_or_lt with rfl|lt
  · exact fq.trans_lt (lt_add_one _)
  exact ((r.mono _ (s ha) _ Q lt).trans_eq fq).trans (lt_add_one _)

/-- Arbitrarily late below L·ω there is a positive finite multiple reaching M. -/
theorem Base.cof_mul {L M : Point} (B : Base L M) (abs : L+M=M) (kl : L*ω ≤ M) :
    ∀ e < L*ω, ∃ p, e < p ∧ p < L*ω ∧ Reach p M := by
  have lm : L ≤ M := by
    have lk := (Ordinal.isNormal_mul_right B.pos).strictMono Ordinal.one_lt_omega0
    exact (show L < L*ω by simpa using lk).le.trans kl
  have all (n : ℕ) : Reach (L * ((n+1 : ℕ) : Point)) M := by
    induction n with
    | zero => simpa using B.toTop.lower lm le_rfl
    | succ n ih =>
      have pos : 0 < L * ((n+1 : ℕ) : Point) :=
        mul_pos B.pos (by rw [Nat.cast_succ]; exact zero_le.trans_lt (lt_add_one _))
      have eq : L * ((n+1+1 : ℕ) : Point) = L + L * ((n+1 : ℕ) : Point) := by
        rw [show n+1+1 = 1+(n+1) by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      have h : Reach (L + L * ((n+1 : ℕ) : Point)) (L+M) :=
        (B.offset (k := 0) (u := fun _ => L * ((n+1 : ℕ) : Point)) (v := fun _ => M)
          abs.le (fun _ => pos)).mpr ih
      rwa [← eq,abs] at h
  intro e ek
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt B.pos.ne').mp ek)
  have ep : e < L * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod e L,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt e B.pos.ne') _
  have pk : L * ((n+1 : ℕ) : Point) < L * ω :=
    (Ordinal.isNormal_mul_right B.pos).strictMono (Ordinal.natCast_lt_omega0 _)
  exact ⟨_,ep,pk,all n⟩

/-- A source below L·ω reaching L·ω cannot move to a higher target below L·ω. -/
theorem Base.no_direct {L M : Point} (B : Base L M) (abs : L+M=M) (kl : L*ω ≤ M)
    (p : Point) (pk : p < L*ω) (r : Reach p (L*ω)) (q : Point)
    (pq : p < q) (qk : q < L*ω) : ¬UnitPin p q := by
  induction p using WellFoundedLT.induction generalizing q with
  | _ p ih =>
    intro U
    have qm := (Order.add_one_le_of_lt qk).trans kl
    rcases lt_trichotomy p L with lt|eq|lt
    · obtain ⟨w,pw,wl,W⟩ := B.cof _ lt
      have lk : L < L*ω := by
        simpa using (Ordinal.isNormal_mul_right B.pos).strictMono Ordinal.one_lt_omega0
      exact ((W.split r (wl.trans lk)).1).not_ge pw
    · subst p
      have h : q = L := B.fixed U qm (i := 0) (by decide) rfl
      exact pq.ne h.symm
    have lq := lt.trans pq
    have pp : p-L < p := by
      by_contra! h
      have eq : L+p = p :=
        (le_trans (add_le_add_right h L) (add_sub lt.le).le).antisymm le_add_self
      exact pk.not_ge (omega_mul_bound B.pos eq)
    have pos : 0 < p-L := by
      by_contra! h
      have z := h.antisymm zero_le
      have g := add_sub lt.le
      rw [z,add_zero] at g
      exact lt.ne g
    obtain ⟨s,ps,sk,sm⟩ := B.cof_mul abs kl p pk
    have pm := reach_trans (r.lower ps.le sk.le) sm
    have down : Reach (p-L) M := by
      apply (B.offset (k := 0) (u := fun _ => p-L) (v := fun _ => M)
        abs.le (fun _ => pos)).mp
      simpa only [Reach,add_sub lt.le,abs] using pm
    have pq' : p-L < q-L := by
      apply (add_lt_add_iff_left L).mp
      rwa [add_sub lt.le, add_sub lq.le]
    have qk' : q-L < L*ω := (Ordinal.sub_le.mpr le_add_self).trans_lt qk
    apply ih _ pp (pp.trans pk) (down.lower (pp.trans pk).le kl) _ pq' qk'
    have top : L + (q-L+1) ≤ M := by rwa [← add_assoc,add_sub lq.le]
    apply (B.offset (k := 1) (u := cons (p-L) fun _ => p-L+1)
      (v := cons (q-L) fun _ => q-L+1) top (by simp)).mp
    refine E.congr U ?_ ?_ <;> intro i hi <;> interval_cases i <;>
      simp [cons,← add_assoc,add_sub lt.le,add_sub lq.le]

#print axioms Direct.unit
#print axioms Base.cof_mul
#print axioms Base.no_direct

end LogicUnity.CrossRepo.CodexEClosure

/-! ## Opening -/

/-! Quiet cuts from finite sums of the preceding origin. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open JointPinsClosureSelfGuardedWalls (stepPin)
open CodexEClosureCut (Quiet)

theorem Base.strip (B : Base L M) (e : E n x y)
    (hi : y n ≤ M) {i : ℕ} (h : i < n) (large : L < x i) :
    E 2 (stepPin 0 (x i-L) (x n-L)) (stepPin 0 (y i-L) (y n-L)) := by
  have li := large.trans_le (e.shape.le i h.le)
  have ln := large.trans (e.shape.left _ _ h le_rfl)
  have ly := li.trans (e.shape.right _ _ h le_rfl)
  have s : Shape 2 (stepPin 0 (x i-L) (x n-L)) (stepPin 0 (y i-L) (y n-L)) := by
    refine ⟨fun u v uv hv => ?_,fun u v uv hv => ?_,fun u hu => ?_⟩
    · interval_cases v <;> interval_cases u <;> simp only [stepPin,cons] <;>
        rw [← add_lt_add_iff_left L] <;> simp only [add_zero,add_sub large.le,add_sub ln.le]
      exacts [large,ln,e.shape.left _ _ h le_rfl]
    · interval_cases v <;> interval_cases u <;> simp only [stepPin,cons] <;>
        rw [← add_lt_add_iff_left L] <;> simp only [add_zero,add_sub li.le,add_sub ly.le]
      exacts [li,ly,e.shape.right _ _ h le_rfl]
    interval_cases u
    · exact le_rfl
    · change x i-L ≤ y i-L
      rw [← add_le_add_iff_left L,add_sub large.le,add_sub li.le]
      exact e.shape.le _ h.le
    change x n-L ≤ y n-L
    rw [← add_le_add_iff_left L,add_sub ln.le,add_sub ly.le]
    exact e.shape.le _ le_rfl
  have I : Local L (y n-L) := B.local_rows fun t ht =>
    ((add_lt_add_right ht L).trans_eq (add_sub ly.le)).le.trans hi
  refine read_row B I e hi s (add_sub ln.le).symm (add_sub ly.le).symm
    (fun u => absurd u (lt_irrefl 0)) (.inr ⟨i,h,large.le⟩) ?_
  intro j hj hj'
  interval_cases j
  · exact absurd hj' (lt_irrefl 0)
  exact ⟨i,h,(add_sub large.le).symm,(add_sub li.le).symm⟩

theorem mul_abs (L : Point) : L + L * ω = L * ω := by
  calc
    _ = L * (1+ω) := by rw [mul_add,mul_one]
    _ = _ := by rw [Ordinal.one_add_omega0]

theorem mul_small {e : Point} (pos : 0 < L) (small : e < L * ω) :
    ∃ j : ℕ, e < L * (j : Point) := by
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt pos.ne').mp small)
  refine ⟨n+1,?_⟩
  rw [← Ordinal.div_add_mod e L,hn,Nat.cast_succ,mul_add,mul_one]
  exact add_lt_add_right (Ordinal.mod_lt e pos.ne') _

theorem Base.quiet_mul (B : Base L M) : Quiet (L*ω) M := by
  have start : L ≤ L*ω := (le_self_add : L ≤ L+L*ω).trans_eq (mul_abs L)
  suffices main : ∀ j : ℕ, ∀ (n : ℕ) (x y : ℕ → Point), E n x y →
      L*ω ≤ y n → y n ≤ M → ∀ i < n, x i < L*(j : Point) → x i = y i by
    intro n x y e hi top i h sm
    obtain ⟨j,jl⟩ := mul_small B.pos sm
    exact main j n x y e hi top i h jl
  intro j
  induction j with
  | zero =>
    intro n x y e hi top i h sm
    simp at sm
  | succ j ih =>
    intro n x y e hi top i h sm
    rcases lt_trichotomy (x i) L with l|l|l
    · exact B.cof.fixed_below e (start.trans hi) h.le l
    · exact l.trans (B.fixed e top h l).symm
    have ly := start.trans hi
    have low : L * ω ≤ y n - L := by
      rw [←add_le_add_iff_left L,add_sub ly,mul_abs]; exact hi
    have up := (Ordinal.sub_le.mpr (le_add_self : y n ≤ L+y n)).trans top
    have small : x i-L < L*(j : Point) := by
      rw [←add_lt_add_iff_left L,add_sub l.le]
      rw [Nat.add_comm,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at sm
      exact sm
    have eq : x i-L = y i-L := ih 2 _ _ (B.strip e top h l) low up 1 (by decide) small
    exact (add_sub l.le).symm.trans ((congrArg (L+·) eq).trans (add_sub (l.le.trans (e.shape.le _ h.le))))

theorem reach_of_roots (pos : 0 < J) (le : J ≤ M)
    (cof : ∀ e < J, ∃ p, e < p ∧ p < J ∧ Reach p M) : Reach J M := by
  classical
  refine unfold_E.mpr ⟨⟨by intros; omega,by intros; omega,fun _ _ => le⟩,fun D lo => ?_⟩
  let A := insert 0 (D.filter (· < J))
  have ne : A.Nonempty := Finset.insert_nonempty _ _
  have lt : A.max' ne < J := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with e|h
    exacts [e.trans_lt pos,(Finset.mem_filter.mp h).2]
  obtain ⟨p,hp,pj,r⟩ := cof _ lt
  obtain ⟨g,G⟩ := r.respond D lo
  refine ⟨g,G.mono,?_,?_,fun t ht => (G.bound _ ht).trans pj,G.keep⟩
  · intro t ht tj
    exact G.fix _ ht ((A.le_max' t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht,tj⟩))).trans_lt hp)
  intro i h hy
  exact absurd (lo _ hy) (lt_irrefl M)

#print axioms Base.quiet_mul
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Advance -/

/-! The first higher origin, at L times omega. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Quiet)
open DotEClosurePrincipalDesert (S C)

theorem Base.stop_at (B : Base L M) (stop : ¬ Reach L (M+1))
    {p : Point} (lo : L ≤ p) (hi : p ≤ M) : ¬ Reach p (M+1) := fun h =>
  stop (reach_trans (B.toTop.lower lo hi) h)

theorem Base.root_bounds (B : Base L M) (stop : ¬ Reach L (M+1))
    {p q : Point} (r : Reach p q) (pl : p < L*ω) (qk : L*ω ≤ q)
    (kl : L*ω ≤ M) : L ≤ p ∧ q ≤ M := by
  have lk : L ≤ L*ω := (le_self_add : L ≤ L+L*ω).trans_eq (mul_abs L)
  have lo := B.cof.source_roof r (lk.trans qk)
  exact ⟨lo,le_of_not_gt fun lt => B.stop_at stop lo (pl.le.trans kl)
    (r.lower ((pl.le.trans kl).trans (lt_add_one _).le) (Order.add_one_le_of_lt lt))⟩

theorem Base.unit_up (B : Base L M) (stop : ¬ Reach L (M+1))
    (abs : L+M = M) (kl : L*ω ≤ M)
    (u : UnitPin (L*ω) (L*ω+1)) (rt : Reach (L*ω) M) (top : L*ω+1+1 ≤ M)
    (P : PosMap F f) (h0 : L*ω ∈ F) (h1 : L*ω+1 ∈ F) (h2 : L*ω+1+1 ∈ F)
    (hb : b ∈ F) (bk : L*ω ≤ b) (bm : b ≤ M) (out : L*ω ≤ f b) : L*ω ≤ f (L*ω) := by
  by_contra! down
  have r : Reach (f (L*ω)) (f b) := P.keep 0 _ _ (rt.lower bk bm) (fun _ _ => ⟨h0,hb⟩)
  have rk := r.lower down.le out
  have r2 : Reach (f (L*ω)) (f (L*ω+1+1)) :=
    P.keep 0 _ _ (rt.lower ((lt_add_one _).le.trans (lt_add_one _).le) top) (fun _ _ => ⟨h0,h2⟩)
  have hi : f (L*ω+1+1) ≤ M := by
    rcases le_or_gt (f (L*ω+1+1)) (L*ω) with h|h
    · exact h.trans kl
    exact (B.root_bounds stop r2 down h.le kl).2
  have row := P.keep 1 _ _ u (by
    intro i hi
    interval_cases i
    exacts [⟨h0,h1⟩,⟨h1,h2⟩])
  have step := P.mono _ h0 _ h1 (lt_add_one _)
  have low : f (L*ω+1) < L*ω := by
    by_contra! high
    exact step.ne (B.quiet_mul 1 _ _ row
      (high.trans (P.mono _ h1 _ h2 (lt_add_one _)).le) hi 0 (by decide) down)
  exact B.no_direct abs kl _ down rk _ step low (u.map (lt_add_one _) P h0 h1 h1 h2).unit

theorem Base.first_restart (B : Base L M) (stop : ¬ Reach L (M+1))
    (abs : L+M = M) (small : L*ω < M) (G : Guard M M) :
    Barrier (L*ω) (L*ω+1+1) M ∧ UnitPin (L*ω) (L*ω+1) := by
  classical
  let K := L*ω
  have lk : L ≤ K := (le_self_add : L ≤ L+L*ω).trans_eq (mul_abs L)
  have pos := B.pos.trans_le lk
  have cof := B.cof_mul abs small.le
  have rt : Reach K M := reach_of_roots pos small.le cof
  have co : ∀ e < K, ∃ p, e < p ∧ p < K ∧ Reach p K := by
    intro e el
    obtain ⟨p,u,v,h⟩ := cof e el
    exact ⟨p,u,v,h.lower v.le small.le⟩
  have Q := B.quiet_mul
  have top := first_unit_bound Q pos (Order.add_one_le_of_lt small) co G
  have unit := first_unit Q pos (Order.add_one_le_of_lt small) co
  refine ⟨⟨(lt_add_one K).trans (lt_add_one _),top,rt,Q,?_⟩,unit⟩
  intro t kt td
  have cases : t = K ∨ t = K+1 ∨ t = K+1+1 := by
    rcases kt.eq_or_lt with h|h
    · exact .inl h.symm
    rcases (Order.add_one_le_of_lt h).eq_or_lt with u|u
    · exact .inr (.inl u.symm)
    exact .inr (.inr (le_antisymm td (Order.add_one_le_of_lt u)))
  let D : Finset Point := {K,K+1,K+1+1}
  have h0 : K ∈ D := by simp [D]
  have h1 : K+1 ∈ D := by simp [D]
  have h2 : K+1+1 ∈ D := by simp [D]
  have ht : t ∈ D := by rcases cases with e|e|e <;> rw [e] <;> assumption
  refine ⟨D,h0,ht,?_,?_⟩
  · intro a ha
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with e|e|e <;> rw [e]
    exacts [(lt_add_one K).le.trans (lt_add_one _).le,(lt_add_one _).le]
  intro F f sub P b hb bk bm out
  have zero := B.unit_up stop abs small.le unit rt top P (sub h0) (sub h1) (sub h2) hb bk bm out
  have one := Order.add_one_le_of_lt (zero.trans_lt (P.mono _ (sub h0) _ (sub h1) (lt_add_one _)))
  have two := Order.add_one_le_of_lt (one.trans_lt (P.mono _ (sub h1) _ (sub h2) (lt_add_one _)))
  refine ⟨zero,?_⟩
  rcases cases with e|e|e <;> rw [e] <;> assumption

theorem gap_second_bound (gap : S < C) :
    ∃ L M y : Point, 0 < L ∧ L*ω*ω ≤ y ∧ y < M ∧ M < S ∧ Base L M ∧ Guard M M ∧
      ¬Guard M y ∧ (∀ t < y, Guard M t) ∧ ¬ Reach L (M+1) ∧
      (∀ t < M, Guard t t → StrongWall t) ∧
      Barrier (L*ω) (L*ω+1+1) M ∧ UnitPin (L*ω) (L*ω+1) ∧
      (L*ω+1+1)+M = M ∧ (L*ω+1+1)+y = y := by
  obtain ⟨L,M,y,pos,ly,ym,ms,B,gm,ny,g,_,abs,stop,early,_⟩ := gap_lower_bound gap
  have lt := ly.trans_lt ym
  obtain ⟨bar,unit⟩ := B.first_restart stop abs lt gm
  have lk : L ≤ L*ω := (le_self_add : L ≤ L+L*ω).trans_eq (mul_abs L)
  obtain ⟨ay,am,_⟩ := bar.absorb (B.stop_at stop lk lt.le) gm early ly ym ny g
  have inner : L*ω+y = y := le_antisymm
    ((add_le_add_left ((lt_add_one _).le.trans (lt_add_one _).le) y).trans_eq ay) le_add_self
  exact ⟨L,M,y,pos,omega_mul_bound (pos.trans_le lk) inner,ym,ms,B,gm,ny,g,stop,early,bar,unit,am,ay⟩

#print axioms Base.first_restart
#print axioms gap_second_bound
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Next -/

/-! After an internal cut the earlier quiet roots reappear by translation. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Quiet)
open DotEClosurePrincipalDesert (S C)

namespace Barrier
variable (B : Barrier J L M)
include B

theorem read_upper (e : E n x y) (ym : y n ≤ M) (lo : ∀ i ≤ n, L ≤ x i)
    (free : n = 0 → L < x 0) :
    E n (fun i => x i-L) (fun i => y i-L) := by
  have hi (i) (h : i ≤ n) := (lo i h).trans (e.shape.le _ h)
  have vm := (add_sub (hi n le_rfl)).trans_le ym
  refine (B.offset (v:=fun i => y i-L) (u:=fun i => x i-L) (k:=n) vm ?_).mp
    (e.congr (fun i h => (add_sub (lo i h)).symm) (fun i h => (add_sub (hi i h)).symm))
  intro z
  rw [←add_lt_add_iff_left L,add_zero,add_sub (lo _ (Nat.zero_le _))]
  exact free z

theorem quiet_add {K : Point} (q : Quiet K M) (kp : 0 < K) :
    Quiet (L+K) M := by
  intro n x y e l m i h s
  have ly := (lt_add_of_pos_right L kp).trans_le l
  rcases le_or_gt (x i) L with xi|xi
  · exact B.low_pin e ly m i h xi
  have act : Active J n x := .inr ⟨i,h,(B.lt.trans xi).le⟩
  obtain ⟨j,jn,pre,post,T⟩ := B.tail e ly m act
  have ji : j ≤ i := le_of_not_gt fun a => xi.not_ge (pre _ a).1
  let X := cons L (fun i => x (j+i))
  let Y := cons L (fun i => y (j+i))
  let k := n-j+1
  have last : j+(n-j) = n := by omega
  have yk : Y k = y n := congrArg y last
  have low : ∀ i ≤ k, L ≤ X i := by
    rintro (_|a) b
    · exact le_rfl
    exact (post _ (by omega) (by omega)).le
  have raw := B.read_upper (x:=X) (y:=Y) (n:=k) T (yk.trans_le m) low (by omega)
  have hi : K ≤ Y k-L := by
    rw [yk,←add_le_add_iff_left L,add_sub ly.le]
    exact l
  have upper : Y k-L ≤ M := Ordinal.sub_le.mpr ((yk.trans_le m).trans le_add_self)
  have ij : j+(i-j) = i := by omega
  have eq := q k _ _ raw hi upper (i-j+1) (by omega) (by
    change x (j+(i-j))-L < K
    rw [ij]
    exact sub_lt xi.le s)
  change x (j+(i-j))-L = y (j+(i-j))-L at eq
  rw [ij] at eq
  exact (add_sub xi.le).symm.trans ((congrArg (L+·) eq).trans
    (add_sub (xi.le.trans (e.shape.le _ h.le))))

theorem root_add {K : Point} (r : Reach K M) (kp : 0 < K) (abs : L+M=M) :
    Reach (L+K) M := by
  have row := (B.offset (u:=fun _ => K) (v:=fun _ => M) (k:=0) abs.le (fun _ => kp)).mpr r
  exact row.congr (fun _ _ => rfl) (fun _ _ => abs)

theorem advance (stop : ¬Reach J (M+1)) (gm : Guard M M)
    (early : ∀ t < M, Guard t t → StrongWall t)
    {y : Point} (jy : J ≤ y) (ym : y < M)
    (ny : ¬Guard M y) (g : ∀ t < y, Guard M t) (pos : 0 < J) :
    J < L+J ∧ L+J ≤ y ∧ Quiet (L+J) M ∧ Reach (L+J) M := by
  obtain ⟨ay,am,_⟩ := B.absorb stop gm early jy ym ny g
  exact ⟨B.lt.trans_le le_self_add,(add_le_add_right jy L).trans_eq ay,
    B.quiet_add B.quiet pos,B.root_add B.root pos am⟩

#print axioms advance
end Barrier
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Greatest -/

/-!
# Greatest quiet roots and guards at quiet cuts

Quiet roots are closed at their supremum. For the guard, work with
positive maps bounded by the terminal roof. The least point forced
above the cut cannot lie above it. An interior point would give a
marker contradicting quietness. At the terminal point, resetting the
roof to the cut would contradict the guard of the roof.
-/

namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (BoundedPos unguarded_bounded flatPin)
open CodexEClosureCut (Quiet)
open scoped Ordinal

/-- A nonempty family of positive quiet roots bounded by y has a greatest
quiet root through y, whether or not the supremum is attained initially. -/
theorem greatest_root {K y m : Point} (Q : Quiet K m) (R : Reach K m)
    (pos : 0 < K) (ky : K ≤ y) (ym : y ≤ m) :
    ∃ t, K ≤ t ∧ t ≤ y ∧ Quiet t m ∧ Reach t m ∧
      ∀ p, p ≤ y → Quiet p m → Reach p m → p ≤ t := by
  classical
  let upper (t : Point) := ∀ p, p ≤ y → Quiet p m → Reach p m → p ≤ t
  have yu : upper y := fun _ h _ _ => h
  obtain ⟨t,bound,least⟩ := (@wellFounded_lt Point _ _).has_min
    {s | upper s} ⟨y,yu⟩
  change upper t at bound
  have kt := bound K ky Q R
  have ty := le_of_not_gt (least y yu)
  have cof (a : Point) (at' : a < t) :
      ∃ p, a < p ∧ p ≤ t ∧ Quiet p m ∧ Reach p m := by
    have no : ¬upper a := fun h => least a h at'
    unfold upper at no
    push Not at no
    obtain ⟨p,py,q,r,ap⟩ := no
    exact ⟨p,ap,bound p py q r,q,r⟩
  have qt : Quiet t m := by
    intro n x z e low hi i hn sm
    obtain ⟨p,hp,pt,q,_⟩ := cof _ sm
    exact q _ _ _ e (pt.trans low) hi _ hn hp
  refine ⟨t,kt,ty,qt,?_,bound⟩
  by_contra bad
  apply bad
  apply reach_of_roots (pos.trans_le kt) (ty.trans ym)
  intro a ha
  obtain ⟨p,hp,pt,_,r⟩ := cof _ ha
  exact ⟨p,hp,pt.lt_of_ne (fun eq => bad (eq ▸ r)),r⟩

variable {K L m p : Point}

/-- A finite lower bound valid for all bounded positive maps fixing m. -/
private def Held (K m p : Point) : Prop :=
  ∃ D : Finset Point, (∀ z ∈ D, z ≤ m) ∧ ∀ f, BoundedPos m D f → K ≤ f p

/-- Below the first held point, an entire finite prefix can be put below K. -/
private theorem compress_held (kp : K < p) (pm : p ≤ m) (held : Held K m p)
    (first : ∀ t, K ≤ t → t < p → ¬ Held K m t)
    (G : Finset Point) (gl : ∀ z ∈ G, z ≤ m) :
    ∃ f, BoundedPos m G f ∧ K ≤ f p ∧ f p ≤ m ∧ ∀ z ∈ G, z < p → f z < K := by
  classical
  obtain ⟨D,dl,test⟩ := held
  let H := insert K (G.filter (· < p))
  have kh : K ∈ H := Finset.mem_insert_self _ _
  have ne : H.Nonempty := ⟨_,kh⟩
  let t := H.max' ne
  have kt : K ≤ t := H.le_max' _ kh
  have tp : t < p := by
    have tm : t ∈ H := H.max'_mem ne
    rcases Finset.mem_insert.mp tm with eq|mem
    exacts [eq.trans_lt kp,(Finset.mem_filter.mp mem).2]
  have ng := first _ kt tp
  let V := insert p (insert t (D ∪ G))
  have vl : ∀ z ∈ V, z ≤ m := by
    intro z hz
    simp only [V,Finset.mem_insert,Finset.mem_union] at hz
    rcases hz with rfl|rfl|h|h
    exacts [pm,tp.le.trans pm,dl _ h,gl _ h]
  unfold Held at ng
  push Not at ng
  obtain ⟨f,r,ft⟩ := ng V vl
  have dg : D ⊆ V := by intro z hz; simp [V,hz]
  have gg : G ⊆ V := by intro z hz; simp [V,hz]
  have tv : t ∈ V := by simp [V]
  refine ⟨f,r.sub gg,test f (r.sub dg),r.bound p (by simp [V]),?_⟩
  intro z hz zp
  have zt : z ≤ t := H.le_max' _ (by simp [H,hz,zp])
  rcases zt.eq_or_lt with rfl|lt
  exacts [ft,(r.pos.mono _ (gg hz) _ tv lt).trans ft]

private theorem held_cut (Q : Quiet K m) (pos : 0 < K)
    (km : K < m) (Gm : Guard m m) : Held K m K := by
  classical
  have top : Held K m m := ⟨∅,by simp,fun _ r => km.le.trans_eq r.fixRoof.symm⟩
  obtain ⟨p,⟨kp,pm,held⟩,least⟩ := (@wellFounded_lt Point _ _).has_min
    {t | K ≤ t ∧ t ≤ m ∧ Held K m t} ⟨m,km.le,le_rfl,top⟩
  rcases kp.eq_or_lt with eq|kp
  · exact eq.symm ▸ held
  have first : ∀ t, K ≤ t → t < p → ¬ Held K m t :=
    fun t kt tp h => least t ⟨kt,tp.le.trans pm,h⟩ tp
  have compress := compress_held kp pm held first
  exfalso
  rcases pm.eq_or_lt with rfl|lt
  · obtain ⟨D,_,lo,guard⟩ := Gm
    obtain ⟨f,P,hi,bd,sm⟩ := compress D lo
    have g := guard _ (Q.lower P.pos lo sm hi bd)
    rw [Function.update_self] at g
    exact km.not_ge g
  have mark := Q.marker pos kp (by
    intro G gl
    obtain ⟨f,P,hi,bd,sm⟩ := compress G (fun z hz => (gl _ hz).trans lt.le)
    exact ⟨f,P.pos,hi,bd,sm⟩)
  let A : Finset Point := {0,K,K+1,p,p+1}
  have al : ∀ z ∈ A, z ≤ m := by
    simp [A,km.le,lt.le,Order.add_one_le_of_lt km,Order.add_one_le_of_lt lt]
  obtain ⟨f,P,hi,_,lo⟩ := compress A al
  have v := P.pos.keep _ _ _ mark (by
    intro i hi
    interval_cases i <;> simp [A,flatPin,cons])
  have fp := P.pos.mono p (by simp [A]) (p+1) (by simp [A]) (lt_add_one _)
  have fk := lo K (by simp [A]) kp
  have bad : f K = f p := Q 2 _ _ v (hi.trans fp.le)
    (P.bound (p+1) (by simp [A])) 1 (by decide) fk
  exact fk.not_ge (hi.trans_eq bad.symm)

/-- Quietness alone suffices at every cut above L in the closed terminal interval. -/
theorem Base.guard_of_quiet {K L m : Point} (B : Base L m) (Q : Quiet K m)
    (lk : L ≤ K) (km : K < m) (stop : ¬Reach L (m+1))
    (Gm : Guard m m) (Gl : Guard m L) : Guard m K := by
  rcases lk.eq_or_lt with rfl|lt
  · exact Gl
  obtain ⟨D,lo,test⟩ := held_cut Q (B.pos.trans lt) km Gm
  by_contra bad
  obtain ⟨f,P,down⟩ := unguarded_bounded B.toTop stop Gl Gm lt km bad lo
  exact down.not_ge (test f P)

/-- In particular the greatest quiet root is guarded. -/
theorem Base.guard_quiet {K L m : Point} (B : Base L m) (Q : Quiet K m)
    (R : Reach K m) (lk : L ≤ K) (km : K < m) (stop : ¬Reach L (m+1))
    (Gm : Guard m m) (Gl : Guard m L) : Guard m K := by
  have h := JointPinsCoreHardWalls.reach_le R
  exact B.guard_of_quiet Q lk (h.lt_of_ne km.ne) stop Gm Gl

#print axioms greatest_root
#print axioms Base.guard_of_quiet
#print axioms Base.guard_quiet

end LogicUnity.CrossRepo.CodexEClosure

/-! ## Escape -/

/-! Tests that prevent a drop at a quiet cut already yield a barrier
below its first square block. Conversely, the absence of such barriers
gives a strict predecessor reaching the cut for every finite test. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Quiet Control succ_below)
open scoped Ordinal

variable {J M d t : Point}

theorem Relative.of_control (base : Relative J d M J) (td : t < d)
    (c : Control J t) : Relative J d M t := by
  classical
  obtain ⟨D,jD,_,dl,g⟩ := base
  obtain ⟨V,vl,force⟩ := c
  let H := insert t (D ∪ V)
  have dh : D ⊆ H := by intro z hz; simp [H,hz]
  have vh : V ⊆ H := by intro z hz; simp [H,hz]
  refine ⟨H,dh jD,Finset.mem_insert_self _ _,?_,?_⟩
  · intro z hz
    simp only [H,Finset.mem_insert,Finset.mem_union] at hz
    rcases hz with rfl|h|h
    exacts [td.le,dl _ h,(vl _ h).trans (Order.add_one_le_of_lt td)]
  intro F f sub P b hb jb bm out
  have fj := (g F f (Finset.Subset.trans dh sub) P b hb jb bm out).1
  exact ⟨fj,force f (P.sub (Finset.Subset.trans vh sub)) fj⟩

theorem Relative.next (a : Relative J d M t) (td : t < d) : Relative J d M (t+1) := by
  classical
  obtain ⟨D,jD,tD,dl,g⟩ := a
  let H := insert (t+1) D
  have dh : D ⊆ H := Finset.subset_insert _ _
  refine ⟨H,dh jD,Finset.mem_insert_self _ _,?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    exacts [Order.add_one_le_of_lt td,dl _ h]
  intro F f sub P b hb jb bm out
  obtain ⟨fj,ft⟩ := g F f (Finset.Subset.trans dh sub) P b hb jb bm out
  have inc := P.mono _ (sub (dh tD)) _ (sub (Finset.mem_insert_self _ _)) (lt_add_one t)
  exact ⟨fj,Order.add_one_le_of_lt (ft.trans_lt inc)⟩

theorem QuietEscape (Q : CodexEClosureCut.Quiet J M) (R : Reach J M) (pos : 0 < J)
    (jd : J < d) (dm : d ≤ M) (small : d < J+ω*ω) (succ : ∃ t, d = t+1)
    (test : Relative J d M J) : Barrier J d M := by
  have before (u : Point) (ju : J ≤ u) (ud : u < d) : Relative J d M u :=
    test.of_control ud (Q.square pos u ju (ud.trans small) (ud.trans_le dm))
  refine ⟨jd,dm,R,Q,fun u ju ud => ?_⟩
  rcases ud.eq_or_lt with eq|lt
  · subst u
    obtain ⟨t,rfl⟩ := succ
    exact (before t (Order.le_of_lt_add_one jd) (lt_add_one _)).next (lt_add_one _)
  exact before u ju lt

theorem succ_below_square (h : t < J+ω*ω) : t+1 < J+ω*ω := by
  rcases lt_or_ge t J with tj|jt
  · exact (Order.add_one_le_of_lt tj).trans_lt
      (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos))
  have e := Ordinal.add_sub_cancel_of_le jt
  have gap := (add_lt_add_iff_left J).mp (e.trans_lt h)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : t-J < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod (t-J) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  have a := e.symm.trans_lt (add_lt_add_right lt J)
  have b : J+ω*((n+1 : ℕ) : Point) < J+ω*ω :=
    add_lt_add_right ((Ordinal.isNormal_mul_right omega0_pos).strictMono
      (Ordinal.natCast_lt_omega0 _)) J
  rw [Nat.cast_succ,mul_add,mul_one,← add_assoc] at a b
  exact (succ_below a).trans b

/-- A barrier-free interval forces every finite diagram below the square
to occur with its base at a strict predecessor that reaches J. -/
theorem finite_escape_insert (Q : Quiet J M) (R : Reach J M) (pos : 0 < J)
    (top : J+ω*ω ≤ M) (none : ∀ d, ¬ Barrier J d M)
    (F : Finset Point) (lo : ∀ x ∈ F, x < J+ω*ω) :
    ∃ f, PosMap (insert J F) f ∧ f J < J ∧ Reach (f J) J := by
  classical
  let H := insert J F
  have jh : J ∈ H := Finset.mem_insert_self _ _
  have ne : H.Nonempty := ⟨J,jh⟩
  let t := H.max' ne
  have jt : J ≤ t := H.le_max' _ jh
  have lt : t < J+ω*ω := by
    have ht : t ∈ H := H.max'_mem ne
    rcases Finset.mem_insert.mp ht with eq|h
    · exact eq.trans_lt (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos))
    exact lo _ h
  have small := succ_below_square lt
  by_contra bad
  apply none (t+1)
  apply QuietEscape Q R pos (jt.trans_lt (lt_add_one _)) (small.le.trans top) small ⟨t,rfl⟩
  refine ⟨H,jh,jh,fun z hz => (H.le_max' z hz).trans (lt_add_one _).le,?_⟩
  intro G f sub P b hb jb bm out
  have fj : J ≤ f J := by
    by_contra! drop
    have r : Reach (f J) (f b) := P.keep 0 _ _ (R.lower jb bm) (fun _ _ => ⟨sub jh,hb⟩)
    exact bad ⟨f,P.sub sub,drop,r.lower drop.le out⟩
  exact ⟨fj,fj⟩

theorem finite_escape (Q : Quiet J M) (R : Reach J M) (pos : 0 < J)
    (top : J+ω*ω ≤ M) (none : ∀ d, ¬ Barrier J d M)
    (F : Finset Point) (lo : ∀ x ∈ F, x < J+ω*ω) :
    ∃ f, PosMap F f ∧ f J < J ∧ Reach (f J) J := by
  obtain ⟨f,P,drop,r⟩ := finite_escape_insert Q R pos top none F lo
  exact ⟨f,P.sub (Finset.subset_insert _ _),drop,r⟩

#print axioms QuietEscape
#print axioms finite_escape_insert
#print axioms finite_escape

end LogicUnity.CrossRepo.CodexEClosure

/-! ## Global -/

/-! The greatest quiet root in a hypothetical failure of closure.
Every small finite diagram at this root is realized with the root moved
strictly to the left, to a point which itself reaches the terminal roof. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Quiet)
open DotEClosurePrincipalDesert (S C)

structure UnblockedRoot (L M y J : Point) : Prop where
  base : Base L M
  roof : Guard M M
  end_reach : ¬Reach L (M+1)
  least : ∀ t < M, Guard t t → StrongWall t
  small : M < S
  first : ∀ t < y, Guard M t
  bad : ¬ Guard M y
  below : y < M
  lower : L ≤ J
  start : J ≤ y
  quiet : Quiet J M
  root : Reach J M
  none : ∀ d, ¬Barrier J d M

namespace UnblockedRoot
variable {y : Point} (H : UnblockedRoot L M y J)
include H

theorem pos : 0 < J := H.base.pos.trans_le H.lower
theorem jm : J < M := H.start.trans_lt H.below
theorem stop : ¬Reach J (M+1) := H.base.stop_at H.end_reach H.lower H.jm.le

theorem interval (gl : Guard M L) : J+ω*ω ≤ y := by
  have gj := H.base.guard_quiet H.quiet H.root H.lower H.jm H.end_reach H.roof gl
  exact le_of_not_gt fun h =>
    H.bad (H.quiet.guard_square H.pos gj H.start h H.below)

theorem escape (gl : Guard M L) (F : Finset Point) (lo : ∀ x ∈ F, x < J+ω*ω) :
    ∃ f, PosMap (insert J F) f ∧ f J < J ∧ Reach (f J) M := by
  obtain ⟨f,P,drop,r⟩ := finite_escape_insert H.quiet H.root H.pos
    ((H.interval gl).trans H.below.le) H.none F lo
  exact ⟨f,P,drop,reach_trans r H.root⟩

theorem no_link {z : Point} : ¬ Link J z M :=
  fun a => H.none _ a.barrier

theorem crossing (gl : Guard M L) :
    ∃ (n : ℕ) (u v : ℕ → Point), E n u v ∧ y ≤ v n ∧ v n ≤ M ∧
      ∃ i < n, J ≤ u i ∧ u i < y ∧ u i < v i := by
  have no : ¬Quiet y M := fun q =>
    H.bad (H.base.guard_of_quiet q (H.lower.trans H.start) H.below H.end_reach H.roof gl)
  unfold Quiet at no
  push Not at no
  obtain ⟨n,u,v,e,l,m,i,h,hi,ne⟩ := no
  have low := le_of_not_gt fun lt => ne (H.quiet _ _ _ e (H.start.trans l) m i h lt)
  exact ⟨n,u,v,e,l,m,i,h,low,hi,(e.shape.le _ h.le).lt_of_ne ne⟩

end UnblockedRoot

theorem gap_last_root (gap : S < C) :
    ∃ L M y J : Point, UnblockedRoot L M y J ∧ Guard M L ∧ L*ω*ω ≤ J ∧ J+ω*ω ≤ y ∧
      (∀ t, t ≤ y → Quiet t M → Reach t M → t ≤ J) ∧
      (∀ F : Finset Point, (∀ x ∈ F, x < J+ω*ω) →
        ∃ f, PosMap (insert J F) f ∧ f J < J ∧ Reach (f J) M) := by
  obtain ⟨L,M,y,pos,ly,ym,ms,B,gm,ny,g,stop,early,bar,_,_,_⟩ := gap_second_bound gap
  have lk : L ≤ L*ω := (le_self_add : L ≤ L+L*ω).trans_eq (mul_abs L)
  have ky : L*ω ≤ y := ((le_self_add : L*ω ≤ L*ω+L*ω*ω).trans_eq (mul_abs (L*ω))).trans ly
  obtain ⟨J,kj,jy,q,r,last⟩ := greatest_root B.quiet_mul bar.root (pos.trans_le lk) ky ym.le
  have absorb {p d : Point} (B' : Barrier p d M) (lp : L ≤ p) (py : p ≤ y) : d+J=J := by
    obtain ⟨ay,am,_⟩ := B'.absorb (B.stop_at stop lp (reach_le B'.root)) gm early py ym ny g
    exact le_antisymm (last _ ((add_le_add_right jy d).trans_eq ay)
      (B'.quiet_add q (pos.trans_le (lk.trans kj))) (B'.root_add r (pos.trans_le (lk.trans kj)) am)) le_add_self
  have none : ∀ d, ¬Barrier J d M := fun d b =>
    b.lt.not_ge ((le_self_add : d ≤ d+J).trans_eq (absorb b (lk.trans kj) jy))
  have H : UnblockedRoot L M y J := ⟨B,gm,stop,early,ms,g,ny,ym,lk.trans kj,jy,q,r,none⟩
  have abs := absorb bar lk ky
  have kj' : L*ω + J = J := le_antisymm
    ((add_le_add_left bar.lt.le J).trans_eq abs) le_add_self
  have gl := bar.guarded gm le_rfl bar.lt.le
  have ly' : L < y := lk.trans_lt (ky.lt_of_ne (fun e => ny (e ▸ gl)))
  have gl' := g L ly'
  exact ⟨L,M,y,J,H,gl',omega_mul_bound (pos.trans_le lk) kj',
    H.interval gl',last,H.escape gl'⟩

#print axioms UnblockedRoot.crossing
#print axioms UnblockedRoot.no_link
#print axioms gap_last_root
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Translate -/

namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Quiet)
open DotEClosurePrincipalDesert (S C)
variable {K p d t : Point}

theorem Barrier.translate (B : Barrier p d M) (A : Base L M) (stop : ¬Reach L (M+1))
    (ld : L ≤ d) (am : d+M=M) (r : Reach (d+K) M) (q : Quiet (d+K) M)
    (C : Barrier K t M) : Barrier (d+K) (d+t) M := by
  classical
  refine ⟨add_lt_add_right C.lt d,(add_le_add_right C.le d).trans_eq am,r,q,?_⟩
  intro w jw wt
  have dw := (le_self_add : d ≤ d+K).trans jw
  have kw : K ≤ w-d := by rw [←add_le_add_iff_left d,add_sub dw]; exact jw
  obtain ⟨V,kV,wV,low,test⟩ := C.control _ kw (Ordinal.sub_le.mpr wt)
  obtain ⟨D,_,dd,old,force⟩ := B.control d B.lt.le le_rfl
  let X := insert (0 : Point) V
  let U := X.image (d+·) ∪ D
  have incl : D ⊆ U := Finset.subset_union_right
  have inX : V ⊆ X := Finset.subset_insert _ _
  have tr {x} (h : x ∈ X) : d+x ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have jw' := tr (inX kV)
  have uw : w ∈ U := (add_sub dw) ▸ tr (inX wV)
  have xl : ∀ x ∈ X, x ≤ t := fun x h =>
    (Finset.mem_insert.mp h).elim (fun e => e.le.trans zero_le) (low _)
  refine ⟨U,jw',uw,?_,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact add_le_add_right (xl x hx) d
    exact (old _ h).trans le_self_add
  intro F f sub P b hb jb bm out
  have db := (le_self_add : d ≤ d+K).trans jb
  have fj := sub jw'
  have fd := sub (incl dd)
  have high : d ≤ f d := (force _ _ (Finset.Subset.trans incl sub) P _ hb
    (B.lt.le.trans db) bm (B.lt.le.trans ((le_self_add : d ≤ d+K).trans out))).2
  have up (x) (hx : x ∈ F) (dx : d ≤ x) : d ≤ f x := by
    rcases dx.eq_or_lt with e|e
    · rwa [←e]
    exact high.trans (P.mono _ fd _ hx e).le
  have ord : f (d+K) ≤ f w := by
    rcases jw.eq_or_lt with e|e
    exacts [(congrArg f e).le,(P.mono _ fj _ (sub uw) e).le]
  have wm := (add_le_add_right C.le d).trans_eq am
  rcases le_or_gt (f (d+K)) M with top|top
  case inr =>
    exact ⟨(reach_le r).trans top.le,(wt.trans wm).trans (top.le.trans ord)⟩
  have cap (z) (hz : z ∈ F) (zm : z ≤ M) : f z ≤ M := by
    rcases lt_or_ge z (d+K) with z'|z'
    · exact (P.mono _ hz _ fj z').le.trans top
    have rf : Reach (f (d+K)) (f z) :=
      P.keep 0 _ _ (r.lower z' zm) (fun _ _ => ⟨fj,hz⟩)
    exact le_of_not_gt fun h => A.stop_at stop (ld.trans (up _ fj le_self_add)) top
      (rf.lower (top.trans (lt_add_one _).le) (Order.add_one_le_of_lt h))
  let Y := insert (b-d) X
  have add : X ⊆ Y := Finset.subset_insert _ _
  have inc : Y.image (d+·) ⊆ F := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_insert.mp hx with e|m
    · rwa [e,add_sub db]
    exact sub (tr m)
  have lm : ∀ x ∈ Y, x ≤ M := fun x h =>
    (Finset.mem_insert.mp h).elim
      (fun e => e.le.trans (Ordinal.sub_le.mpr (bm.trans_eq am.symm)))
      fun i => (xl _ i).trans C.le
  have localM : Local d (M+1) := B.local_rows fun x h =>
    (add_le_add_right (Order.le_of_lt_add_one h) d).trans_eq am
  have Z := subtract_map localM (P.sub inc) high (add (Finset.mem_insert_self _ _))
    (fun _ h => (lm _ h).trans_lt (lt_add_one _)) (fun z h => by
      have hh : d+z ∈ F := inc (Finset.mem_image_of_mem _ h)
      exact (cap _ hh ((add_le_add_right (lm z h) d).trans_eq am)).trans_lt
        (by simpa only [am] using add_lt_add_right (lt_add_one M) d))
  have byY : b-d ∈ Y := Finset.mem_insert_self _ _
  have bb : K ≤ b-d := by rw [←add_le_add_iff_left d,add_sub db]; exact jb
  have bo : K ≤ f (d+(b-d))-d := by
    rw [add_sub db,←add_le_add_iff_left d,add_sub (up _ hb db)]
    exact out
  obtain ⟨a,c⟩ := test Y _ (Finset.Subset.trans inX add) Z _ byY bb (lm _ byY) bo
  change w-d ≤ f (d+(w-d))-d at c
  rw [add_sub dw] at c
  exact ⟨(add_le_add_right a d).trans_eq (add_sub (up _ fj le_self_add)),
    (add_sub dw).symm.le.trans ((add_le_add_right c d).trans_eq (add_sub (up _ (sub uw) dw)))⟩

#print axioms Barrier.translate
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Sup -/

namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open CodexEClosureCut (Quiet)
open DotEClosurePrincipalDesert (S C)
variable {Y p d : Point}

def Endpoint (L M Y d : Point) : Prop :=
  ∃ p, L ≤ p ∧ p ≤ Y ∧ Barrier p d M

theorem gap_endpoints (gap : S < C) :
    ∃ L M Y J : Point, Base L M ∧ Guard M M ∧ ¬Reach L (M+1) ∧
      (∀ t < M, Guard t t → StrongWall t) ∧ M < S ∧ (∀ t < Y, Guard M t) ∧
      ¬Guard M Y ∧ Y < M ∧ L < J ∧ L*ω*ω ≤ J ∧ J ≤ Y ∧ Quiet J M ∧ Reach J M ∧
      (∀ d, ¬Barrier J d M) ∧ (∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J) ∧
      (∀ d, Endpoint L M Y d → d < J ∧ d+J=J) := by
  classical
  obtain ⟨L,M,Y,pos,ly,ym,ms,A,gm,ny,g,stop,early,bar,_,_,_⟩ := gap_second_bound gap
  have lk : L ≤ L*ω := (le_self_add : L ≤ L+L*ω).trans_eq (mul_abs L)
  have ky : L*ω ≤ Y := ((le_self_add : L*ω ≤ L*ω+L*ω*ω).trans_eq (mul_abs (L*ω))).trans ly
  let E := Endpoint L M Y
  have start : E (L*ω+1+1) := ⟨_,lk,ky,bar⟩
  have facts : ∀ d, E d → d < Y ∧ d+Y=Y ∧ d+M=M := by
    rintro d ⟨p,lp,py,B⟩
    have t := B.absorb (A.stop_at stop lp (reach_le B.root)) gm early py ym ny g
    exact ⟨lt_of_not_ge fun h => ny (B.guarded gm py h),t.1,t.2.1⟩
  have join : ∀ a b, E a → E b → E (a+b) := by
    intro a b ea eb
    obtain ⟨_,ay,am⟩ := facts a ea
    obtain ⟨p,lp,py,B⟩ := ea
    obtain ⟨q,lq,qy,D⟩ := eb
    have R := B.root_add D.root (pos.trans_le lq) am
    have Q := B.quiet_add D.quiet (pos.trans_le lq)
    exact ⟨a+q,lq.trans le_add_self,(add_le_add_right qy a).trans_eq ay,
      B.translate A stop (lp.trans B.lt.le) am R Q D⟩
  let ub (t : Point) := ∀ d, E d → d ≤ t
  have upper : ub Y := fun d e => (facts d e).1.le
  obtain ⟨J,cap,least⟩ := (@wellFounded_lt Point _ _).has_min {j | ub j} ⟨Y,upper⟩
  have jy : J ≤ Y := le_of_not_gt (least Y upper)
  have lj := (lk.trans_lt bar.lt).trans_le (cap _ start)
  have strict (d) (E' : E d) : d < J := by
    exact (lt_add_of_pos_right d ((pos.trans_le lk).trans bar.lt)).trans_le (cap _ (join _ _ E' start))
  have many (e) (small : e < J) : ∃ d, E d ∧ e < d := by
    by_contra! bad
    exact least e (fun d h => bad d h) small
  have abs (d) (h : E d) : d+J=J := by
    apply le_antisymm _ le_add_self
    by_contra! high
    have less : J-d < J := sub_lt (strict d h).le high
    obtain ⟨b,u,v⟩ := many _ less
    exact (cap _ (join _ _ h u)).not_gt
      ((add_sub (strict d h).le).symm.trans_lt (add_lt_add_right v d))
  have Q : Quiet J M := by
    intro n x y e l m i hi sm
    obtain ⟨d,up,xd⟩ := many _ sm
    have dj := strict d up
    obtain ⟨p,lp,py,B⟩ := up
    exact B.low_pin e (dj.trans_le l) m i hi xd.le
  have R : Reach J M := by
    apply reach_of_roots (pos.trans lj) (jy.trans ym.le)
    intro e ej
    obtain ⟨d,up,ed⟩ := many _ ej
    have dj := abs d up
    have dm := (facts d up).2.2
    obtain ⟨p,lp,py,B⟩ := up
    exact ⟨d+L,ed.trans_le le_self_add,(add_lt_add_right lj d).trans_eq dj,B.root_add A.toTop pos dm⟩
  have kj : L*ω + J = J := le_antisymm
    ((add_le_add_left bar.lt.le J).trans_eq (abs _ start)) le_add_self
  have bound := omega_mul_bound (pos.trans_le lk) kj
  refine ⟨L,M,Y,J,A,gm,stop,early,ms,g,ny,ym,lj,bound,jy,Q,R,?_,?_,fun d h => ⟨strict d h,abs d h⟩⟩
  · intro d B
    exact B.lt.not_ge (cap _ ⟨J,lj.le,jy,B⟩)
  intro e small
  obtain ⟨d,up,ed⟩ := many _ small
  have dj := strict d up
  have a := abs d up
  obtain ⟨p,lp,py,B⟩ := up
  exact ⟨p,d,ed,dj,B,a⟩

#print axioms gap_endpoints
end LogicUnity.CrossRepo.CodexEClosure

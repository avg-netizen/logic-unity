import LogicUnity.CrossRepo.ImageCoreCofinalLiftLadders

/-!
# First heads admitting a specified number of roofs

Restrict all points to one positive terminal class in a prescribed
tail. An active roof makes the same pair recur cofinally below the
roof. Reflecting any finite number of these rows at once produces
a strictly earlier head with that many roofs. In particular, at the
least head admitting n roofs, none of its tested roofs is active.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

def Inside (F : Finset Ω) (b d x : Ω) := b < x ∧ x < d ∧ Tests F d x
def Active (z : Ω) := ∃ c, z < c ∧ Reach z c

theorem Pin.active (k : Pin a b) : Active a := ⟨b,k.lt,k.reach⟩

def Many (F : Finset Ω) (b d : Ω) (n : ℕ) (a : Ω) :=
  Inside F b d a ∧ ∃ (p : Ω) (q : ℕ → Ω), Inside F b d p ∧
    (∀ i < n, Inside F b d (q i) ∧ Fact [a,p,q i] 1) ∧
    ∀ i j, i < j → j < n → q i < q j

def Earliest (F : Finset Ω) (b d : Ω) (n : ℕ) (a : Ω) :=
  Many F b d n a ∧ ∀ x, Many F b d n x → a ≤ x

theorem Tests.transfer (v : Tests F d x) (u : PosCopy a G f) (sub : F ⊆ G)
    (low : ∀ y ∈ F, y < a) (i : x ∈ G) : Tests F d (f x) :=
  fun xs l t => ⟨t.1,positive_type low u sub i xs l t.1 (v _ _ t).2⟩

theorem Active.recurring (v : Active z) (k : Tests F d z) (low : ∀ t ∈ F, t < x)
    (h : Fact [x,y,z] 1) (u : p < z) :
    ∃ r, p < r ∧ r < z ∧ Tests F d r ∧ Fact [x,y,r] 1 := by
  obtain ⟨c,e,w⟩ := v
  obtain ⟨xy,yz⟩ := triple_shape h
  let G := insert p (insert x (insert y (insert z F)))
  have sub : F ⊆ G := by intro a i; simp [G,i]
  have ia : x ∈ G := by simp [G]
  have ib : y ∈ G := by simp [G]
  have iz : z ∈ G := by simp [G]
  have ip : p ∈ G := by simp [G]
  have xz := xy.trans yz
  have below (a) (i : a ∈ G) : a < c := by
    simp only [G,Finset.mem_insert] at i
    rcases i with i|i|i|i|i
    exacts [i.trans_lt (u.trans e),i.trans_lt (xz.trans e),i.trans_lt (yz.trans e),
      i.trans_lt e,((low _ i).trans xz).trans e]
  obtain ⟨f,t,m⟩ := w.2 _ below
  have row := t.2.2 [x,y,z] 1 (by simp [ia,ib,iz]) h
  simp only [List.map_cons,List.map_nil,t.2.1 _ ia xz,t.2.1 _ ib yz] at row
  exact ⟨_,(t.2.1 _ ip u).symm.trans_lt (t.1 _ ip _ iz u),m _ iz,
    k.transfer t sub (fun _ i => (low _ i).trans xz) iz,row⟩

theorem Active.roofs (v : Active z) (k : Tests F d z) (low : ∀ t ∈ F, t < x)
    (h : Fact [x,y,z] 1) :
    ∃ q : ℕ → Ω, StrictMono q ∧ ∀ i, q i < z ∧ Tests F d (q i) ∧ Fact [x,y,q i] 1 := by
  let A := {p : Ω // p < z}
  have e (p : A) : ∃ r : A, p.1 < r.1 ∧ Tests F d r.1 ∧ Fact [x,y,r.1] 1 := by
    obtain ⟨r,j,w,t,u⟩ := v.recurring k low h p.2
    exact ⟨⟨r,w⟩,j,t,u⟩
  choose s t using e
  let p (n : ℕ) : A := s^[n] ⟨y,(triple_shape h).2⟩
  exact ⟨fun n => (s (p n)).1,strictMono_nat_of_lt_succ (fun n => by
    have m : p (n+1) = s (p n) := by simp [p,Function.iterate_succ_apply']
    rw [m]; exact (t _).1),fun i => ⟨(s (p i)).2,(t _).2⟩⟩

/-- Reflect a finite family of shorter roofs into another family of
the same size, with all terminal tests retained. -/
theorem many_earlier (h : Fact [x,y,z] 1) (zx : z ≤ d) (low : ∀ t ∈ F, t ≤ b)
    (vx : Inside F b d x) {q : ℕ → Ω}
    (w : ∀ i < n, q i < z ∧ Tests F d (q i) ∧ Fact [x,y,q i] 1)
    (e : ∀ i j, i < j → j < n → q i < q j) :
    ∃ a < x, Many F b d n a := by
  obtain ⟨xy,yz⟩ := triple_shape h
  let G := insert b (insert x (insert y (F ∪ (Finset.range n).image q)))
  have sub : F ⊆ G := by intro a i; simp [G,i]
  have ia : x ∈ G := by simp [G]
  have ib : y ∈ G := by simp [G]
  have iz : b ∈ G := by simp [G]
  have iq (i) (u : i < n) : q i ∈ G := by
    have t := Finset.mem_image_of_mem q (Finset.mem_range.mpr u)
    simp [G,t]
  have xz := xy.trans yz
  have below (a) (i : a ∈ G) : a < z := by
    simp only [G,Finset.mem_insert,Finset.mem_union] at i
    rcases i with i|i|i|i|i
    · exact i.trans_lt (vx.1.trans xz)
    · exact i.trans_lt xz
    · exact i.trans_lt yz
    · exact ((low _ i).trans_lt vx.1).trans xz
    obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp i
    exact (w _ (Finset.mem_range.mp m)).1
  obtain ⟨f,t,fy,m⟩ := (triple_iff xy yz).mp h _ ib below
  have subF (a) (i : a ∈ F) := (low _ i).trans_lt vx.1
  have ax := (t.1 _ ia _ ib xy).trans_eq fy
  have ba := (t.2.1 _ iz vx.1).symm.trans_lt (t.1 _ iz _ ia vx.1)
  refine ⟨f x,ax,⟨ba,ax.trans vx.2.1,vx.2.2.transfer t sub subF ia⟩,
    x,f ∘ q,vx,?_,?_⟩
  · intro i u
    obtain ⟨_,test,v⟩ := w _ u
    have r := t.2.2 [x,y,q i] 1 (by simp [ia,ib,iq i u]) v
    simp only [List.map_cons,List.map_nil,fy] at r
    exact ⟨⟨vx.1.trans (triple_shape r).2,(m _ (iq i u)).trans_le zx,
      test.transfer t sub subF (iq i u)⟩,r⟩
  exact fun i j l u => t.1 _ (iq i (l.trans u)) _ (iq j u) (e i j l u)

theorem Earliest.no_active (m : Earliest F b d n a) (low : ∀ t ∈ F, t ≤ b)
    (u : Inside F b d x) (v : x ≤ a) (h : Fact [x,y,z] 1)
    (e : z ≤ d) (k : Tests F d z) : ¬Active z := by
  intro r
  obtain ⟨q,t,w⟩ := r.roofs k (fun _ i => (low _ i).trans_lt u.1) h
  obtain ⟨j,l,f⟩ := many_earlier (n:=n) h e low u (q:=q)
    (fun i _ => w i) (fun _ _ l _ => t l)
  exact (l.trans_le v).not_ge (m.2 _ f)

theorem Earliest.no_pin (m : Earliest F b d n a) (low : ∀ t ∈ F, t ≤ b)
    (u : Inside F b d p) (v : p ≤ a) (h : Fact [x,y,z] 1) (px : p ≤ x)
    (k : Tests F d x) : ¬Pin p z := by
  intro pin
  obtain ⟨xy,yz⟩ := triple_shape h
  let G := insert b (insert x (insert y (insert z F)))
  have sub : F ⊆ G := by intro a i; simp [G,i]
  have ia : x ∈ G := by simp [G]
  have ib : y ∈ G := by simp [G]
  have iz : z ∈ G := by simp [G]
  have il : b ∈ G := by simp [G]
  have l (t) (i : t ∈ F) := (low _ i).trans_lt u.1
  have below (a) (i : a ∈ G) : a ≤ z := by
    simp only [G,Finset.mem_insert] at i
    rcases i with i|i|i|i|i
    exacts [i.trans_le (u.1.trans pin.lt).le,i.trans_le (xy.trans yz).le,
      i.trans_le yz.le,i.le,((l _ i).trans pin.lt).le]
  obtain ⟨f,t,e,_⟩ := pin.test below
  have r := t.2.2 [x,y,z] 1 (by simp [ia,ib,iz]) h
  simp only [List.map_cons,List.map_nil,e] at r
  have fx := (t.1 _ ia _ iz (xy.trans yz)).trans_eq e
  have bf := (t.2.1 _ il u.1).symm.trans_lt (t.1 _ il _ ia (u.1.trans_le px))
  exact m.no_active low ⟨bf,fx.trans u.2.1,k.transfer t sub l ia⟩ (fx.le.trans v) r
    u.2.1.le u.2.2 pin.active

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Earliest.clear (m : Earliest F b D n a) (low : ∀ t ∈ F, t ≤ b)
    (u : Inside F b D x) (v : x ≤ a) (y : Ω) : ¬Fact [x,y,D] 1 := by
  intro h
  obtain ⟨c,e⟩ := reg_nomax reg D
  exact m.no_active low u v h le_rfl (fun _ _ => id)
    ⟨c,e,e.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩

theorem exists_earliest (n : ℕ) (low : ∀ t ∈ F, t < D) (bd : b < D) :
    ∃ a, Earliest F b D n a := by
  obtain ⟨x,y,dx,xy,_,h⟩ := all_finite_roofs reg (Iio_leastPosCoreI_countable reg)
  let z (i : ℕ) := run reg y (i+1)
  let G := insert x (insert y ((Finset.range n).image z))
  have ix : x ∈ G := by simp [G]
  have iy : y ∈ G := by simp [G]
  have iz (i) (u : i < n) : z i ∈ G := by
    have t := Finset.mem_image_of_mem z (Finset.mem_range.mpr u)
    simp [G,t]
  have high (a) (i : a ∈ G) : D ≤ a := by
    rcases Finset.mem_insert.mp i with e|e
    · exact dx.le.trans_eq e.symm
    rcases Finset.mem_insert.mp e with j|j
    · exact (dx.trans xy).le.trans_eq j.symm
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp j
    exact (dx.trans xy).le.trans (run_ge reg _ _)
  obtain ⟨f,k,u,t⟩ := screened_positive reg low high bd
  have inside (a) (i : a ∈ G) : Inside F b D (f a) :=
    ⟨(u _ i).1,(u _ i).2,t _ i⟩
  have many : Many F b D n (f x) :=
    ⟨inside _ ix,f y,f ∘ z,inside _ iy,fun i w => ⟨inside _ (iz i w),
      k.2.2 [x,y,z i] 1 (by simp [ix,iy,iz i w]) (h i)⟩,
      fun i j l w => k.1 _ (iz i (l.trans w)) _ (iz j w)
        (run_strict reg y (Nat.succ_lt_succ l))⟩
  let S := {a | Many F b D n a}
  have e : S.Nonempty := ⟨_,many⟩
  exact ⟨wellFounded_lt.min S e,wellFounded_lt.min_mem S e,
    fun _ w => wellFounded_lt.min_le (s:=S) w⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Active.roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.many_earlier
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Earliest.no_active
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Earliest.no_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.exists_earliest

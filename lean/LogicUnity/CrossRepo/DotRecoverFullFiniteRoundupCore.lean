import Mathlib.Order.WellFounded
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Basic
namespace LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore
open Function
variable {K I : Type*} {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]

/-- The original code action with its two ordinal adjoints.
All interface laws are separate hypotheses proved for the
actual action by the earlier threshold/gap and successor lemmas. -/
structure Core (K α : Type*) [LinearOrder α] where
  act : K→α→α
  lower : K→α→α
  pre : K→α→α
  app : K→K→K
  comp : K→K→K
  one : K
  act_strict : ∀ a,StrictMono (act a)
  lower_strict : ∀ a,StrictMono (lower a)
  act_id : ∀ x,act one x=x
  lower_id : ∀ x,lower one x=x
  pre_id : ∀ x,pre one x=x
  act_comp : ∀ a b x,act (comp a b) x=act a (act b x)
  lower_comp : ∀ a b x,lower (comp a b) x=lower a (lower b x)
  pre_iff : ∀ a x y,pre a x≤y↔x≤act a y
  lower_iff : ∀ a x y,lower a x≤y↔x≤pre a y
  transport : ∀ a b x,act a (pre b x)=pre (app a b) (act a x)
  adj_transport : ∀ a b x,lower b (pre a x)=pre a (lower (app a b) x)
  next : α→α
  next_mono : StrictMono next
  act_next : ∀ a x,act a (next x)=next (act a x)
  lower_next : ∀ a x,lower a (next x)=next (act a x)

variable (S : Core K α) (T : Core K β)

def right (a b : K) (x : α) : α := S.pre a (S.lower b x)
theorem right_iff (a b : K) (x y : α) :
    S.lower a x≤S.lower b y↔x≤right S a b y :=
  S.lower_iff _ _ _
theorem pre_mono (a : K) : Monotone (S.pre a) := by
  intro x y L
  exact (S.pre_iff _ _ _).mpr (L.trans ((S.pre_iff _ _ _).mp le_rfl))
theorem right_mono (a b : K) : Monotone (right S a b) :=
  (pre_mono S a).comp (S.lower_strict b).monotone
theorem pre_comp (a b : K) (x : α) :
    S.pre a (S.pre b x)=S.pre (S.comp b a) x := by
  have E (y : α) : S.pre a (S.pre b x)≤y↔S.pre (S.comp b a) x≤y := by
    rw [S.pre_iff,S.pre_iff,S.pre_iff,S.act_comp]
  exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)
theorem right_comp (a b c d : K) (x : α) :
    right S a b (right S c d x)=right S (S.comp c a) (S.comp (S.app c b) d) x := by
  unfold right
  rw [S.adj_transport,pre_comp S,S.lower_comp]
theorem lower_right (a b c : K) (x : α) :
    S.lower a (right S b c x)=right S b (S.comp (S.app b a) c) x := by
  unfold right
  rw [S.adj_transport,S.lower_comp]
theorem right_compare (a b c d : K) (x y : α) :
    right S a b x≤right S c d y↔S.lower (S.app a c) (S.lower b x)≤S.act a (S.lower d y) := by
  unfold right
  rw [S.pre_iff a,S.transport]
  exact (S.lower_iff _ _ _).symm
theorem next_right_le (x y : α) (a b c d : K) :
    right S a b (S.next x)≤right S c d (S.next y)↔
    S.act (S.comp (S.app a c) b) x≤S.act (S.comp a d) y := by
  rw [right_compare S,S.lower_next,S.lower_next,S.lower_next,S.act_next,S.next_mono.le_iff_le,S.act_comp,S.act_comp]
theorem next_right_lt (x y : α) (a b c d : K) :
    right S a b (S.next x)<right S c d (S.next y)↔
    S.act (S.comp c b) x<S.act (S.comp (S.app c a) d) y :=
  not_le.symm.trans ((not_congr (next_right_le S y x c d a b)).trans not_le)

noncomputable def roundUp (R : Set α) (x : α) (H : ∃ u∈R,x≤u) : α :=
  WellFounded.min wellFounded_lt {u | u∈R ∧ x≤u} (by obtain ⟨u,U,X⟩:=H;exact ⟨u,U,X⟩)
theorem roundUp_mem (R : Set α) (x : α) (H : ∃ u∈R,x≤u) :
    roundUp R x H∈R ∧ x≤roundUp R x H :=
  WellFounded.min_mem wellFounded_lt {u | u∈R ∧ x≤u} _
theorem roundUp_le (R : Set α) (x : α) (H : ∃ u∈R,x≤u) {y : α} (Y : y∈R) (L : x≤y) :
    roundUp R x H≤y :=
  le_of_not_gt (fun N=>WellFounded.not_lt_min wellFounded_lt {u | u∈R ∧ x≤u} ⟨Y,L⟩ N)

structure Edge (K I : Type*) where
  a : K
  i : I
  b : K
  j : I
def Weak (f : K→α→α) (x : I→α) (e : Edge K I) : Prop :=
  f e.a (x e.i)≤f e.b (x e.j)
def Strict (f : K→α→α) (x : I→α) (e : Edge K I) : Prop :=
  f e.a (x e.i)<f e.b (x e.j)

/-- The rounding is a weak-network morphism. No path or
iteration is needed. -/
theorem round_weak (R : Set α) (P : ∀ a b x,x∈R→right S a b x∈R)
    (x : I→α) (H : ∀ i,∃ u∈R,x i≤u) (e : Edge K I)
    (L : Weak S.lower x e) :
    Weak S.lower (fun i=>roundUp R (x i) (H i)) e := by
  apply (right_iff S _ _ _ _).mpr
  exact roundUp_le R _ _ (P _ _ _ (roundUp_mem R _ _).1)
    (((right_iff S _ _ _ _).mp L).trans (right_mono S _ _ (roundUp_mem R _ _).2))

abbrev Rep (K : Type*) := Bool×K×K
def val (x c : α) (r : Rep K) : α :=
  right S r.2.1 r.2.2 (if r.1 then c else x)
def post (a : K) (r : Rep K) : Rep K :=
  (r.1,r.2.1,S.comp (S.app r.2.1 a) r.2.2)
def applyRight (a b : K) (r : Rep K) : Rep K :=
  (r.1,S.comp r.2.1 a,S.comp (S.app r.2.1 b) r.2.2)
theorem lower_val (x c : α) (a : K) (r : Rep K) :
    S.lower a (val S x c r)=val S x c (post S a r) :=
  lower_right S _ _ _ _
theorem right_val (x c : α) (a b : K) (r : Rep K) :
    right S a b (val S x c r)=val S x c (applyRight S a b r) :=
  right_comp S _ _ _ _ _
theorem id_val (x c : α) (p : Bool) :
    val S x c (p,S.one,S.one)=(if p then c else x) := by
  unfold val right
  rw [S.lower_id,S.pre_id]

/-- Two-seed, finite syntax representation of one strict
witness under a common system of weak constraints.
This holds even with an infinite vertex set. -/
theorem represent_strict (x : I→α) (W : List (Edge K I)) (e : Edge K I)
    (X : ∀ w∈W,Weak S.lower x w) (L : Strict S.lower x e) (cap : α) (B : ∀ i,x i≤cap) :
    ∃ r : I→Rep K,
      (∀ w∈W,Weak S.lower (fun i=>val S (x e.i) cap (r i)) w) ∧
      Strict S.lower (fun i=>val S (x e.i) cap (r i)) e := by
  classical
  let R := Set.range (val S (x e.i) cap)
  have H (i : I) : ∃ u∈R,x i≤u :=
    ⟨cap,⟨(true,S.one,S.one),by rw [id_val];rfl⟩,B i⟩
  let z (i : I) := roundUp R (x i) (H i)
  have Z (i : I) := roundUp_mem R (x i) (H i)
  have E : z e.i=x e.i := by
    apply le_antisymm _ (Z e.i).2
    exact roundUp_le R _ _ ⟨(false,S.one,S.one),by rw [id_val];rfl⟩ le_rfl
  have P (a b : K) (u : α) (U : u∈R) : right S a b u∈R := by
    obtain ⟨r,rfl⟩:=U
    exact ⟨applyRight S a b r,(right_val S _ _ a b r).symm⟩
  choose r Q using fun i=>(Z i).1
  have q (i : I) : val S (x e.i) cap (r i)=z i := Q i
  refine ⟨r,?_ ,?_⟩
  · intro w M
    change S.lower w.a (val S (x e.i) cap (r w.i))≤S.lower w.b (val S (x e.i) cap (r w.j))
    rw [q,q]
    exact round_weak S R P x H w (X w M)
  · change S.lower e.a (val S (x e.i) cap (r e.i))<S.lower e.b (val S (x e.i) cap (r e.j))
    rw [q,q,E]
    exact L.trans_le ((S.lower_strict e.b).monotone (Z e.j).2)

structure Probe (K : Type*) where
  aSeed : Bool
  a : K
  bSeed : Bool
  b : K
def Probe.weak (p : Probe K) (S : Core K α) (x c : α) : Prop :=
  S.act p.a (if p.aSeed then c else x)≤S.act p.b (if p.bSeed then c else x)
def Probe.strict (p : Probe K) (S : Core K α) (x c : α) : Prop :=
  S.act p.a (if p.aSeed then c else x)<S.act p.b (if p.bSeed then c else x)
def weakProbe (r s : Rep K) : Probe K :=
  ⟨r.1,S.comp (S.app r.2.1 s.2.1) r.2.2,s.1,S.comp r.2.1 s.2.2⟩
def strictProbe (r s : Rep K) : Probe K :=
  ⟨r.1,S.comp s.2.1 r.2.2,s.1,S.comp (S.app s.2.1 r.2.1) s.2.2⟩
theorem val_le (x c : α) (r s : Rep K) :
    val S (S.next x) (S.next c) r≤val S (S.next x) (S.next c) s↔
    (weakProbe S r s).weak S x c := by
  unfold val weakProbe Probe.weak
  rw [show (if r.1 then S.next c else S.next x)=S.next (if r.1 then c else x) by split <;>rfl,
    show (if s.1 then S.next c else S.next x)=S.next (if s.1 then c else x) by split <;>rfl]
  exact next_right_le S _ _ _ _ _ _
theorem val_lt (x c : α) (r s : Rep K) :
    val S (S.next x) (S.next c) r<val S (S.next x) (S.next c) s↔
    (strictProbe S r s).strict S x c := by
  unfold val strictProbe Probe.strict
  rw [show (if r.1 then S.next c else S.next x)=S.next (if r.1 then c else x) by split <;>rfl,
    show (if s.1 then S.next c else S.next x)=S.next (if s.1 then c else x) by split <;>rfl]
  exact next_right_lt S _ _ _ _ _ _

def FiniteAgreement (N : ℕ→α) (M : ℕ→β) : Prop :=
  ∀ n (x : α) (V : List (Probe K)),∃ y : β,∀ p∈V,
    (p.weak S x (N n)↔p.weak T y (M n)) ∧
    (p.strict S x (N n)↔p.strict T y (M n))
variable (Comp : S.comp=T.comp) (App : S.app=T.app)
include Comp App in
theorem post_eq (a : K) (r : Rep K) : post S a r=post T a r := by simp [post,Comp,App]
include Comp App in
theorem weakProbe_eq (r s : Rep K) : weakProbe S r s=weakProbe T r s := by simp [weakProbe,Comp,App]
include Comp App in
theorem strictProbe_eq (r s : Rep K) : strictProbe S r s=strictProbe T r s := by simp [strictProbe,Comp,App]

include Comp App in
/-- The infinite-profile condition can be strictly weakened
to agreement on finite lists of forward comparisons at one
point and one named cap. The finite syntax certificate is a
tuple of right pairs obtained by independent rounding. -/
theorem local_weak_strict_transfer
    (W : List (Edge K I)) (e : Edge K I) (x : I→α)
    (X : ∀ w∈W,Weak S.act x w) (L : Strict S.act x e)
    (c : α) (B : ∀ i,x i≤c)
    (Agree : ∀ V : List (Probe K),∃ y d : β,∀ p∈V,
      (p.weak S (x e.i) c↔p.weak T y d) ∧ (p.strict S (x e.i) c↔p.strict T y d)) :
    ∃ y : I→β,(∀ w∈W,Weak T.lower y w)∧Strict T.lower y e := by
  classical
  let z := S.next∘x
  have X' (w : Edge K I) (H : w∈W) : Weak S.lower z w := by
    unfold Weak z
    rw [Function.comp_apply,Function.comp_apply,S.lower_next,S.lower_next]
    exact S.next_mono.monotone (X w H)
  have L' : Strict S.lower z e := by
    unfold Strict z
    rw [Function.comp_apply,Function.comp_apply,S.lower_next,S.lower_next]
    exact S.next_mono L
  obtain ⟨r,R,Q⟩:=represent_strict S z W e X' L'
    (S.next c) (fun i=>S.next_mono.monotone (B i))
  let p (w : Edge K I) := post S w.a (r w.i)
  let q (w : Edge K I) := post S w.b (r w.j)
  let V := strictProbe S (p e) (q e) :: W.map (fun w=>weakProbe S (p w) (q w))
  obtain ⟨y,d,Y⟩:=Agree V
  let t (i : I) := val T (T.next y) (T.next d) (r i)
  refine ⟨t,?_ ,?_⟩
  · intro w H
    have A := R w H
    unfold Weak at A ⊢
    rw [lower_val S,lower_val S] at A
    have L₀ := (val_le S (x e.i) c (p w) (q w)).mp A
    have P : weakProbe S (p w) (q w)∈V := List.mem_cons_of_mem _ (List.mem_map_of_mem H)
    have M' := (Y _ P).1.mp L₀
    unfold t
    rw [lower_val T,lower_val T,←post_eq S T Comp App,←post_eq S T Comp App]
    apply (val_le T y d (p w) (q w)).mpr
    rwa [←weakProbe_eq S T Comp App]
  · unfold Strict at Q ⊢
    rw [lower_val S,lower_val S] at Q
    have L₀ := (val_lt S (x e.i) c (p e) (q e)).mp Q
    have P : strictProbe S (p e) (q e)∈V := by simp [V]
    have M' := (Y _ P).2.mp L₀
    unfold t
    rw [lower_val T,lower_val T,←post_eq S T Comp App,←post_eq S T Comp App]
    apply (val_lt T y d (p e) (q e)).mpr
    rwa [←strictProbe_eq S T Comp App]

include Comp App in
/-- The infinite-profile condition can be strictly weakened
to agreement on finite lists of forward comparisons at one
point and one named cap. The finite syntax certificate is a
tuple of right pairs obtained by independent rounding. -/
theorem finite_weak_strict_transfer (N : ℕ→α) (M : ℕ→β) (Agree : FiniteAgreement S T N M)
    (W : List (Edge K I)) (e : Edge K I) (x : I→α)
    (X : ∀ w∈W,Weak S.act x w) (L : Strict S.act x e)
    (B : ∃ n,∀ i,x i≤N n) :
    ∃ y : I→β,(∀ w∈W,Weak T.lower y w)∧Strict T.lower y e := by
  obtain ⟨n,B⟩:=B
  apply local_weak_strict_transfer S T Comp App W e x X L (N n) B
  intro V
  obtain ⟨y,Y⟩:=Agree n (x e.i) V
  exact ⟨y,M n,Y⟩

#print axioms right_comp
#print axioms next_right_le
#print axioms represent_strict
#print axioms finite_weak_strict_transfer
end LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore



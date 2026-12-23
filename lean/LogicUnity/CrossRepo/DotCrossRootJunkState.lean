import Mathlib.SetTheory.Ordinal.Family
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkState
open Ordinal Function
open scoped Ordinal
abbrev O := Ordinal.{0}

/-- The nth tier remembers a transformer for each of the n address cuts. -/
@[reducible] def St : ℕ→Type 1
  | 0 => O
  | n+1 => St n × (St n→St n)

noncomputable def supS : (n : ℕ)→(ℕ→St n)→St n
  | 0,f => ⨆ m,f m
  | n+1,f => (supS n (fun m=>(f m).1),fun x=>supS n (fun m=>(f m).2 x))

def base : (n : ℕ)→St n→O
  | 0,x => x
  | n+1,x => base n x.1

theorem base_sup (n : ℕ) (f : ℕ→St n) : base n (supS n f)=⨆ m,base n (f m) := by
  induction n with
  | zero => rfl
  | succ n IH => exact IH _

/-- Test for replaying precisely one saved cutoff from a hypothetical input.
Higher tiers must retain the identical stored transformers. -/
inductive Test : (n : ℕ)→Type 1
  | here {n : ℕ} (t : St n) : Test (n+1)
  | up {n : ℕ} (T : Test n) : Test (n+1)

def holds : {n : ℕ}→Test n→St n→St n→Prop
  | _,.here t,x,y => x.2=y.2 ∧ y.1=x.2 t
  | _,.up T,x,y => x.2=y.2 ∧ holds T x.1 y.1

theorem holds_sup {n : ℕ} (T : Test n) (x y : ℕ→St n)
    (H : ∀ m,holds T (x m) (y m)) : holds T (supS n x) (supS n y) := by
  induction T with
  | @here n t =>
    change (fun z=>supS n (fun m=>(x m).2 z))=(fun z=>supS n (fun m=>(y m).2 z)) ∧
      supS n (fun m=>(y m).1)=supS n (fun m=>(x m).2 t)
    constructor
    · funext z
      congr 1;funext m
      exact congrFun (H m).1 z
    · congr 1;funext m;exact (H m).2
  | @up n T IH =>
    change (fun z=>supS n (fun m=>(x m).2 z))=(fun z=>supS n (fun m=>(y m).2 z)) ∧
      holds T (supS n (fun m=>(x m).1)) (supS n (fun m=>(y m).1))
    constructor
    · funext z;congr 1;funext m;exact congrFun (H m).1 z
    · exact IH _ _ (fun m=>(H m).2)

/-- All saved transformers must preserve well-formedness and the replay tests. -/
def Good : (n : ℕ)→St n→Prop
  | 0,_ => True
  | n+1,x => Good n x.1 ∧
      (∀ s,Good n s→Good n (x.2 s)) ∧
      (∀ (T : Test n) s t,Good n s→Good n t→holds T s t→holds T (x.2 s) (x.2 t))

def GoodF (n : ℕ) (f : St n→St n) : Prop :=
  (∀ s,Good n s→Good n (f s)) ∧
  (∀ (T : Test n) s t,Good n s→Good n t→holds T s t→holds T (f s) (f t))

theorem good_pair {n : ℕ} {x : St n} {f : St n→St n} :
    Good (n+1) (x,f)↔Good n x ∧ GoodF n f := Iff.rfl

theorem goodF_id (n : ℕ) : GoodF n id := ⟨fun _ H=>H,fun _ _ _ _ _ H=>H⟩

theorem goodF_comp {n : ℕ} {f g : St n→St n} (F : GoodF n f) (G : GoodF n g) :
    GoodF n (f∘g) := by
  refine ⟨fun s H=>F.1 _ (G.1 _ H),?_⟩
  intro T s t S U R
  exact F.2 T _ _ (G.1 _ S) (G.1 _ U) (G.2 T _ _ S U R)

theorem goodF_iterate {n : ℕ} {f : St n→St n} (F : GoodF n f) (k : ℕ) : GoodF n (f^[k]) := by
  induction k with
  | zero => exact goodF_id n
  | succ k IH => rw [Function.iterate_succ']; exact goodF_comp F IH

theorem good_sup (n : ℕ) (x : ℕ→St n) (H : ∀ m,Good n (x m)) : Good n (supS n x) := by
  induction n with
  | zero => trivial
  | succ n IH =>
    apply good_pair.mpr
    refine ⟨IH _ (fun m=>(H m).1),⟨?_,?_⟩⟩
    · intro s S
      exact IH _ (fun m=>(H m).2.1 _ S)
    · intro T s t S U R
      exact holds_sup T _ _ (fun m=>(H m).2.2 _ _ _ S U R)

theorem goodF_sup {n : ℕ} (f : ℕ→St n→St n) (H : ∀ m,GoodF n (f m)) :
    GoodF n (fun s=>supS n (fun m=>f m s)) :=
  ⟨fun _ S=>good_sup n _ (fun m=>(H m).1 _ S),
   fun T _ _ S U R=>holds_sup T _ _ (fun m=>(H m).2 _ _ _ S U R)⟩

def lift (n : ℕ) (f : St n→St n) (x : St (n+1)) : St (n+1) :=
  (f x.1,f∘x.2)

theorem goodF_lift {n : ℕ} {f : St n→St n} (F : GoodF n f) : GoodF (n+1) (lift n f) := by
  constructor
  · intro x X
    exact ⟨F.1 _ X.1,(goodF_comp F X.2).1,(goodF_comp F X.2).2⟩
  · intro T x y X Y H
    cases T with
    | here t =>
      change x.2=y.2 ∧ y.1=x.2 t at H
      change f∘x.2=f∘y.2 ∧ f y.1=(f∘x.2) t
      rw [H.2,←H.1]; exact ⟨rfl,rfl⟩
    | up T =>
      change x.2=y.2 ∧ holds T x.1 y.1 at H
      exact ⟨congrArg (fun g=>f∘g) H.1,F.2 _ _ _ X.1 Y.1 H.2⟩

def kpow (m : ℕ) : ℕ := 2^(m+1)

theorem kpow_pos (m : ℕ) : 0<kpow m := by exact Nat.pow_pos (by decide)
theorem kpow_pred (m : ℕ) : kpow m-1+1=kpow m := by have:=kpow_pos m;omega

noncomputable def loop (n : ℕ) (x : St (n+1)) : St (n+1) :=
  (supS n (fun m=>x.2^[kpow m-1] x.1),fun t=>supS n (fun m=>x.2^[kpow m] t))

theorem goodF_loop (n : ℕ) : GoodF (n+1) (loop n) := by
  constructor
  · intro x X
    exact good_pair.mpr ⟨good_sup _ _ (fun m=>(goodF_iterate X.2 (kpow m-1)).1 _ X.1),
      goodF_sup _ (fun m=>goodF_iterate X.2 (kpow m))⟩
  · intro T x y X Y H
    cases T with
    | here t =>
      have E : x.2=y.2 := H.1
      have J : y.1=x.2 t := H.2
      change (fun z=>supS n (fun m=>x.2^[kpow m] z))=(fun z=>supS n (fun m=>y.2^[kpow m] z)) ∧
        supS n (fun m=>y.2^[kpow m-1] y.1)=supS n (fun m=>x.2^[kpow m] t)
      constructor
      · rw [E]
      · rw [←E,J]
        congr 1;funext m
        rw [←Function.iterate_succ_apply,Nat.succ_eq_add_one,kpow_pred]
    | up T =>
      have E : x.2=y.2 := H.1
      change (fun z=>supS n (fun m=>x.2^[kpow m] z))=(fun z=>supS n (fun m=>y.2^[kpow m] z)) ∧
        holds T (supS n (fun m=>x.2^[kpow m-1] x.1)) (supS n (fun m=>y.2^[kpow m-1] y.1))
      rw [←E]
      refine ⟨rfl,holds_sup T _ _ (fun m=>?_ )⟩
      exact (goodF_iterate X.2 (kpow m-1)).2 T _ _ X.1 Y.1 H.2

/-- No raw recursion: a pointer is an iteration of the saved suffix
transformer, and external actions lift through newer address slots. -/
noncomputable def advance : (n : ℕ)→ℕ→St n→St n
  | 0,p => if p=0 then (fun x=>x+1) else id
  | n+1,p => if p=n+3 then loop n else lift n (advance n p)

theorem goodF_advance (n p : ℕ) : GoodF n (advance n p) := by
  induction n with
  | zero =>
    refine ⟨fun _ _=>trivial,?_⟩
    intro T;cases T
  | succ n IH =>
    rw [advance]
    split
    · exact goodF_loop n
    · exact goodF_lift IH

noncomputable def push (n p : ℕ) (x : St n) : St (n+1) :=
  (advance n p x,advance n p)

theorem good_push {n p : ℕ} {x : St n} (H : Good n x) : Good (n+1) (push n p x) :=
  good_pair.mpr ⟨(goodF_advance n p).1 _ H,goodF_advance n p⟩

theorem push_here {n p : ℕ} (s t : St n) : holds (.here t) (push n p s) (push n p t) := ⟨rfl,rfl⟩

theorem push_up {n p : ℕ} {x y : St n} (T : Test n)
    (X : Good n x) (Y : Good n y) (H : holds T x y) :
    holds (.up T) (push n p x) (push n p y) :=
  ⟨rfl,(goodF_advance n p).2 T _ _ X Y H⟩

#print axioms goodF_loop
#print axioms goodF_advance
#print axioms push_up
end LogicUnity.CrossRepo.DotCrossRootJunkState


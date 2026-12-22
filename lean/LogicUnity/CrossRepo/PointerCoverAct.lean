import LogicUnity.CrossRepo.PointerCoverProduct

/-!
# The same laws hold for increasing actions on the previous level
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable {x y z : X}
open Flow

abbrev Act (X : Type 1) [PartialOrder X] := {f : X →o X // ∀ x, x ≤ f x}

namespace Act

def run (f : Act X) (x : X) : X := f.val x

theorem inc (f : Act X) (x : X) : x ≤ run f x := f.property _
theorem map (f : Act X) : Monotone (run f) := f.val.monotone
theorem ord {f g : Act X} (h : f ≤ g) (x : X) : run f x ≤ run g x := h x
theorem less {f g : Act X} (h : ∀ x, run f x ≤ run g x) : f ≤ g := h
@[ext] theorem ext {f g : Act X} (h : ∀ x, run f x = run g x) : f = g :=
  le_antisymm (less fun x => (h x).le) (less fun x => (h x).symm.le)

def thenDo (f g : Act X) : Act X :=
  ⟨g.val.comp f.val,fun x => (inc f x).trans (inc g _)⟩

variable [Flow X]

def atLimit (l : Order.IsSuccLimit α) (f : ∀ i : K, i < α → Act X) : Act X :=
  ⟨⟨fun x => lim l (fun i h => run (f i h) x),by
    intro x y p
    exact (lim_le l _ _).mpr fun i h =>
      (map (f i h) p).trans ((lim_le l (fun j u => run (f j u) y) _).mp le_rfl i h)⟩,
   fun x => (inc (f 0 l.bot_lt) x).trans ((lim_le l (fun j u => run (f j u) x) _).mp le_rfl 0 l.bot_lt)⟩

instance actFlow : Flow (Act X) where
  e := ⟨OrderHom.id,fun _ => le_rfl⟩
  bot := fun f x => inc f x
  cat := thenDo
  start := fun _ => ext fun _ => rfl
  finish := fun _ => ext fun _ => rfl
  assoc := fun _ _ _ => ext fun _ => rfl
  mono := by
    intro a b c d i j
    exact less fun x => (map c (ord i x)).trans (ord j _)
  lim := atLimit
  lim_le := by
    intro a l f g
    constructor
    · exact fun u i h => less fun x =>
        ((lim_le l (fun j p => run (f j p) x) _).mp (ord u x)) i h
    exact fun u => less fun x => (lim_le l _ _).mpr fun i h => ord (u i h) x
  cont := fun _ _ _ => ext fun _ => rfl

@[simp] theorem idle (x : X) : run e x = x := rfl
theorem next (f g : Act X) (x : X) : run (cat f g) x = run g (run f x) := rfl

def push (b : X) : Act X :=
  ⟨⟨fun x => cat x b, fun _ _ l => mono l le_rfl⟩,fun _ => first ..⟩

def jump : Act X :=
  ⟨⟨fun x => up x 1,fun _ _ h => up_le h le_rfl⟩,fun _ => into ..⟩

theorem run_le (f : Act X) (l : Order.IsSuccLimit α) :
    run (rep f α) x ≤ y ↔ ∀ i < α, run (rep f i) x ≤ y := by
  rw [rep_lim f l]
  exact lim_le l (fun i _ => run (rep f i) x) _

theorem run_succ (f : Act X) (x : X) (a : K) :
    run (rep f (a+1)) x = run f (run (rep f a) x) := by rw [rep_succ,next]

theorem push_rep (b x : X) (a : K) : run (rep (push b) a) x = cat x (rep b a) := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [rep_zero,rep_zero,idle,finish]
  | add_one a ih =>
    rw [run_succ,ih,rep_succ,← assoc]
    rfl
  | limit a l ih =>
    rw [rep_lim (push b) l,rep_lim b l,cont]
    change lim l (fun i _ => run (rep (push b) i) x) = _
    exact congrArg (lim l) (funext fun i => funext fun h => ih i h)

end Act

#print axioms Act.actFlow
#print axioms Act.run_le
#print axioms Act.push_rep

end
end LogicUnity.CrossRepo.PointerCover.Stack

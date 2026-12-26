-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionDialog; 78 of 193 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.O10Gain2Dialogue

/-! # DotConeOwnerCompositionDialog

21 of the 33 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`Tree`, `Route`, `subst`, `extend`, `sig`, `oldSlot`, `newSlot`, `oldSlot_get`, `newSlot_get`, `weakenEnv`,
`weaken`, `eq_newSlot_of_not_old`, `ownerEnv`, `ownerEnv_oldSlot`, `ownerEnv_newSlot`, `U`, `C`, `readScoped`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

inductive Tree (Γ : List Type) : Type
  | z
  | s (t : Tree Γ)
  | lim (t : ℕ → Tree Γ)
  | ask (j : Fin Γ.length) (t : Γ.get j → Tree Γ)

inductive Route (Δ : List Type) (A : Type) : Type
  | supplied (a : A)
  | relay (i : Fin Δ.length) (reply : Δ.get i → A)

abbrev Env (Γ Δ : List Type) := ∀ i : Fin Γ.length, Route Δ (Γ.get i)

def Route.mapReply {Δ : List Type} {A B : Type} (f : A→B) : Route Δ A → Route Δ B
  | .supplied a => .supplied (f a)
  | .relay i g => .relay i (f ∘ g)

def Env.chain {Γ Δ Θ : List Type} (a : Env Γ Δ) (b : Env Δ Θ) : Env Γ Θ :=
  fun j => match a j with
    | .supplied x => .supplied x
    | .relay i f => Route.mapReply f (b i)

def subst {Γ Δ : List Type} (Env : Env Γ Δ) : Tree Γ → Tree Δ
  | .z => .z
  | .s t => .s (subst Env t)
  | .lim t => .lim fun n => subst Env (t n)
  | .ask i t =>
    match Env i with
    | .supplied a => subst Env (t a)
    | .relay j f => .ask j fun b => subst Env (t (f b))
termination_by structural t => t

def extend (Γ : List Type) := Γ ++ [Tree Γ]

def sig : ℕ → List Type
  | 0 => []
  | n+1 => extend (sig n)

def oldSlot {Γ : List Type} (i : Fin Γ.length) : Fin (extend Γ).length :=
  ⟨i.val,by simp [extend]⟩

def newSlot (Γ : List Type) : Fin (extend Γ).length :=
  ⟨Γ.length,by simp [extend]⟩

theorem oldSlot_get {Γ : List Type} (i : Fin Γ.length) :
    (extend Γ).get (oldSlot i) = Γ.get i := by
  change (Γ++[Tree Γ])[i.val] = Γ[i.val]
  rw [List.getElem_append_left i.isLt]

theorem newSlot_get (Γ : List Type) : (extend Γ).get (newSlot Γ) = Tree Γ := by
  change (Γ++[Tree Γ])[Γ.length] = Tree Γ
  rw [List.getElem_append_right le_rfl]
  simp

def weakenEnv (Γ : List Type) : Env Γ (extend Γ) :=
  fun i => .relay (oldSlot i) (cast (oldSlot_get i))

def weaken {Γ : List Type} : Tree Γ → Tree (extend Γ) :=
  subst (weakenEnv Γ)

theorem eq_newSlot_of_not_old {Γ : List Type} (i : Fin (extend Γ).length)
    (h : ¬ i.val < Γ.length) : i = newSlot Γ := by
  apply Fin.ext
  have hi := i.isLt
  simp only [extend,List.length_append,List.length_singleton] at hi
  change i.val=Γ.length
  omega

def ownerEnv {Γ : List Type} (v : Tree Γ) : Env (extend Γ) Γ :=
  fun i => if h : i.val < Γ.length then
    .relay ⟨i.val,h⟩ (cast (oldSlot_get ⟨i.val,h⟩).symm)
  else
    .supplied (cast ((congrArg (extend Γ).get (eq_newSlot_of_not_old i h)).trans (newSlot_get Γ)).symm v)

theorem ownerEnv_oldSlot {Γ : List Type} (v : Tree Γ) (i : Fin Γ.length) :
    ownerEnv v (oldSlot i) = .relay i (cast (oldSlot_get i).symm) := by
  simp only [ownerEnv,oldSlot,i.isLt,dif_pos]

theorem ownerEnv_newSlot {Γ : List Type} (v : Tree Γ) :
    ownerEnv v (newSlot Γ) = .supplied (cast (newSlot_get Γ).symm v) := by
  simp only [ownerEnv,newSlot,lt_irrefl,dif_neg]
  rfl

open O10Gain2 (dy)

abbrev U (Γ : List Type) := Tree Γ → Tree Γ

abbrev C (Γ : List Type) := U Γ → U Γ

/-- Read one more control level using the *current* input owner. Recursive
successors repeat this operation itself, not its value at the first owner. -/
def readScoped {Γ : List Type} (zero : C Γ → C Γ) (c : C Γ) :
    Tree (extend Γ) → C Γ
  | .z => zero c
  | .s t => fun u v => .lim fun n => dy (fun d => readScoped zero d t) c n u v
  | .lim f => fun u v => .lim fun n => readScoped zero c (f n) u v
  | .ask i f => fun u v =>
    match ownerEnv v i with
    | .supplied a => readScoped zero c (f a) u v
    | .relay j g => .ask j fun b => readScoped zero c (f (g b)) u v
termination_by structural t => t

end LogicUnity.CrossRepo.DotConeOwnerComposition

-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionScope; 40 of 176 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeForestSyntax
import LogicUnity.CrossRepo.DotConeOwnerCompositionDialog

/-! # DotConeOwnerCompositionScope

13 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`Config`, `castSlotOld`, `castSlotNew`, `Config.push`, `Config.form_old`, `Config.form_new`, `Stack`,
`Stack.payload`, `Own`, `OfForm`, `Shift`, `Value`, `pushed`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.Lanes.AstraA3 (Zone)

open DotConeForest (Term Cap Form Items Forest Body)

structure Config (Γ : List Type) where
  form : Fin Γ.length → Form
  represented : ∀ i : Fin Γ.length, Items → Γ.get i → Prop

def castSlotOld {Γ : List Type} (i : Fin (extend Γ).length) (h : i.val < Γ.length) :
    (extend Γ).get i = Γ.get ⟨i.val,h⟩ :=
  oldSlot_get ⟨i.val,h⟩

def castSlotNew {Γ : List Type} (i : Fin (extend Γ).length) (h : ¬ i.val < Γ.length) :
    (extend Γ).get i=Tree Γ :=
  (congrArg (extend Γ).get (eq_newSlot_of_not_old i h)).trans (newSlot_get Γ)

def Config.push {Γ : List Type} (G : Config Γ) (o : Form)
    (P : Items → Tree Γ → Prop) : Config (extend Γ) where
  form i := if h : i.val < Γ.length then G.form ⟨i.val,h⟩ else o
  represented i p v :=
    if h : i.val < Γ.length then G.represented ⟨i.val,h⟩ p (cast (castSlotOld i h) v)
    else P p (cast (castSlotNew i h) v)

@[simp] theorem Config.form_old {Γ} (G : Config Γ) (o) (P) (i : Fin Γ.length) :
    (G.push o P).form (oldSlot i)=G.form i := by simp [Config.push,oldSlot,i.isLt]

@[simp] theorem Config.form_new {Γ} (G : Config Γ) (o) (P) :
    (G.push o P).form (newSlot Γ)=o := by simp [Config.push,newSlot]

structure Stack {Γ : List Type} (G : Config Γ) where
  caps : List Cap
  len : caps.length=Γ.length
  form_eq (i : Fin Γ.length) : (caps[i.val]'(len.symm ▸ i.isLt)).form=G.form i

def Stack.payload {Γ : List Type} {G : Config Γ} (s : Stack G) (i : Fin Γ.length) : Items :=
  (s.caps[i.val]'(s.len.symm ▸ i.isLt)).list

abbrev Own := Form → Prop

abbrev OfForm (o : Form) : Own := fun z=>z=o

def Shift {Γ : List Type} (G : Config Γ) (W : Own) (t : Items) (a : Stack G → Items) : Prop :=
  ∀ s o, W o → Term.Move s.caps o t (a s)

inductive Value {Γ : List Type} (G : Config Γ) (W : Own) :
    Items → Tree Γ → Prop
  | nil : Value G W .nil .z
  | leaf {q t} : Value G W q t → Value G W (.node q .nil) (.s t)
  | lim {q g f} : Term.Lim q g → (∀ n,Value G W (g n) (f n)) → Value G W q (.lim f)
  | mv {q a t} : Shift G W q (fun _=>a) → Value G W a t → Value G W q t
  | ask {q} {i : Fin Γ.length} {a : Items→Items} {f :Γ.get i→Tree Γ} :
      Shift G W q (fun s=>a (s.payload i)) →
      (∀ {p v}, G.represented i p v → Value G W (a p) (f v)) →
      Value G W q (.ask i f)

abbrev pushed {Γ} (G : Config Γ) (o : Form) := G.push o (Value G (OfForm o))

end LogicUnity.CrossRepo.DotConeOwnerComposition

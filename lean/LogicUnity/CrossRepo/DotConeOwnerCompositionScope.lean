import LogicUnity.CrossRepo.DotConeOwnerCompositionDialog
import LogicUnity.CrossRepo.DotConeOwnerCompositionLayout

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Cap Form Items Forest Body)
open O10Gain2 (rep)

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

theorem Config.rep_old {Γ} (G : Config Γ) (o) (P) (i : Fin Γ.length)
    (p : Items) (v : Γ.get i) :
    (G.push o P).represented (oldSlot i) p (cast (oldSlot_get i).symm v) ↔
      G.represented i p v := by
  simp [Config.push,oldSlot,i.isLt,castSlotOld]

theorem Config.rep_new {Γ} (G : Config Γ) (o) (P) (p : Items) (v : Tree Γ) :
    (G.push o P).represented (newSlot Γ) p (cast (newSlot_get Γ).symm v) ↔ P p v := by
  simp [Config.push,newSlot,castSlotNew]

structure Stack {Γ : List Type} (G : Config Γ) where
  caps : List Cap
  len : caps.length=Γ.length
  form_eq (i : Fin Γ.length) : (caps[i.val]'(len.symm ▸ i.isLt)).form=G.form i

def Stack.payload {Γ : List Type} {G : Config Γ} (s : Stack G) (i : Fin Γ.length) : Items :=
  (s.caps[i.val]'(s.len.symm ▸ i.isLt)).list

def Stack.push {Γ : List Type} {G : Config Γ} (s : Stack G) (o : Form) (P) (p : Items) :
    Stack (G.push o P) where
  caps := s.caps ++ [⟨o,p⟩]
  len := by simp [extend,s.len]
  form_eq i := by
    by_cases h : i.val < Γ.length
    · rw [List.getElem_append_left (s.len.symm ▸ h)]
      exact (s.form_eq ⟨i.val,h⟩).trans (by simp [Config.push,h])
    · have e := eq_newSlot_of_not_old i h
      subst i
      simp only [newSlot]
      rw [List.getElem_append_right s.len.le]
      have ez : Γ.length-s.caps.length=0 := by simp [s.len]
      simp only [ez,List.getElem_cons_zero]
      exact (G.form_new o P).symm

theorem Stack.payload_old {Γ} {G : Config Γ} (s : Stack G) (o) (P) (p) (i : Fin Γ.length) :
    (s.push o P p).payload (oldSlot i)=s.payload i := by
  change ((s.caps++[⟨o,p⟩])[i.val]'_).list = _
  rw [List.getElem_append_left (s.len.symm ▸ i.isLt)]
  rfl

theorem Stack.payload_new {Γ} {G : Config Γ} (s : Stack G) (o) (P) (p) :
    (s.push o P p).payload (newSlot Γ)=p := by
  change ((s.caps++[⟨o,p⟩])[Γ.length]'_).list = p
  rw [List.getElem_append_right s.len.le]
  have ez : Γ.length-s.caps.length=0 := by simp [s.len]
  simp only [ez,List.getElem_cons_zero]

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

theorem Value.restrict {Γ} {G : Config Γ} {W V : Own} {q t}
    (h : Value G W q t) (sub : ∀ o,V o→W o) : Value G V q t := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim h _ ih => exact .lim h ih
  | mv h _ ih => exact .mv (fun s o e=>h s o (sub _ e)) ih
  | ask h _ ih => exact .ask (fun s o e=>h s o (sub _ e)) ih

def WS {Γ} (G : Config Γ) (o : Form) (l : Forest) (u : U Γ) :=
  ∀ {k v}, Value G (OfForm o) k v → Value G (OfForm o) (.unit k l) (u v)

def BS {Γ} (G : Config Γ) (o : Form) (b : Body) (c : C Γ) :=
  ∀ {l u}, WS G o l u → WS G o (.mark l b) (c u)

abbrev pushed {Γ} (G : Config Γ) (o : Form) := G.push o (Value G (OfForm o))

private theorem deepShift {Γ} (G : Config Γ) (o : Form) (k : Items) (l : Forest) (b : Body)
    {q : Items} {a : Stack (pushed G o)→Items}
    (h : Shift (pushed G o) (OfForm (some Γ.length)) q a) :
    Shift G (OfForm o) (.unit k (.mark l (.copy b q)))
      (fun s => .unit k (.mark l (.copy b (a (s.push o (Value G (OfForm o)) k))))) := by
  intro s p e
  have e : p=o := e
  subst p
  apply Term.Move.unit
  apply Term.Move.mark
  apply Term.Move.deep
  have w := h (s.push o (Value G (OfForm o)) k) (some Γ.length) rfl
  have e := s.len
  simpa [Stack.push,e] using w

theorem scoped_copy_sound {Γ} {G : Config Γ} {o : Form} {Z : C Γ→C Γ}
    (Zsound : ∀ {b c}, BS G o b c → BS G o (.copy b .nil) (Z c))
    {q t} (h : Value (pushed G o) (OfForm (some Γ.length)) q t) {b c}
    (B : BS G o b c) :
    BS G o (.copy b q) (readScoped Z c t) := by
  induction h generalizing b c with
  | nil => exact Zsound B
  | @leaf j t _ ih =>
    intro l u W k v a
    rw [readScoped]
    exact .lim (.unit (.mark (.copyLeaf b j))) fun n =>
      rep (P:=BS G o) (f:=fun p=>.copy p j) (g:=fun d=>readScoped Z d t)
        B (fun r=> ih r) (2^n) W a
  | lim L _ ih =>
    intro l u W k v a
    rw [readScoped]
    exact .lim (.unit (.mark (.deep L))) fun n => ih n B W a
  | @mv q a t M _ ih =>
    intro l u W k v F
    exact .mv (a:=.unit k (.mark l (.copy b a))) (deepShift G o k l b M) (ih B W F)
  | @ask q i a f M P ih =>
    intro l u W k v F
    rw [readScoped]
    by_cases e : i.val < Γ.length
    · obtain ⟨j,rfl⟩ : ∃ j : Fin Γ.length, i=oldSlot j :=
        ⟨⟨i.val,e⟩,Fin.ext rfl⟩
      simp only [ownerEnv_oldSlot]
      refine .ask (i:=j) (a:=fun p=>.unit k (.mark l (.copy b (a p)))) ?_ ?_
      · intro s o ho
        have zz := deepShift G _ k l b M s o ho
        dsimp only at zz
        rwa [Stack.payload_old] at zz
      · intro x y hxy
        exact ih ((Config.rep_old G o _ j x y).mpr hxy) B W F
    · obtain rfl := eq_newSlot_of_not_old i e
      simp only [ownerEnv_newSlot]
      refine .mv (a:=.unit k (.mark l (.copy b (a k)))) ?_ ?_
      · intro s o ho
        have zz := deepShift G _ k l b M s o ho
        dsimp only at zz
        rwa [Stack.payload_new] at zz
      · exact ih ((Config.rep_new G o _ k v).mpr F) B W F

#print axioms Value.restrict
#print axioms scoped_copy_sound
end LogicUnity.CrossRepo.DotConeOwnerComposition

import LogicUnity.CrossRepo.DotConeLocalDialogueSymbolic

/-! Scope-indexed dialogues. Each owner cell stores a tree which may read
earlier cells. Supplying it eliminates just its own read operation and does
not freeze the reads inside its stored value. -/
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

def Env.identity (Γ : List Type) : Env Γ Γ := fun i => .relay i id

def subst {Γ Δ : List Type} (Env : Env Γ Δ) : Tree Γ → Tree Δ
  | .z => .z
  | .s t => .s (subst Env t)
  | .lim t => .lim fun n => subst Env (t n)
  | .ask i t =>
    match Env i with
    | .supplied a => subst Env (t a)
    | .relay j f => .ask j fun b => subst Env (t (f b))
termination_by structural t => t

theorem subst_identity {Γ} (t : Tree Γ) : subst (Env.identity Γ) t=t := by
  induction t <;> simp_all [subst,Env.identity]

theorem subst_chain {Γ Δ Θ} (a : Env Γ Δ) (b : Env Δ Θ) (t : Tree Γ) :
    subst b (subst a t)=subst (a.chain b) t := by
  induction t with
  | z => rfl
  | s t ih => simp [subst,ih]
  | lim t ih => simp [subst,ih]
  | ask i t ih =>
    rw [subst,subst]
    cases e : a i with
    | supplied x => simp only [e,Env.chain]; exact ih x
    | relay j f =>
      simp only [e,Env.chain,subst]
      cases h : b j <;> simp_all [Route.mapReply,Function.comp_apply]

def extend (Γ : List Type) := Γ ++ [Tree Γ]

def sig : ℕ → List Type
  | 0 => []
  | n+1 => extend (sig n)

abbrev Dn (n : ℕ) := Tree (sig n)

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

theorem extend_then_supply {Γ : List Type} (v : Tree Γ) :
    (weakenEnv Γ).chain (ownerEnv v) = Env.identity Γ := by
  funext i
  simp only [Env.chain,weakenEnv,ownerEnv_oldSlot,Route.mapReply,Env.identity]
  congr 1
  funext a
  exact cast_cast _ _ a

theorem supply_weaken {Γ : List Type} (v t : Tree Γ) :
    subst (ownerEnv v) (weaken t)=t := by
  rw [weaken,subst_chain,extend_then_supply,subst_identity]

def captureNewest {Γ : List Type} : Tree (extend Γ) :=
  .ask (newSlot Γ) (fun x => weaken (cast (newSlot_get Γ) x))

theorem supply_captureNewest {Γ : List Type} (v : Tree Γ) :
    subst (ownerEnv v) captureNewest=v := by
  simp only [captureNewest,subst,ownerEnv_newSlot]
  rw [cast_cast]
  exact supply_weaken v v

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

def readClosed {Γ : List Type} (zero : C Γ → C Γ) (c : C Γ) : Tree Γ → C Γ
  | .z => zero c
  | .s t => fun u v => .lim fun n => dy (fun d => readClosed zero d t) c n u v
  | .lim f => fun u v => .lim fun n => readClosed zero c (f n) u v
  | .ask j f => fun u v => .ask j fun b => readClosed zero c (f b) u v
termination_by structural t => t

theorem read_weaken {Γ} (zero : C Γ→C Γ) (c : C Γ) (t : Tree Γ) :
    readScoped zero c (weaken t)=readClosed zero c t := by
  induction t generalizing c with
  | z => rfl
  | s t ih =>
    change readScoped zero c (.s (weaken t)) = _
    rw [readScoped,readClosed]
    simp only [ih]
  | lim t ih =>
    change readScoped zero c (.lim (fun n=>weaken (t n))) = _
    rw [readScoped,readClosed]
    simp only [ih]
  | ask i f ih =>
    funext u v
    simp only [weaken,subst,weakenEnv,readScoped,ownerEnv_oldSlot,readClosed]
    congr 1
    funext x
    rw [cast_cast]
    exact congrFun (congrFun (ih x c) u) v

theorem read_captureNewest {Γ} (zero : C Γ→C Γ) (c : C Γ) :
    readScoped zero c captureNewest = fun u v => readClosed zero c v u v := by
  funext u v
  simp only [captureNewest,readScoped,ownerEnv_newSlot]
  rw [cast_cast,read_weaken]
  rfl

theorem read_repeated_owner {Γ} (zero : C Γ→C Γ) (c : C Γ) :
    readScoped zero c (.s captureNewest) = fun u v =>
      .lim fun n => dy (fun d u' v' => readClosed zero d v' u' v') c n u v := by
  rw [readScoped]
  simp only [read_captureNewest]

#print axioms subst_chain
#print axioms supply_captureNewest
#print axioms read_weaken
#print axioms read_repeated_owner
end LogicUnity.CrossRepo.DotConeOwnerComposition

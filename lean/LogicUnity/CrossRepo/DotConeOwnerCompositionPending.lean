import LogicUnity.CrossRepo.DotConeOwnerCompositionSound

namespace LogicUnity.CrossRepo.DotConeOwnerComposition
open DotConeForest (Term Form Cap Items Forest Body)

def seed {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) : U Γ :=
  fun v=> (boundedAlgs R o h).i v v

def mu {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) : C Γ :=
  fun u v=> (boundedAlgs R o h).f u v v

def zero {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) :
    C Γ → C Γ :=
  fun c u v=> (boundedAlgs R o h).b c v u v

theorem seed_sound {Γ} {G : Config Γ} (R : Ready G) {o} (h : Bounded Γ.length o) :
    WS G o .nil (seed R o h) := by
  intro p d P
  exact .mv (a:=Term.X o p p)
    (fun s o' e=>by have eq : o'=o := e; subst o'; exact .unit0)
    ((boundedAlgs_sound R o h).items P P)

theorem mu_sound {Γ} {G : Config Γ} (R : Ready G) {o} (h : Bounded Γ.length o) :
    BS G o .nil (mu R o h) := by
  intro l u L p d P
  refine .mv (a:=.unit p (Term.X o l (p.lift Γ.length 1))) ?_
    ((boundedAlgs_sound R o h).forest L P P)
  intro s o' e
  have eq : o'=o := e
  subst o'
  have m := Term.Move.mark0 (gs:=s.caps) (F:=⟨o,p⟩) (own:=o) (l:=l)
  exact .unit (by simpa only [s.len] using m)

theorem zero_sound {Γ} {G : Config Γ} (R : Ready G) {o} (h : Bounded Γ.length o)
    {b c} (B : BS G o b c) : BS G o (.copy b .nil) (zero R o h c) := by
  intro l u L p d P
  refine .mv (a:=.unit p (.mark l (Term.X o b (p.lift Γ.length 1)))) ?_
    ((boundedAlgs_sound R o h).body B P L P)
  intro s o' e
  have eq : o'=o := e
  subst o'
  have m := Term.Move.copy (gs:=s.caps) (F:=⟨o,p⟩) (own:=o) (b:=b)
  exact .unit (.mark (by simpa only [s.len] using m))

def active {Γ} (G : Config Γ) (o : Form) : Form := some Γ.length

theorem active_bounded {Γ} (G : Config Γ) (o : Form) : Bounded (extend Γ).length (active G o) :=
  bounded_some (by simp [extend])

def singleHead {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o)
    (v : Tree Γ) : Tree (extend Γ) :=
  (boundedAlgs (R.push o h) o (h.mono (by simp [extend]))).i .z (weaken v)

theorem singleHead_sound {Γ} {G : Config Γ} (R : Ready G) {o} (h : Bounded Γ.length o)
    {p v} (P : Value G (OfForm o) p v) :
    Value (pushed G o) (OfForm (active G o))
      (Term.X o (.nil : Items) (p.lift Γ.length 1)) (singleHead R o h v) :=
  (boundedAlgs_sound (R.push o h) o _).items .nil
    (P.weaken R.wellTyped (fun x e=>by have e : x=o := e; subst x; exact h) o _)

def singleton {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) : U Γ :=
  fun v=>readScoped (zero R o h) (mu R o h) (singleHead R o h v) (seed R o h) v

theorem singleton_sound {Γ} {G : Config Γ} (R : Ready G) {o} (h : Bounded Γ.length o) :
    WS G o .kf (singleton R o h) := by
  intro p v P
  refine .mv (a:=.unit p (.mark .nil (.copy .nil (Term.X o .nil (p.lift Γ.length 1))))) ?_ ?_
  · intro s o' e
    have eq : o'=o := e
    subst o'
    have m := Term.Move.kf (gs:=s.caps) (F:=⟨o,p⟩) (own:=o)
    exact .unit (by simpa only [s.len] using m)
  · exact scoped_copy_sound (zero_sound R h) (singleHead_sound R h P)
      (mu_sound R h) (seed_sound R h) P

def pendingPositive (n : ℕ) {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) : U Γ :=
  match n with
  | 0 => singleton R o h
  | n+1 => readScoped (zero R o h) (mu R o h)
      (pendingPositive n (R.push o h) (active G o) (active_bounded G o) .z)
      (pendingPositive n R o h)

theorem pendingPositive_sound (n : ℕ) {Γ} {G : Config Γ} (R : Ready G) {o}
    (h : Bounded Γ.length o) :
    WS G o (Term.pending (n+1)) (pendingPositive n R o h) := by
  induction n generalizing Γ o with
  | zero => exact singleton_sound R h
  | succ n ih =>
    intro p v P
    refine .mv (a:=.unit p (.mark (Term.pending (n+1)) (.copy .nil (.unit .nil (Term.pending (n+1)))))) ?_ ?_
    · intro s o' e
      have eq : o'=o := e
      subst o'
      exact .unit (.donors n)
    · exact scoped_copy_sound (zero_sound R h)
        (ih (R.push o h) (active_bounded G o) Value.nil)
        (mu_sound R h) (ih R h) P

def pendingExact (n : ℕ) {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) : U Γ :=
  match n with
  | 0 => seed R o h
  | n+1 => pendingPositive n R o h

/-- Every finite width, at every finite well-typed open owner environment,
has an exact dialogue for the actual pending-donor move rules. -/
theorem pendingExact_sound (n : ℕ) {Γ} {G : Config Γ} (R : Ready G) {o}
    (h : Bounded Γ.length o) :
    WS G o (Term.pending n) (pendingExact n R o h) := by
  cases n with
  | zero => exact seed_sound R h
  | succ n => exact pendingPositive_sound n R h

#print axioms seed_sound
#print axioms mu_sound
#print axioms zero_sound
#print axioms singleton_sound
#print axioms pendingExact_sound
end LogicUnity.CrossRepo.DotConeOwnerComposition

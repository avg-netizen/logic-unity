-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionPending; 27 of 120 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeOwnerCompositionRequest

/-! # DotConeOwnerCompositionPending

9 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`seed`, `mu`, `zero`, `active`, `active_bounded`, `singleHead`, `singleton`, `pendingPositive`,
`pendingExact`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open DotConeForest (Term Form Cap Items Forest Body)

def seed {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) : U Γ :=
  fun v=> (boundedAlgs R o h).i v v

def mu {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) : C Γ :=
  fun u v=> (boundedAlgs R o h).f u v v

def zero {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) :
    C Γ → C Γ :=
  fun c u v=> (boundedAlgs R o h).b c v u v

def active {Γ} (G : Config Γ) (o : Form) : Form := some Γ.length

theorem active_bounded {Γ} (G : Config Γ) (o : Form) : Bounded (extend Γ).length (active G o) :=
  bounded_some (by simp [extend])

def singleHead {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o)
    (v : Tree Γ) : Tree (extend Γ) :=
  (boundedAlgs (R.push o h) o (h.mono (by simp [extend]))).i .z (weaken v)

def singleton {Γ} {G : Config Γ} (R : Ready G) (o : Form) (h : Bounded Γ.length o) : U Γ :=
  fun v=>readScoped (zero R o h) (mu R o h) (singleHead R o h v) (seed R o h) v

def pendingPositive (n : ℕ) {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) : U Γ :=
  match n with
  | 0 => singleton R o h
  | n+1 => readScoped (zero R o h) (mu R o h)
      (pendingPositive n (R.push o h) (active G o) (active_bounded G o) .z)
      (pendingPositive n R o h)

def pendingExact (n : ℕ) {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) : U Γ :=
  match n with
  | 0 => seed R o h
  | n+1 => pendingPositive n R o h

end LogicUnity.CrossRepo.DotConeOwnerComposition

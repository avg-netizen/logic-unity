-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionRequest; 43 of 200 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeOwnerCompositionExtension
import LogicUnity.CrossRepo.DotConeOwnerCompositionNode

/-! # DotConeOwnerCompositionRequest

8 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`foldReqI`, `foldReqF`, `foldReqB`, `Algs`, `nodeAlgs`, `reqAlgs`, `Ready.alg`, `boundedAlgs`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open DotConeForest (Term Form Cap Items Forest Body)

open O10Gain2 (dy)

def foldReqI {Γ} (r : Fin Γ.length) (H : Γ.get r → Tree Γ → Tree Γ)
    (d : Tree Γ) : Tree Γ → Tree Γ
  | .z => .ask r fun x=>H x d
  | .s t => .lim (dy (fun u => foldReqI r H u t) d)
  | .lim f => .lim fun n=>foldReqI r H d (f n)
  | .ask j f => .ask j fun x=>foldReqI r H d (f x)
termination_by structural t => t

def foldReqF {Γ} (r : Fin Γ.length) (H : Γ.get r → U Γ → U Γ)
    (u : U Γ) : Tree Γ → U Γ
  | .z => fun v=>.ask r fun x=>H x u v
  | .s t => fun v=>.lim fun n=>dy (fun u=>foldReqF r H u t) u n v
  | .lim f => fun v=>.lim fun n=>foldReqF r H u (f n) v
  | .ask j f => fun v=>.ask j fun x=>foldReqF r H u (f x) v
termination_by structural t => t

def foldReqB {Γ} (r : Fin Γ.length) (H : Γ.get r → C Γ → C Γ)
    (c : C Γ) : Tree Γ → C Γ
  | .z => fun u v=>.ask r fun x=>H x c u v
  | .s t => fun u v=>.lim fun n=>dy (fun c=>foldReqB r H c t) c n u v
  | .lim f => fun u v=>.lim fun n=>foldReqB r H c (f n) u v
  | .ask j f => fun u v=>.ask j fun x=>foldReqB r H c (f x) u v
termination_by structural t => t

structure Algs (Γ : List Type) where
  i : Tree Γ → Tree Γ → Tree Γ
  f : U Γ → Tree Γ → U Γ
  b : C Γ → Tree Γ → C Γ

def nodeAlgs (Γ : List Type) : Algs Γ := ⟨nodeI,nodeF,nodeB⟩

def reqAlgs {Γ} (r : Fin Γ.length) (L : Γ.get r → Tree Γ)
    (A : Algs Γ) : Algs Γ :=
  ⟨ foldReqI r (fun x d=>A.i d (L x)),
    foldReqF r (fun x u=>A.f u (L x)),
    foldReqB r (fun x c=>A.b c (L x)) ⟩

def Ready.alg {Γ} {G : Config Γ} (R : Ready G) (r : Fin Γ.length) : Algs Γ :=
  reqAlgs r (R.liftReply r)
    (match h : G.form r with
    | none => nodeAlgs Γ
    | some j => R.alg ⟨j,(R.wellTyped r j h).trans r.isLt⟩)
termination_by r.val
decreasing_by exact R.wellTyped r j h

def boundedAlgs {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) : Algs Γ :=
  match e : o with
  | none => nodeAlgs Γ
  | some j => R.alg ⟨j,h j rfl⟩

end LogicUnity.CrossRepo.DotConeOwnerComposition

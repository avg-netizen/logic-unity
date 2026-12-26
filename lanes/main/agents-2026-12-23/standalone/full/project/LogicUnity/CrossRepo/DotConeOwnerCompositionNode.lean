-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionNode; 18 of 122 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeOwnerCompositionDialog

/-! # DotConeOwnerCompositionNode

3 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`nodeI`, `nodeF`, `nodeB`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open O10Gain2 (dy)

def nodeI {Γ} (d : Tree Γ) : Tree Γ → Tree Γ
  | .z => .s d
  | .s t => .lim (dy (fun u => nodeI u t) d)
  | .lim f => .lim fun n => nodeI d (f n)
  | .ask j f => .ask j fun x => nodeI d (f x)
termination_by structural t => t

def nodeF {Γ} (u : U Γ) : Tree Γ → U Γ
  | .z => fun v => .lim (dy u v)
  | .s t => fun v => .lim fun n => dy (fun e => nodeF e t) u n v
  | .lim f => fun v => .lim fun n => nodeF u (f n) v
  | .ask j f => fun v => .ask j fun x => nodeF u (f x) v
termination_by structural t => t

def nodeB {Γ} (c : C Γ) : Tree Γ → C Γ
  | .z => fun u v => .lim fun n => dy c u n v
  | .s t => fun u v => .lim fun n => dy (fun e => nodeB e t) c n u v
  | .lim f => fun u v => .lim fun n => nodeB c (f n) u v
  | .ask j f => fun u v => .ask j fun x => nodeB c (f x) u v
termination_by structural t => t

end LogicUnity.CrossRepo.DotConeOwnerComposition

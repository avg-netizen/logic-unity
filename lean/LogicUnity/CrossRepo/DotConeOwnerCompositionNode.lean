import LogicUnity.CrossRepo.DotConeOwnerCompositionExtension

namespace LogicUnity.CrossRepo.DotConeOwnerComposition
open DotConeForest (Term Form Cap Items Forest Body)
open O10Gain2 (dy rep)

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

theorem Value.node {Γ} {G : Config Γ} {W p d q t}
    (L : Value G W p d) (R : Value G (OfForm none) q t) :
    Value G W (.node p q) (nodeI d t) := by
  induction R generalizing p d with
  | nil => exact .leaf L
  | @leaf q t _ ih =>
    rw [nodeI]
    exact .lim (.nodeLeaf p q) fun n => rep L (fun h=>ih h) _
  | lim h _ ih =>
    rw [nodeI]
    exact .lim (.node h) (fun n=>ih n L)
  | @mv j a t M _ ih =>
    exact .mv (a:=.node p a) (fun s o _=>.node (M s none rfl)) (ih L)
  | @ask j i a f M _ ih =>
    rw [nodeI]
    exact .ask (a:=fun x=>.node p (a x)) (fun s o _=>.node (M s none rfl)) (fun r=>ih r L)

theorem lifted_lim {z : LogicUnity.Lanes.AstraA3.Zone} {q : Term z} {f} (h : Term.Lim q f) (n : ℕ) :
    Term.Lim (q.lift n 1) (fun j=>(f j).lift n 1) := by
  have r := rename_lim h (insertAt n 1)
  simpa only [rename_insertAt] using r

theorem WS.node {Γ} {G : Config Γ} (wg : G.WellTyped) {o l u q t}
    (L : WS G o l u) (R : Value G (OfForm none) q t) :
    WS G o (.node l (q.lift Γ.length 1)) (nodeF u t) := by
  induction R generalizing l u with
  | nil =>
    intro k v a
    rw [nodeF]
    exact .lim (.unitLeaf k l) fun n => rep a (fun e=>L e) _
  | @leaf q t _ ih =>
    intro k v a
    rw [nodeF]
    exact .lim (.unit (.nodeLeaf l (q.lift Γ.length 1))) fun n =>
      rep (P := WS G o) (f:=fun x=>.node x (q.lift Γ.length 1)) (g:=fun u=>nodeF u t)
        L (fun h=>ih h) (2^n) a
  | lim h _ ih =>
    intro k v a
    rw [nodeF]
    exact .lim (.unit (.node (lifted_lim h _))) (fun n=>ih n L a)
  | @mv j a t M _ ih =>
    intro k v K
    refine .mv (a:=.unit k (.node l (a.lift Γ.length 1))) ?_ (ih L K)
    intro s o' e
    have e : o'=o := e
    subst o'
    exact .unit (.node (s.push_move_item o (Value G (OfForm o)) k wg (bounded_none _) (M s none rfl)))
  | @ask j i a f M _ ih =>
    intro k v K
    rw [nodeF]
    refine .ask (a:=fun x=>.unit k (.node l ((a x).lift Γ.length 1))) ?_ (fun r=>ih r L K)
    intro s o' e
    have e : o'=o := e
    subst o'
    exact .unit (.node (s.push_move_item o (Value G (OfForm o)) k wg (bounded_none _) (M s none rfl)))

theorem BS.node {Γ} {G : Config Γ} (wg : G.WellTyped) {o b c q t}
    (L : BS G o b c) (R : Value G (OfForm none) q t) :
    BS G o (.node b (q.lift Γ.length 1)) (nodeB c t) := by
  induction R generalizing b c with
  | nil =>
    intro l u e k v a
    rw [nodeB]
    exact .lim (.unit (.markLeaf l b)) fun n =>
      rep (P := WS G o) (f:=fun x=>.mark x b) (g:=c) e (fun r=>L r) (2^n) a
  | @leaf q t _ ih =>
    intro l u e k v a
    rw [nodeB]
    exact .lim (.unit (.mark (.nodeLeaf b (q.lift Γ.length 1)))) fun n =>
      rep (P := BS G o) (f:=fun x=>.node x (q.lift Γ.length 1)) (g:=fun d=>nodeB d t)
        L (fun h=>ih h) (2^n) e a
  | lim h _ ih =>
    intro l u e k v a
    rw [nodeB]
    exact .lim (.unit (.mark (.node (lifted_lim h _)))) (fun n=>ih n L e a)
  | @mv j a t M _ ih =>
    intro l u e k v K
    refine .mv (a:=.unit k (.mark l (.node b (a.lift Γ.length 1)))) ?_ (ih L e K)
    intro s o' oe
    have oe : o'=o := oe
    subst o'
    exact .unit (.mark (.node (s.push_move_item o (Value G (OfForm o)) k wg (bounded_none _) (M s none rfl))))
  | @ask j i a f M _ ih =>
    intro l u e k v K
    rw [nodeB]
    refine .ask (a:=fun x=>.unit k (.mark l (.node b ((a x).lift Γ.length 1)))) ?_ (fun r=>ih r L e K)
    intro s o' oe
    have oe : o'=o := oe
    subst o'
    exact .unit (.mark (.node (s.push_move_item o (Value G (OfForm o)) k wg (bounded_none _) (M s none rfl))))

#print axioms Value.node
#print axioms WS.node
#print axioms BS.node
end LogicUnity.CrossRepo.DotConeOwnerComposition

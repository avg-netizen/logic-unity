import LogicUnity.CrossRepo.DotConeOwnerCompositionNode

namespace LogicUnity.CrossRepo.DotConeOwnerComposition
open DotConeForest (Term Form Cap Items Forest Body)
open O10Gain2 (dy rep)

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

theorem Stack.req {z : LogicUnity.Lanes.AstraA3.Zone} {Γ} {G : Config Γ}
    (s : Stack G) (r : Fin Γ.length) (o : Form) (p : Term z) :
    Term.Move s.caps o (.req r.val p .nil)
      (Term.X (G.form r) p ((s.payload r).lift r.val (Γ.length-r.val))) := by
  have hr : r.val < s.caps.length := s.len.symm ▸ r.isLt
  have e := Term.Move.reqLeaf (own:=o) (i:=p) hr
  simpa only [s.form_eq r,s.len,Stack.payload] using e

theorem foldReqI_sound {Γ} {G : Config Γ} {r : Fin Γ.length} {R : Ready G}
    {A : Algs Γ}
    (AI : ∀ {W p d q t}, Value G W p d → Value G (OfForm (G.form r)) q t →
      Value G W (Term.X (G.form r) p q) (A.i d t))
    {W p d q t} (L : Value G W p d) (Q : Value G (OfForm (some r.val)) q t) :
    Value G W (.req r.val p q) (foldReqI r (fun x d=>A.i d (R.liftReply r x)) d t) := by
  induction Q generalizing p d with
  | nil =>
    rw [foldReqI]
    refine .ask (a:=fun z=>Term.X (G.form r) p (z.lift r.val (Γ.length-r.val))) ?_ ?_
    · intro s o _
      exact s.req r o p
    · intro z x h
      exact AI L (R.capture r z x h)
  | @leaf q t _ ih =>
    rw [foldReqI]
    exact .lim (.reqLeaf r.val p q) fun n => rep L (fun h=>ih h) _
  | lim h _ ih =>
    rw [foldReqI]
    exact .lim (.req h) fun n=>ih n L
  | @mv j a t M _ ih =>
    exact .mv (a:=.req r.val p a) (fun s o _=>.req (M s (some r.val) rfl)) (ih L)
  | @ask j i a f M _ ih =>
    rw [foldReqI]
    exact .ask (a:=fun x=>.req r.val p (a x))
      (fun s o _=>.req (M s (some r.val) rfl)) (fun h=>ih h L)

#print axioms Ready.alg
#print axioms Stack.req
#print axioms foldReqI_sound
theorem Stack.req_push {z : LogicUnity.Lanes.AstraA3.Zone} {Γ} {G : Config Γ}
    (s : Stack G) (r : Fin Γ.length) (o : Form) (k : Items) (p : Term z) :
    Term.Move (s.push o (Value G (OfForm o)) k).caps o (.req r.val p .nil)
      (Term.X (G.form r) p
        (((s.payload r).lift r.val (Γ.length-r.val)).lift Γ.length 1)) := by
  have h := (s.push o (Value G (OfForm o)) k).req (oldSlot r) o p
  rw [Stack.payload_old,Config.form_old] at h
  rw [tail_capture_shift _ r.isLt.le]
  simpa [extend,oldSlot] using h

theorem foldReqF_sound {Γ} {G : Config Γ} {r : Fin Γ.length} {R : Ready G}
    {A : Algs Γ} {o : Form}
    (AS : ∀ {p d q t}, WS G o p d → Value G (OfForm (G.form r)) q t →
      WS G o (Term.X (G.form r) p (q.lift Γ.length 1)) (A.f d t))
    {p d q t} (L : WS G o p d) (Q : Value G (OfForm (some r.val)) q t) :
    WS G o (.req r.val p (q.lift Γ.length 1))
      (foldReqF r (fun x u=>A.f u (R.liftReply r x)) d t) := by
  induction Q generalizing p d with
  | nil =>
    intro k v K
    rw [foldReqF]
    refine .ask (a:=fun z=>.unit k (Term.X (G.form r) p (((z.lift r.val (Γ.length-r.val)).lift Γ.length 1)))) ?_ ?_
    · intro s o' e
      have eq : o'=o := e
      subst o'
      exact .unit (s.req_push r o k p)
    · intro z x h
      exact AS L (R.capture r z x h) K
  | @leaf q t _ ih =>
    intro k v K
    rw [foldReqF]
    exact .lim (.unit (.reqLeaf r.val p (q.lift Γ.length 1))) fun n =>
      rep (P := WS G o) (f:=fun x=>.req r.val x (q.lift Γ.length 1))
        (g:=fun d=>foldReqF r (fun x u=>A.f u (R.liftReply r x)) d t)
        L (fun h=>ih h) (2^n) K
  | lim h _ ih =>
    intro k v K
    rw [foldReqF]
    exact .lim (.unit (.req (lifted_lim h _))) fun n=>ih n L K
  | @mv j a t M _ ih =>
    intro k v K
    refine .mv (a:=.unit k (.req r.val p (a.lift Γ.length 1))) ?_ (ih L K)
    intro s o' e
    have eq : o'=o := e
    subst o'
    exact .unit (.req (s.push_move_item o (Value G (OfForm o)) k R.wellTyped (bounded_some r.isLt) (M s (some r.val) rfl)))
  | @ask j i a f M _ ih =>
    intro k v K
    rw [foldReqF]
    refine .ask (a:=fun x=>.unit k (.req r.val p ((a x).lift Γ.length 1))) ?_ (fun h=>ih h L K)
    intro s o' e
    have eq : o'=o := e
    subst o'
    exact .unit (.req (s.push_move_item o (Value G (OfForm o)) k R.wellTyped (bounded_some r.isLt) (M s (some r.val) rfl)))

#print axioms foldReqF_sound

theorem foldReqB_sound {Γ} {G : Config Γ} {r : Fin Γ.length} {R : Ready G}
    {A : Algs Γ} {o : Form}
    (AS : ∀ {p d q t}, BS G o p d → Value G (OfForm (G.form r)) q t →
      BS G o (Term.X (G.form r) p (q.lift Γ.length 1)) (A.b d t))
    {p d q t} (L : BS G o p d) (Q : Value G (OfForm (some r.val)) q t) :
    BS G o (.req r.val p (q.lift Γ.length 1))
      (foldReqB r (fun x c=>A.b c (R.liftReply r x)) d t) := by
  induction Q generalizing p d with
  | nil =>
    intro l u E k v K
    rw [foldReqB]
    refine .ask (a:=fun z=>.unit k (.mark l (Term.X (G.form r) p (((z.lift r.val (Γ.length-r.val)).lift Γ.length 1))))) ?_ ?_
    · intro s o' e
      have eq : o'=o := e
      subst o'
      exact .unit (.mark (s.req_push r o k p))
    · intro z x h
      exact AS L (R.capture r z x h) E K
  | @leaf q t _ ih =>
    intro l u E k v K
    rw [foldReqB]
    exact .lim (.unit (.mark (.reqLeaf r.val p (q.lift Γ.length 1)))) fun n =>
      rep (P := BS G o) (f:=fun x=>.req r.val x (q.lift Γ.length 1))
        (g:=fun d=>foldReqB r (fun x c=>A.b c (R.liftReply r x)) d t)
        L (fun h=>ih h) (2^n) E K
  | lim h _ ih =>
    intro l u E k v K
    rw [foldReqB]
    exact .lim (.unit (.mark (.req (lifted_lim h _)))) fun n=>ih n L E K
  | @mv j a t M _ ih =>
    intro l u E k v K
    refine .mv (a:=.unit k (.mark l (.req r.val p (a.lift Γ.length 1)))) ?_ (ih L E K)
    intro s o' e
    have eq : o'=o := e
    subst o'
    exact .unit (.mark (.req (s.push_move_item o (Value G (OfForm o)) k R.wellTyped (bounded_some r.isLt) (M s (some r.val) rfl))))
  | @ask j i a f M _ ih =>
    intro l u E k v K
    rw [foldReqB]
    refine .ask (a:=fun x=>.unit k (.mark l (.req r.val p ((a x).lift Γ.length 1)))) ?_ (fun h=>ih h L E K)
    intro s o' e
    have eq : o'=o := e
    subst o'
    exact .unit (.mark (.req (s.push_move_item o (Value G (OfForm o)) k R.wellTyped (bounded_some r.isLt) (M s (some r.val) rfl))))

#print axioms foldReqB_sound

end LogicUnity.CrossRepo.DotConeOwnerComposition

import LogicUnity.CrossRepo.DotConeOwnerCompositionRequest

namespace LogicUnity.CrossRepo.DotConeOwnerComposition
open DotConeForest (Term Form Cap Items Forest Body)

structure Sound {Γ} (G : Config Γ) (h : Form) (A : Algs Γ) : Prop where
  items : ∀ {W p d q t}, Value G W p d → Value G (OfForm h) q t →
    Value G W (Term.X h p q) (A.i d t)
  forest : ∀ {o l u q t}, WS G o l u → Value G (OfForm h) q t →
    WS G o (Term.X h l (q.lift Γ.length 1)) (A.f u t)
  body : ∀ {o b c q t}, BS G o b c → Value G (OfForm h) q t →
    BS G o (Term.X h b (q.lift Γ.length 1)) (A.b c t)

theorem Sound.node {Γ} {G : Config Γ} (R : Ready G) : Sound G none (nodeAlgs Γ) :=
  ⟨Value.node,WS.node R.wellTyped,BS.node R.wellTyped⟩

theorem Sound.req {Γ} {G : Config Γ} {R : Ready G} {r : Fin Γ.length} {A : Algs Γ}
    (S : Sound G (G.form r) A) :
    Sound G (some r.val) (reqAlgs r (R.liftReply r) A) :=
  ⟨foldReqI_sound (R:=R) S.items,foldReqF_sound (R:=R) S.forest,foldReqB_sound (R:=R) S.body⟩

theorem Ready.alg_sound {Γ} {G : Config Γ} (R : Ready G) (r : Fin Γ.length) :
    Sound G (some r.val) (R.alg r) := by
  rw [Ready.alg]
  apply Sound.req
  split
  · simpa only [*] using Sound.node R
  · rename_i j e
    let i : Fin Γ.length := ⟨j,(R.wellTyped r j e).trans r.isLt⟩
    have h : Sound G (some j) (R.alg i) := R.alg_sound i
    exact Eq.mp (congrArg (fun a => Sound G a (R.alg i)) e.symm) h
termination_by r.val
decreasing_by exact R.wellTyped r _ (by assumption)

theorem boundedAlgs_sound {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) : Sound G o (boundedAlgs R o h) := by
  cases o with
  | none => exact Sound.node R
  | some r => exact R.alg_sound ⟨r,h r rfl⟩

#print axioms Ready.alg_sound
#print axioms boundedAlgs_sound
end LogicUnity.CrossRepo.DotConeOwnerComposition

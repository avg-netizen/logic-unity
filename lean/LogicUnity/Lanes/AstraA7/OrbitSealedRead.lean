import LogicUnity.Lanes.AstraA7.OrbitModel

/-! Sample worlds that preserve an actual read
capsule, not only its surrounding nominal marks.
The whole archive is not fixed. Forgetting a seal
is a one-way projection, so this does not identify
the sealed and unsealed rank problems. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {w : World} {f g : ℕ→ℕ} {P Q : Pat} {r : R}

structure Capsule (w : World) where
  ctx : w.Ctx
  start : ℕ
  packet : Pat
  positive : 0 < start
  support : ∀ r∈packet,∀ x∈r.1,x ≤ start+packet.length

def Capsule.stop (x : Capsule w) := x.start+x.packet.length

def Capsule.real (x : Capsule w) (P : Pat) : Prop :=
  w.real x.ctx P ∧ ∃ U V,U.length+1=x.start ∧ P=U++x.packet++V

structure CapsuleRel (x y : Capsule w) (f : ℕ→ℕ) : Prop where
  context : w.mor x.ctx y.ctx f
  enter : f x.start=y.start
  leave : f x.stop=y.stop
  contents : tr f x.packet=y.packet

theorem CapsuleRel.comp {x y z : Capsule w} (a : CapsuleRel x y f) (b : CapsuleRel y z g) :
    CapsuleRel x z (g∘f) := by
  refine ⟨w.comp a.context b.context,by simp [a.enter,b.enter],by simp [a.leave,b.leave],?_⟩
  rw [←tr_comp,a.contents,b.contents]

def sealed (w : World) : World where
  Ctx := Capsule w
  top x := max (w.top x.ctx) x.stop
  real := Capsule.real
  mor := CapsuleRel
  high x := (w.high x.ctx).trans (le_max_left ..)
  fix := by
    intro x f a
    refine ⟨w.fix (fun y b=>a y (b.trans (le_max_left ..))),?_,a _ (le_max_right ..),?_⟩
    · exact a _ ((Nat.le_add_right _ _).trans (le_max_right _ _))
    unfold tr
    conv_rhs => rw [←List.map_id x.packet]
    apply List.map_congr_left
    intro t mt
    apply Prod.ext
    · exact (List.map_congr_left (fun y my=>a y ((x.support _ mt _ my).trans (le_max_right _ _)))).trans (List.map_id _)
    rfl
  comp := CapsuleRel.comp

theorem sealed_per (per : Persistent w) : Persistent (sealed w) := by
  intro x P Q h pref
  change Capsule.real x P at h
  change Capsule.real x Q
  obtain ⟨real,U,V,pin,eq⟩ := h
  have future := per _ _ _ real pref
  obtain ⟨R,out⟩ := pref
  exact ⟨future,U,V++R,pin,by rw [←List.append_assoc,←eq];exact out.symm⟩

theorem capsule_forget (x : Capsule w) : View w x.ctx (sealed w) x := by
  refine ⟨fun z y=>z=y.ctx,⟨?_,?_,?_⟩,rfl⟩
  · intro z y h
    rw [h]
    exact le_max_left ..
  · rintro _ _ _ rfl h
    exact h.1
  rintro _ _ y' _ rfl m
  exact ⟨y'.ctx,m.context,rfl⟩

theorem Capsule.read {x : Capsule w} (real : (sealed w).real x P)
    (lo : cutLo r=x.start) (hi : cutHi r=x.stop) : spanRows P r=x.packet := by
  obtain ⟨_,U,V,pin,eq⟩ := real
  unfold spanRows
  rw [lo,hi,Capsule.stop,Nat.add_sub_cancel_left,←pin,Nat.add_sub_cancel,eq,List.append_assoc,
    List.drop_left,List.take_left]

/-- Every visited realization of the countable
sample retains the exact query capsule at that
point. The same property holds after replacing the
context along a sampled morphism. -/
theorem sampled_capsule_read (per : Persistent w) (x : Capsule w) (p : Index)
    (real : (sample (sealed_per per) x).world.real p P)
    (lo : cutLo r=(visit (sealed w) x p).start)
    (hi : cutHi r=(visit (sealed w) x p).stop) :
    spanRows P r=(visit (sealed w) x p).packet :=
  Capsule.read real lo hi

theorem sampled_capsule_transports (per : Persistent w) (x : Capsule w)
    {p q : Index} (move : (sample (sealed_per per) x).world.mor p q f) :
    (visit (sealed w) x q).packet=tr f (visit (sealed w) x p).packet :=
  (show CapsuleRel (visit (sealed w) x p) (visit (sealed w) x q) f from move).contents.symm

#print axioms sealed_per
#print axioms capsule_forget
#print axioms sampled_capsule_read
#print axioms sampled_capsule_transports
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

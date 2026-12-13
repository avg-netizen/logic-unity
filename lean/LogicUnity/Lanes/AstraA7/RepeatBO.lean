import LogicUnity.Lanes.AstraA7.RepeatSix
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem six_carries (u : Under Floor.F P) (r : Ranked P)
    (hh : 3<h) (ad : P.length+1=h) (test : LaterSix P h) :
    ∀ X,Under P X → LongTail X → Carries (host P h) h (h+1) X := by
  have g := AstraA9.under_floor _ u
  have v := g.valid
  have s := g.stable
  intro X old long
  obtain ⟨vx,sx,rx⟩ := under_rank v s r old
  have ac := acc_transGen_iff.mpr ((ranked_iff_acc vx).mp rx)
  clear vx sx rx
  induction ac with
  | intro X _ ih =>
    intro D c eq z rd actual
    have bc : h+1<c := by obtain ⟨B,e,_⟩ := z;simp [e] at eq;omega
    have size : (host P h++D).length=c-2+1 := by simp [host];omega
    have A := assignment (by omega : h<h+1) bc
    obtain ⟨vx,sx,rx⟩ := under_rank v s r old
    have w := AstraA9.under_floor _ actual
    have pre : image (host P h++D) (rename h (h+1) c) base <+:
        image (host P h++D) (rename h (h+1) c) X := by
      obtain ⟨B,e⟩ := vx.starts
      rw [←e,image_add (U:=base) (by decide)]
      exact List.prefix_append ..
    have w0 := AstraA9.under_floor _ (floor_pre actual pre
      (by rw [image_base];simp [host];omega))
    refine (A.action size (show 0<h by omega) vx sx rx w.valid w.stable).mpr
      ⟨start_rank hh ad r eq z rd w0.valid w0.stable,?_⟩
    intro U t vu q vt st rt' low under _ _ _ rz
    have step := sub actual under
    have long' := route_long long vx sx rx q
    have lu := (long'.snoc vu).1
    have ou := sub old q.under
    rcases low_row long' vu vt st low with e|⟨x,p,two,xp,pi,e⟩
    · subst t
      have k := ih _ (q.descend vx sx rx (strict vt st vu rt'))
        (.pre ou (List.prefix_append ..) vu.starts) lu
      exact root_output hh (by omega) (by simp [host];omega) eq z rd vu lu k step
    have dx := no_long_read (sub u ou) vu (.inr ⟨two,xp,pi,e⟩)
    subst x
    subst t
    apply six_output hh ad test _ eq z rd rz step
    exact ⟨ou,vu,lu,xp,by omega,rt',fun n=>ih _ (q.descend vx sx rx (spread_strict xp vt st rt' n))
      (sub ou (spread_under xp vt n)) (lu.spread xp (by omega) n)⟩

theorem floor_six : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → LaterSix (Floor.bare (n+1)) (5+2*n) := by
  constructor
  · intro bo n _ U p _ D c eq _ z rd S i j Z _ under
    have br := six_branch (S:=S) (by omega) (bare_call n).1 eq z rd under
    have r := (exists_congr (fun α=>(Floor.floor_bo α).symm)).mp bo
    have g := AstraA9.under_floor _ (.self (P:=Floor.F))
    exact (under_rank g.valid g.stable r (sub under (under_call (br.call 0)))).2.2
  intro t
  apply floor_test.mpr
  intro n r
  obtain ⟨u,_,_⟩ := bare_under (n+1)
  have ad := (bare_call n).1
  have hh : 3<5+2*n := by omega
  have k := six_carries u r hh ad (t n r) _ .self (long_bare _)
  have g := AstraA9.under_floor _ (floor_cap n).1
  have rd : Ranked (seat (Floor.bare (n+1)) (5+2*n)) := by
    have pre : seat (Floor.bare (n+1)) (5+2*n) <+: top (Floor.bare (n+1)) (5+2*n) :=
      List.prefix_append ..
    have y := AstraA9.under_floor _ (floor_pre (floor_cap n).1 pre (by simp [seat]))
    have a := y.valid
    have l := y.stable
    unfold seat at a l ⊢
    rw [List.append_assoc] at a l ⊢
    exact ((strong_root hh).child (pointer _ _) hh rfl).apply ad a l r
  rw [←seat_iff hh ad r g.valid g.stable,(home_step hh ad g.valid g.stable).2]
  exact k [pt (5+2*n) (5+2*n+1)] _ rfl ⟨[],by simp,by simp⟩ rd (floor_home n)

#print axioms six_carries
#print axioms floor_six
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

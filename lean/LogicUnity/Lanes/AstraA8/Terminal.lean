import LogicUnity.Lanes.AstraA8.ThreeJump

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

/-- One-step version of the internal cases of attach_exact. Minimize
the marked source first, so the external exit is the actual last row. -/
theorem terminal_for {Fml : Pat→Prop} (closed : Closed Fml)
    (geometry : ∀ {Q}, Fml Q → Valid Q ∧ Clean Q)
    {S : ℕ→Prop} {f : ℕ→ℕ} {E : ℕ→ℕ→Stamp→Prop}
    (F : Ren H.length K.length S f) (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (v : Valid (H++V)) (c : Clean (H++V)) (ac : A (H++V)) (mark : Mark H.length S E V)
    (d : Fml (K++V.map (mapRow f))) (no : ¬A (K++V.map (mapRow f)))
    (ih : ∀ U, TransGen (StepR rawStep) (H++U) (H++V) → Valid (H++U) →
      Clean (H++U) → Mark H.length S E U → Fml (K++U.map (mapRow f)) →
      A (K++U.map (mapRow f))) :
    ∃ B t, V=B++[t] ∧ src t≤H.length ∧ A (K++B.map (mapRow f)) := by
  rcases nil_or_last V with rfl|⟨B,t,rfl⟩
  · simp at no;contradiction
  rw [←List.append_assoc] at v c ac ih
  rw [List.map_append,List.map_singleton,←List.append_assoc] at d no
  have hp := bh.trans (List.prefix_append H B)
  have kp := bk.trans (List.prefix_append K (B.map (mapRow f)))
  have vp := v.prefix hp (List.prefix_append ..)
  have cp := clean_pre c (List.prefix_append (H++B) [t])
  have mb : Mark H.length S E B := mark.sub (List.subset_append_left ..)
  have pref := earlier v c ac hp (List.prefix_append ..) (by simp)
  have pre := ih _ pref vp cp mb (closed.pre d (List.prefix_append ..) kp)
  have rt := rowAt_last v
  have st := mark.1 t (by simp)
  have shd := st _ (head_mem rt)
  by_cases out : src t≤H.length
  · exact ⟨B,t,rfl,out,pre⟩
  exfalso
  apply no
  have nice := c t (by simp) (by rw [rt.own]; have := vp.base_len; omega)
  refine Acc.intro _ ?_
  rintro Z ⟨k,hz⟩
  have dz := closed.step d ⟨k,hz⟩
  have w := (geometry d).1
  rcases nice with ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|⟨a,_⟩
  · change ¬ 2≤H.length at out
    exact absurd bh.length_le out
  · change ¬ p≤H.length at out
    have l : H.length<p := by omega
    have ps := st p (by simp)
    obtain ⟨le,run⟩ := node_run pa v k
    have nt : mapRow f (([0,1,2,p,i,j] : Row),3)=([0,1,2,f p,f i,f j],3) := by
      simp [mapRow,F.fix]
    rw [nt] at w hz
    have rt' := (node_run (F.big ps pa) w k).2
    rw [F.lay mb.1 l] at rt'
    rw [rt'] at hz
    cases hz
    rw [lay l] at run
    refine ih _ (.single ⟨k,run⟩) (raw_call_valid v run) (clean_step v c ⟨k,run⟩) ?_ dz
    exact (mb.sub (fun _ h=>List.mem_of_mem_take h)).app
      ((mb.sub (tail_drop l B)).blocks F p l (fun _ h=>row_mem vp (List.mem_of_mem_drop h)) _)
  rw [src,if_neg (not_lt.mpr a)] at out
  have l : H.length<cutLo t := by omega
  have ha := F.big shd a
  by_cases fail : copied (K++B.map (mapRow f)++[mapRow f t])=none
  · have cs : Raw.case (K++B.map (mapRow f)++[mapRow f t])=.del := by
      unfold Raw.case
      rw [if_neg (by have := bk.length_le; change 2≤K.length at this; simp; omega),if_pos fail]
    rw [step_del cs hz,List.dropLast_concat]
    exact pre
  rw [←F.head] at ha
  have fit := fits_of_copy w ha fail
  obtain ⟨orig,same⟩ := F.mirror v mark.1 l fit
  have e := step_M (high_case w ha fit)
    (m_run w (clean_pre (geometry d).2 (List.prefix_append ..)) ha fit) hz
  rw [same,List.append_assoc,←List.map_append] at e
  subst Z
  have run : rawStep (H++B++[t]) 0=
      some (H++(B++(spanRows (H++B) t).map (mapRow (act t)))) := by
    simp only [rawStep,high_case v a orig,if_pos,m_run v cp a orig]; rw [List.append_assoc]
  refine ih _ (.single ⟨0,run⟩) (raw_call_valid v run) (clean_step v c ⟨0,run⟩) ?_ dz
  have sub : spanRows (H++B) t ⊆ B := fun _ h=>tail_drop l B (List.mem_of_mem_take h)
  exact mb.app ((mb.sub sub).move F (act_ren rt a) orig.dom
    (fun _ h=>row_mem vp (sub_span h)) (fun _ dx z=>(external rt l dx z).1))

theorem terminal {S : ℕ→Prop} {f : ℕ→ℕ} {E : ℕ→ℕ→Stamp→Prop}
    (F : Ren H.length K.length S f) (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (v : Valid (H++V)) (c : Clean (H++V)) (ac : A (H++V)) (mark : Mark H.length S E V)
    (d : Six (K++V.map (mapRow f))) (no : ¬A (K++V.map (mapRow f)))
    (ih : ∀ U, TransGen (StepR rawStep) (H++U) (H++V) → Valid (H++U) →
      Clean (H++U) → Mark H.length S E U → Six (K++U.map (mapRow f)) → A (K++U.map (mapRow f))) :
    ∃ B t, V=B++[t] ∧ src t≤H.length ∧ A (K++B.map (mapRow f)) :=
  terminal_for six_closed (fun s=>⟨s.1,s.2.1⟩) F bh bk ak v c ac mark d no ih

def Origin (V : Pat) (t : R) := ∃ y∈V, src y=src t ∧ hd y=hd t ∧ stamp y=stamp t

theorem direct {E : ℕ→ℕ→Stamp→Prop} (a : Test o V) (s : Six (o.out V))
    (bad : ¬A (o.out V)) (m : Mark o.H.length o.S E V)
    (ih : ∀ U, TransGen (StepR rawStep) (o.H++U) (o.H++V) → Valid (o.H++U) →
      Clean (o.H++U) → Mark o.H.length o.S E U → Six (o.out U) → A (o.out U)) :
    ∃ B t, V=B++[t] ∧ Link o V t (o.out B) (mapRow o.f t) ∧
      Failure (o.out B) (mapRow o.f t) := by
  obtain ⟨B,t,rfl,e,pre⟩ := terminal a.ren a.left a.right a.start a.valid a.clean a.ranked m s bad ih
  have eq : o.out (B++[t])=o.out B++[mapRow o.f t] := by simp [Op.out]
  rw [eq] at s bad
  have v := a.valid
  have g := a.clean
  have ax := a.ranked
  rw [←List.append_assoc] at v g ax
  have sub : o.out B<+:o.out B++[mapRow o.f t] := List.prefix_append ..
  have w := s.1.prefix (a.right.trans (List.prefix_append ..)) sub
  exact ⟨B,t,rfl,⟨by simp,e,B,t,rfl,rfl,rfl,m.1,by rw [List.append_assoc];exact .refl _,
    v,g,ax,rfl,rfl,a.ren.src t (m.1 _ (by simp) _ (head_mem (rowAt_last v))),a.ren.head _,
    w,s.1,s.2.1,by rw [eq];exact .self,pre⟩,w,s,pre,bad⟩

#print axioms terminal_for
#print axioms direct
end LogicUnity.Lanes.AstraA8.Transform

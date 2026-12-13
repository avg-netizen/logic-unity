import LogicUnity.Lanes.AstraA7.ParamCopy
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

theorem acted (q : Block w x h b D) (hh : w.top x<h) (hb : h<b) (bp : b≤p) (pj : p<j) :
    Block w x p j (tr (action h b j p) D) := by
  let f := action h b j p
  have up (u) (l : b≤u) : f u=u+(j-b) := by unfold f action;split_ifs <;> omega
  have lo : f h=p := by simp [f,action,hb]
  have hi : f b=j := by rw [up _ le_rfl];omega
  have a : Map w x x h b f := by
    have := w.high x
    exact ⟨⟨fun _ _=>if_pos (by omega),by omega,by rw [hi];exact up⟩,
      w.fix (fun _ _=>if_pos (by omega)),by omega,by omega⟩
  simpa only [lo,hi] using q.map a

/-- The crossing reads a block in the earlier world. Its answer,
redirected to the interior aim, also acts in the extended world. -/
theorem read_level (per : Persistent w) (l : Level w) (ci : l.c< i) (ij : i<j) :
    Red w.push l i j [pointRow l.h l.b l.c i j] := by
  apply Red.step
  rintro V ⟨U,D,_,ad,eq,q,p⟩ _ v s
  have hh := l.hh
  have hb := l.hb
  have bc := l.bc
  have br := point_copy (q.get hh hb).1 ((w.high _).trans_lt hh) hb ad eq p v s
  have d := weaken per l ci (acted q hh hb (by omega) ij)
  exact single _ br fun _=>⟨_,rfl,d⟩

theorem node (per : Persistent w) (l : Level w) (i j) :
    Block w.push l i j [pointRow l.h l.b l.c i j] := by
  refine ⟨by simp,?_⟩
  intro m f a
  change Level w at m
  have u : m.c<f i := a.pos
  have v := a.lt
  have r := a.rel
  change w.mor l.prev m.prev f ∧ f l.h=m.h ∧ f l.b=m.b ∧ f l.c=m.c at r
  rw [show tr f [pointRow l.h l.b l.c i j]=[pointRow m.h m.b m.c (f i) (f j)] by
    simp [tr,pointRow,mapRow,a.add,r.2.1,r.2.2.1,r.2.2.2]]
  have := m.hb;have := m.bc
  exact ⟨by simp [Clear,pointRow,suitable];omega,read_level per m u v⟩

theorem clear_add (r : Clear h b D) (q : Clear c i E) (bc : b≤c) (bi : b≤ i)
    (low : ∀ t∈E,∀ a∈t.1,a<c → a≤h ∨ b≤a) : Clear h b (D++E) := by
  intro t ht
  rcases List.mem_append.mp ht with u|u
  · exact r _ u
  exact ⟨fun a e=>by
    by_cases z : a<c
    · exact low t u a e z
    omega,fun s=>bi.trans ((q _ u).2 s)⟩

#print axioms acted
#print axioms read_level
#print axioms node
#print axioms clear_add
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param


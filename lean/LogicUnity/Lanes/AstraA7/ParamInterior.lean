import LogicUnity.Lanes.AstraA7.ParamBO
import LogicUnity.Lanes.AstraA7.RepeatNeed
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {H G X : Pat}

/-- Fixed prefix before the aim. No reachability condition on the final append. -/
def Interior (H : Pat) (j : ℕ) (B : Pat) :=
  ∀ G : Pat,Sequence j B G → Ranked (H++G) →
    let Y := H++G++tr (sh j G.length) B
    Valid Y → Stable Y → Ranked Y

theorem ranked_left (v : Valid (U++E)) (s : Stable (U++E)) (r : Ranked (U++E))
    (lo : 2≤U.length) : Valid U ∧ Stable U ∧ Ranked U :=
  under_rank v s r (.pre .self (List.prefix_append ..)
    (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) lo))

theorem chunk_layer (hh : 3<h) (hb : h<b) (bc : b<c) (cj : c<j)
    (a : Uniform.Layer h b c j B) (q : Chunk j B i T) (ad : U.length+1=i)
    (v : Valid (U++T)) (s : Stable (U++T)) (r : Ranked (U++T)) :
    Uniform.Layer h b c i T := by
  induction q with
  | seed d e => rw [←e];exact a.slide hh hb bc cj d
  | @add T E q z ih =>
    rw [←List.append_assoc] at v s r
    have ji : j≤ i := by
      clear ih s r z v
      induction q with
      | seed => omega
      | add _ _ k => exact k
    obtain ⟨vx,sx,rx⟩ := ranked_left v s r (by simp;omega)
    have t := ih vx sx rx
    have y := enclosed_good (by omega) (by have := t.1;omega) (by simp;omega) z v s r
    exact t.child y rfl

theorem sequence_stem (hh : 3<h) (hb : h<b) (bc : b<c)
    (t : Uniform.Stem h b c S) (l : c+S.length=j) (a : Uniform.Layer h b c j B)
    (g : Sequence j B G) (ad : H.length+1=j)
    (v : Valid (H++G)) (s : Stable (H++G)) (r : Ranked (H++G)) :
    Uniform.Stem h b c (S++G) := by
  have cj : c<j := by have := t.1;omega
  induction g with
  | nil => simpa using t
  | add g q ih =>
    rw [←List.append_assoc] at v s r ⊢
    obtain ⟨vx,sx,rx⟩ := ranked_left v s r (by simp;omega)
    exact (chunk_layer hh hb bc cj a q (by simp;omega) v s r).get (ih vx sx rx) (by simp;omega)

theorem layer_interior (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (t : Uniform.Stem h (h+1) c S) (l : c+S.length=j)
    (a : Uniform.Layer h (h+1) c j B) :
    Interior (host P h++D++S) j B := by
  intro G g r Y v s
  have bc : h+1<c := by obtain ⟨T,e,_⟩ := z;simp [e] at eq;omega
  have cj : c<j := by have := t.1;omega
  unfold Y at v s ⊢
  have p := List.prefix_append (host P h++D++S++G) (tr (sh j G.length) B)
  have pre := List.prefix_of_prefix_length_le v.starts p (by change 2≤_;simp [host];omega)
  have vg := v.prefix pre p
  have sg := stable_prefix v s p
  have k := sequence_stem hh (by omega) bc t l a g (by simp [host];omega) vg sg r
  obtain ⟨v',s',r'⟩ := ranked_left vg sg r (by simp [host];omega)
  have rd := (ranked_left v' s' r' (by simp [host];omega)).2.2
  rw [List.append_assoc (host P h++D) S,List.append_assoc (host P h++D)] at v s ⊢
  exact rank_stem hh ad eq z rd
    ((a.slide hh (by omega) bc cj G.length).get k (by simp;omega)) v s

theorem root_interior (n : ℕ) (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (l : c+(body h (h+1) c (Floor.bare n)).length=j) :
    Interior (host P h++D++body h (h+1) c (Floor.bare n)) j [translated h (h+1) c j] :=
  layer_interior hh ad eq z (bare_all n _ _ _) l (Uniform.root _ _ _ _)

/-- The reachability-relative insertion from run 10 now holds for every nonempty suffix. -/
theorem interior_under (u : Under Floor.F X) (p : 0<B.length) (H : Pat) (j : ℕ) :
    Reuse X H j B j B :=
  ⟨p,fun d=>⟨.seed d rfl,fun _ _ _ _ y=>by
    have t := sub u y
    have v : Valid Floor.F := valid_iff_syntax.mpr (by decide)
    exact (under_rank v (stable_of_local (by decide)) floor_ranked t).2.2⟩⟩

#print axioms ranked_left
#print axioms chunk_layer
#print axioms sequence_stem
#print axioms layer_interior
#print axioms root_interior
#print axioms interior_under
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

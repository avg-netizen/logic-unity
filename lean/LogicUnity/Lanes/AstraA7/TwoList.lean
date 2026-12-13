import LogicUnity.Lanes.AstraA7.TwoDescent
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawStablePrefixAccess

theorem read_unique {x y z w : ℕ} (a : ReadAt i t x y) (b : ReadAt i t z w) :
    x=z ∧ y=w := by
  rcases a with ⟨rfl,rfl,rfl⟩|⟨_,_,_,rfl⟩ <;>
    simp [ReadAt,rt] at b <;> grind

def Listed (P V : Pat) (h b : ℕ) (L : List (Pat × ℕ)) :=
  ∀ Z p,Need P V h b Z p → (Z,p)∈L

theorem finite_need (v : Valid P) (s : Stable P) (r : Ranked P) (V : Pat) (h b : ℕ) :
    ∃ L,Listed P V h b L := by
  have ac := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  induction ac generalizing V h b with
  | intro P ax ih =>
    have next : ∃ L,∀ Q,Raw.case P=.M → M P=some Q → Listed Q V h b L := by
      by_cases e : ∃ Q,Raw.case P=.M ∧ M P=some Q
      · obtain ⟨Q,c,m⟩ := e
        have q : StepR rawStep Q P := ⟨0,by erw [rawStep,c];exact m⟩
        obtain ⟨L,k⟩ := ih Q (.single q) (M_valid v m) (raw_stable v s q)
          (RawLiteralReach.Reaches.ranked (.single q) r) V h b
        exact ⟨L,fun T _ u=>Option.some.inj (m.symm.trans u) ▸ k⟩
      exact ⟨[],fun Q c m=>(e ⟨Q,c,m⟩).elim⟩
    obtain ⟨L,n⟩ := next
    have rest : ∃ G,∀ U t,P=U++[t] → Valid U → Listed U V h b G ∧
        ∀ x y,ReadAt (U.length+1) t x y → Listed (U.take (x-1)) (placed U V h b)
          (rename h b (b+1) y) (rename h b (b+1) (U.length+1)) G := by
      by_cases e : ∃ U t,P=U++[t] ∧ Valid U
      · obtain ⟨U,t,rfl,vu⟩ := e
        have m := strict v s vu r
        obtain ⟨_,su,ru⟩ := under_rank v s r (.pre .self (List.prefix_append ..) vu.starts)
        obtain ⟨A,g⟩ := ih U m vu su ru V h b
        have answers : ∃ B,∀ x y,ReadAt (U.length+1) t x y → Listed (U.take (x-1)) (placed U V h b)
            (rename h b (b+1) y) (rename h b (b+1) (U.length+1)) B := by
          by_cases f : ∃ x y,ReadAt (U.length+1) t x y
          · obtain ⟨x,y,a⟩ := f
            have := vu.base_len
            have bd : 2≤x ∧ x≤U.length := by unfold ReadAt at a;omega
            let T := U.take (x-1)
            let W := placed U V h b
            let p := rename h b (b+1) y
            let j := rename h b (b+1) (U.length+1)
            have k : ∃ B,Listed T W p j B := by
              by_cases z : x=2
              · have sz : T.length=1 := by simp [T,z];omega
                have first : T=[([0,1,2],1)] := by
                  obtain ⟨B,u⟩ := vu.starts
                  unfold T;rw [←u,z];rfl
                refine ⟨[(W,p)],?_⟩
                generalize T=R at sz first ⊢
                intro Z q d
                cases d with
                | start => simp
                | lead l => omega
                | pop a _ | read a _ _ => have := a.base_len;simp only [List.length_append,List.length_singleton] at sz;omega
                | call lo _ _ _ =>
                  simp at sz
                  simp [sz] at first
                  rw [first] at lo
                  contradiction
              have k := complete_proper_prefix_strict v s r (k:=x-1) (by omega) (by simp;omega)
              rw [List.take_append_of_le_length (by omega)] at k
              have pre : T <+: U := List.take_prefix ..
              have b0 := List.prefix_of_prefix_length_le vu.starts pre
                (by change 2≤_;rw [show T=U.take (x-1) by rfl,List.length_take];omega)
              obtain ⟨w,l,d⟩ := under_rank vu su ru (.pre .self pre b0)
              exact ih T k w l d W p j
            obtain ⟨B,l⟩ := k
            refine ⟨B,fun z w e=>?_⟩
            obtain ⟨rfl,rfl⟩ := read_unique a e
            exact l
          exact ⟨[],fun x y a=>(f ⟨x,y,a⟩).elim⟩
        obtain ⟨B,k⟩ := answers
        refine ⟨A++B,fun X r e _=>?_⟩
        obtain ⟨rfl,c⟩ := List.append_inj e (by simpa using congrArg List.length e)
        obtain rfl := List.cons.inj c |>.1
        exact ⟨fun _ _ d=>List.mem_append_left _ (g _ _ d),
          fun x y a _ _ d=>List.mem_append_right _ (k x y a _ _ d)⟩
      exact ⟨[],fun U t d w=>(e ⟨U,t,d,w⟩).elim⟩
    obtain ⟨G,g⟩ := rest
    refine ⟨(V,h)::(V++[pt h b],b)::(L++G),?_⟩
    intro Z p d
    cases d with
    | start | lead => simp
    | pop u a => exact .tail _ (.tail _ (List.mem_append_right _ ((g _ _ rfl u).1 _ _ a)))
    | call _ c m a => exact .tail _ (.tail _ (List.mem_append_left _ (n _ c m _ _ a)))
    | read u e a => exact .tail _ (.tail _ (List.mem_append_right _ ((g _ _ rfl u).2 _ _ e _ _ a)))

#print axioms read_unique
#print axioms finite_need
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

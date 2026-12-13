import LogicUnity.Lanes.AstraA8.HistorySparseFullWorld

/-! A ranked literal donor can be tested in a sparse world. Handling an
external exit may change the world, but the read itself uses raw
accessibility of the donor, not numerical size of the test context. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {Γ : List ℕ} {f : ℕ→ℕ} {L : ℕ→Prop} {n : ℕ} {H D K : Pat} {q : R}

/-- Clean syntax with no numeric width bound. -/
def Tape (P : Pat) := Valid P ∧ Clean P

theorem policy : Worlds.PrefixClass Tape :=
  ⟨fun h=>h.1,fun h p b=>⟨h.1.prefix b p,clean_pre h.2 p⟩⟩

theorem closed : Closed Tape :=
  ⟨policy.pre,fun h st=>⟨raw_call_valid h.1 st.choose_spec,clean_step h.1 h.2 st⟩⟩

abbrev Real := Worlds.Real Tape
abbrev Block := Worlds.Block Tape

structure Failure (W : Pat) (q : R) : Prop where
  pre : Valid W
  tape : Tape (W++[q])
  start : A W
  fail : ¬A (W++[q])

theorem Failure.bad (f : Failure K q) : Bad Tape (src q) (hd q) :=
  ⟨_,_,f.pre,f.tape.1,f.tape.2,f.tape,f.start,f.fail,rfl,rfl⟩

theorem Failure.nice (f : Failure K q) : Nice q :=
  f.tape.2 q (by simp) (by rw [(rowAt_last f.tape.1).own];have := f.pre.base_len;omega)

theorem Failure.copy (f : Failure K q) (hi : 3≤hd q) :
    let op := copyOp K q
    Test op (spanRows K q) ∧ Tape (op.out (spanRows K q)) ∧ ¬A (op.out (spanRows K q)) := by
  have fit := bad_fit f.tape.1 f.pre f.start f.fail hi
  obtain ⟨test,go⟩ := copy_test f.pre f.tape.1 f.tape.2 f.start hi fit
  refine ⟨test,closed.step f.tape go,?_⟩
  intro yes
  apply f.fail
  refine Acc.intro _ ?_
  rintro X ⟨k,hk⟩
  rw [step_M (high_case f.tape.1 hi fit)
    (m_run f.tape.1 (clean_pre f.tape.2 (List.prefix_append ..)) hi fit) hk]
  exact yes

/-- The exit callback sees the native raw descendant, the actual reindexed
world and the sparse map on the terminal's used names. -/
def Exits (E : ℕ→ℕ→Stamp→Prop) (Γ : List ℕ) (n : ℕ) (H D : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ (g : ℕ→ℕ) (K C : Pat) (t : R),
    SparseMove Γ (n+1) ((C++[t]).map (mapRow f)) g → K.length+1=g (n+1) →
    Real (Γ.map g) (K++C.map (mapRow (g∘f))) →
    Failure (K++C.map (mapRow (g∘f))) (mapRow (g∘f) t) →
    TransGen (StepR rawStep) (H++C) (H++D) → Valid (H++C) → Clean (H++C) →
    OnRows L (C++[t]) → L (src t) → src t≤H.length → E (src t) (hd t) (stamp t) →
    src (mapRow (g∘f) t)=g (f (src t)) → hd (mapRow (g∘f) t)=g (f (hd t)) →
    (∀ y∈(mapRow (g∘f) t).1, y<g (n+1) →
      ∃ x, Keep Γ n (C++[t]) L f x ∧ x≤H.length ∧ g (f x)=y) → False

/-- Turn a ranked source into a block. An external exit is tested with
the actual transformed prefix certified in the reindexed world. The test
map need only be ordered on the names it can use. -/
theorem action {E : ℕ→ℕ→Stamp→Prop} (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : Mark H.length L E D) (off : Admitted Γ H.length L f)
    (safe : ∀ p b σ, E p b σ → L p → p≤H.length → f p≤2 ∨ f p∈Γ)
    (stop : Exits E Γ n H D L f) : Block Γ (n+1) (D.map (mapRow f)) := by
  have aux : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ReflTransGen (StepR rawStep) X (H++D) → ∀ V, X=H++V →
      Valid X → Clean X → Mark H.length L E V → Block Γ (n+1) (V.map (mapRow f)) := by
    intro X acc
    induction acc with
    | intro X down ih =>
      rintro path V rfl valid clean sup
      have rank : A (H++V) := acc_transGen_iff.mp (.intro _ down)
      constructor
      · intro r mr y my
        by_cases le : y≤n
        · obtain ⟨x,t,l,rfl⟩ := old_names F sup.1 r mr y my le
          rcases off _ t l with sm|m|hi
          · exact .inl sm
          · exact .inr (.inl m)
          by_cases paid : f x≤2 ∨ f x∈Γ
          · exact paid.elim Or.inl (fun e=>.inr (.inl e))
          refine .inr (.inr (.inr ⟨hi,?_⟩))
          intro eq
          obtain ⟨r,m,rfl⟩ := List.mem_map.mp mr
          obtain ⟨_,row⟩ := row_mem valid (List.mem_append_right _ m)
          rw [F.src r (sup.1 _ m _ (head_mem row))] at eq
          have ext : src r≤H.length := by
            by_contra! gt
            rw [eq,F.shift _ gt] at le
            have := F.le;omega
          exact paid (eq.symm ▸ safe _ _ _ (sup.2 _ m ext) (sup.1 _ m _ (src_mem row)) ext)
        exact .inr (.inr (.inl (by omega)))
      intro B sub g mv K len u sy
      let T := V.take B.length
      have b : B=T.map (mapRow f) := (List.prefix_iff_eq_take.mp sub).trans (List.map_take ..).symm
      have comp : mapRow g ∘ mapRow f=mapRow (g ∘ f) := by funext r;simp [mapRow,List.map_map]
      by_cases h : T=V
      · rw [b,h] at mv
        rw [b,h,List.map_map,comp] at sy ⊢
        have fr := mv.ren_comp len F
        have bk : base<+:K := List.prefix_of_prefix_length_le sy.1.starts (List.prefix_append ..)
          u.base.1
        have restricted : Mark H.length (Keep Γ n V L f) E V := ⟨mapped_keep sup.1,sup.2⟩
        by_contra no
        obtain ⟨C,t,rfl,ext,_⟩ := terminal_for closed (fun x=>x) fr bh bk u.base.2 valid clean rank
          restricted sy no (by
            intro Y lt vy cy mark out
            have z := ih _ lt (lt.to_reflTransGen.trans path) Y rfl vy cy
              ⟨fun _ mt _ mx=>(mark.1 _ mt _ mx).1,mark.2⟩
            have z' := z.map (mv.inherit mark.1)
            rw [List.map_map,comp] at z'
            exact z'.get len u u.base.1 out)
        rw [List.map_append,List.map_singleton,←List.append_assoc] at sy no
        rw [←List.append_assoc] at valid clean rank
        have hc := bh.trans (List.prefix_append H C)
        have low := earlier valid clean rank hc (List.prefix_append ..) (by simp)
        rw [List.append_assoc] at low
        have cv := valid.prefix hc (List.prefix_append ..)
        have cc := clean_pre clean (List.prefix_append ..)
        have path' : TransGen (StepR rawStep) (H++C) (H++D) := by
          rcases reflTransGen_iff_eq_or_transGen.mp path with same|edge
          · rw [same]
            exact low
          exact low.trans edge
        have z := ih _ low path'.to_reflTransGen C rfl cv cc
          (sup.sub (List.subset_append_left ..))
        have z' := z.map (mv.pre (by rw [List.map_append];exact List.prefix_append ..))
        rw [List.map_map,comp,←len] at z'
        have sc := closed.pre sy (List.prefix_append ..) (bk.trans (List.prefix_append ..))
        have ctx := u.extend policy z' sc
        have fail : Failure (K++C.map (mapRow (g ∘ f))) (mapRow (g ∘ f) t) :=
          ⟨sc.1,sy,ctx.base.2,no⟩
        have row := rowAt_last valid
        have mr := restricted.1 t (by simp)
        apply stop _ _ _ _ mv len ctx fail path' cv cc sup.1 (sup.1 _ (by simp) _ (src_mem row)) ext
          (sup.2 t (by simp) ext) (fr.src t (mr _ (head_mem row))) (fr.head t)
        intro y my hy
        exact old_names fr restricted.1 _ (List.mem_map_of_mem (by simp : t∈C++[t])) y my (by omega)
      have pre : H++T<+:H++V := (List.prefix_append_right_inj _).mpr (List.take_prefix ..)
      have lt : T.length<V.length := by
        by_contra! ge
        exact h (List.take_of_length_le (by unfold T at ge;rw [List.length_take] at ge;omega))
      have small := earlier valid clean rank (bh.trans (List.prefix_append H T)) pre
        (by simp [lt])
      have z := ih _ small (small.to_reflTransGen.trans path) T rfl (valid.prefix (bh.trans (List.prefix_append ..)) pre)
        (clean_pre clean pre) (sup.sub (fun _ m=>List.mem_of_mem_take m))
      rw [b] at mv sy ⊢
      exact z.2 _ (List.prefix_refl _) g mv K len u sy
  exact aux _ (acc_transGen_iff.mpr a) .refl D rfl v c s


#print axioms Failure.copy
#print axioms action
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

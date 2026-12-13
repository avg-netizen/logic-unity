import LogicUnity.Lanes.AstraA8.HistorySimple
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ} {f g : ℕ→ℕ} {L : ℕ→Prop} {m : ℕ}

theorem Move.ren (a : Move (n+1) g) (e : m+1=g (n+1))
    (b : Ren i n L f) : Ren i m L (g ∘ f) := by
  have z : n≤m := by have : n+1≤g (n+1) := a.mono.id_le (n+1);omega
  have y := b.le
  refine ⟨b.baseLen,by omega,b.small,fun x hx=>by simp [b.fix x hx,a.fix x hx],
    b.high,?_,fun s t lt=>a.mono (b.lt s t lt)⟩
  intro x hx
  rw [Function.comp_apply,b.shift x hx,show x+(n-i)=n+1+(x-i-1) by omega,a.add,←e]
  omega

def Offered (Γ : List ℕ) (i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ x, L x → x≤ i → f x≤2 ∨ f x∈Γ

def Admitted (Γ : List ℕ) (i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ x, L x → x≤ i → f x≤2 ∨ f x∈Γ ∨ (∀ k∈Γ,k<f x)

def Exits (E : ℕ→ℕ→Stamp→Prop) (Γ : List ℕ) (j i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ g, Move (j+1) g → ∀ W r, Real (Γ.map g) W → Failure W r →
    src r≤g (j+1)-1 →
    (∀ y∈r.1, y<g (j+1) → ∃ x, L x ∧ x≤ i ∧ g (f x)=y) →
    (∃ p b σ, E p b σ ∧ src r=g (f p) ∧ hd r=g (f b) ∧ r.1.length=σ.1) → False

def BoundedExits (E : ℕ→ℕ→Stamp→Prop) (Γ : List ℕ) (j i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ g, Move (j+1) g → ∀ W r, Real (Γ.map g) W → Failure W r →
    g (j+1)≤W.length+1 → src r≤g (j+1)-1 →
    (∀ y∈r.1, y<g (j+1) → ∃ x, L x ∧ x≤ i ∧ g (f x)=y) →
    (∃ p b σ, E p b σ ∧ src r=g (f p) ∧ hd r=g (f b) ∧ r.1.length=σ.1) → False

/-- The exact new region of a tested exit. Its preimage is a strict
raw descendant of the original ranked donor. Do not identify the
arbitrary receiver prefix K with the old donor prefix H. -/
def ExitTrace (H D : Pat) (n : ℕ) (f g : ℕ→ℕ) (W : Pat) (r : R) :=
  ∃ K C t, K.length+1=g (n+1) ∧ W=K++C.map (mapRow (g∘f)) ∧
    r=mapRow (g∘f) t ∧ TransGen (StepR rawStep) (H++C) (H++D) ∧
    Valid (H++C) ∧ Clean (H++C)

def TracedExits (E : ℕ→ℕ→Stamp→Prop) (Γ : List ℕ) (j : ℕ)
    (H D : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ g, Move (j+1) g → ∀ W r, Real (Γ.map g) W → Failure W r →
    g (j+1)≤W.length+1 → ExitTrace H D j f g W r → src r≤g (j+1)-1 →
    (∀ y∈r.1, y<g (j+1) → ∃ x, L x ∧ x≤H.length ∧ g (f x)=y) →
    (∃ p b σ, E p b σ ∧ src r=g (f p) ∧ hd r=g (f b) ∧ r.1.length=σ.1) → False

theorem old_names (a : Ren i n L f) (s : OnRows L D) :
    ∀ r∈D.map (mapRow f), ∀ y∈r.1, y≤n → ∃ x, L x ∧ x≤ i ∧ f x=y := by
  intro r m y my le
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  refine ⟨x,s _ mt _ mx,?_,rfl⟩
  by_contra! h
  rw [a.shift x h] at le
  have := a.le
  omega

/-- Turn a ranked source into a block. An external exit is tested with
the actual transformed prefix certified in the reindexed world. -/
theorem action_traced {E : ℕ→ℕ→Stamp→Prop} (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : Mark H.length L E D) (off : Admitted Γ H.length L f)
    (safe : ∀ p b σ, E p b σ → L p → p≤H.length → f p≤2 ∨ f p∈Γ)
    (stop : TracedExits E Γ n H D L f) : Block Γ (n+1) (D.map (mapRow f)) := by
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
      · rw [b,h,List.map_map,comp] at sy ⊢
        have fr := mv.ren len F
        have bk : base<+:K := List.prefix_of_prefix_length_le sy.1.starts (List.prefix_append ..)
          u.base.1
        by_contra no
        obtain ⟨C,t,rfl,ext,_⟩ := terminal fr bh bk u.base.2 valid clean rank
          sup sy no (by
            intro Y lt vy cy mark out
            have z := ih _ lt (lt.to_reflTransGen.trans path) Y rfl vy cy mark
            have z' := z.map mv
            rw [List.map_map,comp] at z'
            exact z'.get len u out)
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
        have z' := z.map mv
        rw [List.map_map,comp,←len] at z'
        have sc := six_closed.pre sy (List.prefix_append ..) (bk.trans (List.prefix_append ..))
        have ctx := u.extend z' sc
        have fail : Failure (K++C.map (mapRow (g ∘ f))) (mapRow (g ∘ f) t) :=
          ⟨sc.1,sy,ctx.base.2,no⟩
        apply stop _ mv _ _ ctx fail
        · simpa only [←len,List.length_append,List.length_map] using
            (show K.length+1≤K.length+C.length+1 by omega)
        · exact ⟨K,C,t,len,rfl,rfl,path',cv,cc⟩
        · have row := rowAt_last valid
          have dt := sup.1 t (by simp)
          rw [fr.src t (dt _ (head_mem row)),←len,Nat.add_sub_cancel]
          exact fr.low (dt _ (src_mem row)) ext
        · intro y my hy
          exact old_names fr sup.1 _ (List.mem_map_of_mem (by simp : t∈C++[t])) y my (by omega)
        exact ⟨_,_,_,sup.2 t (by simp) ext,fr.src t (sup.1 _ (by simp) _ (head_mem (rowAt_last valid))),
          fr.head t,List.length_map _⟩
      have pre : H++T<+:H++V := (List.prefix_append_right_inj _).mpr (List.take_prefix ..)
      have lt : T.length<V.length := by
        by_contra! ge
        exact h (List.take_of_length_le (by unfold T at ge;rw [List.length_take] at ge;omega))
      have small := earlier valid clean rank (bh.trans (List.prefix_append H T)) pre
        (by simp [lt])
      have z := ih _ small (small.to_reflTransGen.trans path) T rfl (valid.prefix (bh.trans (List.prefix_append ..)) pre)
        (clean_pre clean pre) (sup.sub (fun _ m=>List.mem_of_mem_take m))
      rw [b] at sy ⊢
      exact z.2 _ (List.prefix_refl _) g mv K len u sy
  exact aux _ (acc_transGen_iff.mpr a) .refl D rfl v c s

theorem action_bounded {E : ℕ→ℕ→Stamp→Prop} (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : Mark H.length L E D) (off : Admitted Γ H.length L f)
    (safe : ∀ p b σ, E p b σ → L p → p≤H.length → f p≤2 ∨ f p∈Γ)
    (stop : BoundedExits E Γ n H.length L f) : Block Γ (n+1) (D.map (mapRow f)) :=
  action_traced F bh v c a s off safe
    (fun g mv W r u bad bound _ => stop g mv W r u bad bound)

theorem action {E : ℕ→ℕ→Stamp→Prop} (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : Mark H.length L E D) (off : Admitted Γ H.length L f)
    (safe : ∀ p b σ, E p b σ → L p → p≤H.length → f p≤2 ∨ f p∈Γ)
    (stop : Exits E Γ n H.length L f) : Block Γ (n+1) (D.map (mapRow f)) :=
  action_bounded F bh v c a s off safe
    (fun g mv W r u bad _ => stop g mv W r u bad)

#print axioms Move.ren
#print axioms old_names
#print axioms action_traced
#print axioms action_bounded
#print axioms action
end LogicUnity.Lanes.AstraA8.Transform.History

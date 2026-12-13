import LogicUnity.Lanes.AstraA8.HistoryUnboundedAction
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

theorem Failure.simple_child (f : Failure W r) (lo : 3≤p) (eq : src r=p)
    (kind : hd r<3 ∨ hd r=p) (go : StepR rawStep Q (W++[r])) :
    ∃ k, Q=W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) (2^(k+1)) := by
  obtain ⟨k,g⟩ := go
  rcases f.nice with ⟨a,b,rfl⟩|⟨c,a,b,h,rfl⟩|⟨hi,_⟩
  · change 2=p at eq;omega
  · change c=p at eq;subst c
    rw [(node_run h f.tape.1 k).2] at g
    exact ⟨k,(Option.some.inj g).symm⟩
  have fit := bad_fit f.tape.1 f.pre f.start f.fail hi
  have call : Q=(copyOp W r).out (spanRows W r) :=
    step_M (high_case f.tape.1 hi fit)
      (m_run f.tape.1 (clean_pre f.tape.2 (List.prefix_append ..)) hi fit) g
  rw [src,if_neg (by omega)] at eq
  have b := cuts (rowAt_last f.tape.1)
  have l : (W.take (p-1)).length+1=p := by rw [List.length_take];omega
  refine ⟨0,?_⟩
  rw [call,triple_output (c:=0) f.tape.1 hi (by omega),eq,repeatAt,rep_out,Blocks,l]
  rfl

theorem Real.split (u : Real Γ K) (m : p∈Γ) :
    ∃ Δ, Real Δ K ∧ 3≤p ∧ p≤K.length ∧ (∀ x∈Δ,x<p) ∧ Block Δ p (K.drop (p-1)) := by
  induction Γ with
  | nil => simp at m
  | cons j Γ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨a,b,c,d,e⟩ := Worlds.pushed.mp u
      refine ⟨Γ,a,b,c,?_,e⟩
      have all {U : Pat} {L : List ℕ} (v : Real L U) : ∀ x∈L,x≤U.length := by
        induction L with
        | nil => simp
        | cons i L aux =>
          intro x mx
          rcases List.mem_cons.mp mx with rfl|m
          · exact (Worlds.pushed.mp v).2.2.1
          exact aux v.tail _ m
      intro x mx
      have := all d x mx
      rw [List.length_take] at this;omega
    exact ih u.tail m

theorem Real.slide (u : Real Γ K) (low : 3≤p) (old : ∀ x∈Γ,x<p)
    (b : Block Γ p D) (len : K.length+1=p+d) (s : Tape (placed K p d D)) :
    Real Γ (placed K p d D) := by
  have a := b.map (SparseMove.total (Move.shift low d) low)
  have same : Γ.map (sh p d)=Γ := by
    conv_rhs => rw [←List.map_id Γ]
    exact List.map_congr_left (fun _ m=>if_pos (old _ m))
  rw [same,show sh p d p=p+d from if_neg (by omega),←len] at a
  exact u.extend policy a s

theorem Real.many (u : Real Γ (H++D)) (low : 3≤H.length+1)
    (old : ∀ x∈Γ,x<H.length+1) (b : Block Γ (H.length+1) D)
    (pos : 1≤n) (s : Tape (Blocks H D n)) : Real Γ (Blocks H D n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rwa [rep_first]
    | succ n =>
      have eq : Blocks H D (n+1+1)=placed (Blocks H D (n+1)) (H.length+1) (D.length*(n+1)) D :=
        (rep_out (S:=fun _=>True)).symm
      rw [eq] at s ⊢
      have len : (Blocks H D (n+1)).length=H.length+D.length*(n+1) := by
        simp [Blocks,RawTransientClosure.copies_len]
      have x := ih (by omega) (closed.pre s (List.prefix_append ..)
        (List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..) (by change 2≤_;omega)))
      exact x.slide low old b (by omega) s

theorem moving (u : Real Γ W) (m : src q∈Γ) (f : Failure W q) :
    3≤hd q ∧ hd q<src q ∧ ¬Affine (W++[q]) := by
  have ok : ¬(hd q<3 ∨ Affine (W++[q])) := by
    intro kind
    obtain ⟨Δ,t,l,le,old,b⟩ := u.split m
    by_cases low : hd q<3
    · apply f.fail
      refine Acc.intro _ ?_
      intro Q g
      have sy := closed.step f.tape g
      obtain ⟨n,rfl⟩ := f.simple_child l rfl (.inl low) g
      let H := W.take (src q-1)
      let D := W.drop (src q-1)
      have eq : H.length+1=src q := by rw [List.length_take];omega
      have a : Real Δ (H++D) := by unfold H D;rwa [List.take_append_drop]
      have q' := Real.many (n:=2^(n+1)) a (eq.symm ▸ l) (by rw [eq];exact old)
        (by rw [eq];exact b) (by exact Nat.one_le_pow _ _ (by decide))
      unfold Blocks at q'
      rw [eq] at q'
      exact (q' sy).base.2
    have hi := not_lt.mp low
    obtain ⟨l',aff⟩ := (affine_snoc f.tape.1).mp (kind.resolve_left low)
    have fit := bad_fit f.tape.1 f.pre f.start f.fail hi
    have run := affine_M f.tape.1 (clean_stable f.tape.1 f.tape.2) l' aff
    rw [src,if_neg low] at old b le
    apply f.fail
    refine Acc.intro _ ?_
    rintro Q ⟨k,hk⟩
    have sy := closed.step f.tape ⟨k,hk⟩
    rw [step_M (high_case f.tape.1 hi fit) run hk] at sy ⊢
    exact (t.slide l' old (b.pre (List.take_prefix ..)) (by omega) sy).base.2
  push Not at ok
  refine ⟨ok.1,?_,ok.2⟩
  have v := rowAt_last f.tape.1
  have le : hd q≤cutLo q := head_le_cut v.increasing v.step_fits
  rw [src,if_neg (not_lt.mpr ok.1)]
  refine lt_of_le_of_ne le ?_
  intro eq
  exact ok.2 ((affine_snoc f.tape.1).mpr
    ⟨ok.1.trans le,fun _ _ z _=>by change z<hd q ∨ cutLo q≤z;omega⟩)

theorem simple_row (easy : hd q<3 ∨ hd q=src q) (cl : Clear Γ i [q]) :
    Block Γ i [q] := by
  refine ⟨cl,?_⟩
  intro B sub g mv K e u s
  by_cases nil : B=[]
  · rw [nil,List.map_nil,List.append_nil];exact u.base.2
  have eq := sub.eq_of_length_le (List.length_pos_of_ne_nil nil)
  subst B
  rw [List.map_singleton] at s ⊢
  have bk : base<+:K := List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..) u.base.1
  by_contra no
  have b : Failure K (mapRow g q) := ⟨s.1.prefix bk (List.prefix_append ..),s,u.base.2,no⟩
  have v := rowAt_last s.1
  have rs := src_lt v
  rw [v.own,e] at rs
  have lo : 3≤src (mapRow g q) := by
    by_contra! sm
    exact no_base_exit (by omega : src (mapRow g q)≤2) b.bad
  have m : src (mapRow g q)∈Γ.map g := by
    rcases Clear.sparse_map cl mv _ (by simp) _ (src_mem v) with t|t|t|t
    · omega
    · exact t
    · omega
    exact (t.2 rfl).elim
  have h := moving u m b
  have r := mv.ren
  have head : Names Γ i [q] (hd q) := by
    unfold hd
    cases e : q.1 with
    | nil => exact .inl (by decide)
    | cons a T => exact .inr (.inr (.inr ⟨q,by simp,by rw [e];simp⟩))
  rw [r.head _,r.src q head] at h
  rcases easy with y|y
  · rw [mv.fix _ (by omega)] at h;omega
  rw [y] at h;omega

theorem simple_action (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : OnRows L D) (off : Offered Γ H.length L f) (z : Simple H.length D) :
    Block Γ (n+1) (D.map (mapRow f)) := by
  apply action F bh v c a (E:=fun p b _=>b<3 ∨ b=p) ⟨s,z⟩
    (fun x l e=>(off x l e).imp_right Or.inl) (fun p _ _ _=>off p)
  intro g K C t mv len ctx bad _ cv _ support source ext sm se he _
  have l : 3≤src (mapRow (g∘f) t) := by
    by_contra! no
    exact no_base_exit (by omega : src (mapRow (g∘f) t)≤2) bad.bad
  have hp : f (src t)≤2 ∨ f (src t)∈Γ := off _ source ext
  have m : src (mapRow (g∘f) t)∈Γ.map g := by
    rcases hp with lo|paid
    · rw [se,mv.fix _ lo] at l;omega
    exact se.symm ▸ List.mem_map_of_mem paid
  obtain ⟨hi,lt,_⟩ := moving ctx m bad
  rcases sm with lo|eq
  · rw [he,F.fix _ (by omega),mv.fix _ (by omega)] at hi;omega
  rw [he,eq,se] at lt
  exact (Nat.lt_irrefl _ lt)

#print axioms Failure.simple_child
#print axioms Real.split
#print axioms Real.slide
#print axioms Real.many
#print axioms moving
#print axioms simple_row
#print axioms simple_action
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

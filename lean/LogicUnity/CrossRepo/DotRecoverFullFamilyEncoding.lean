import LogicUnity.CrossRepo.DotRecoverFullSkeleton
import LogicUnity.CrossRepo.DotRecoverFullResidualFamily

namespace LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding
open Function DotRecoverFullPriority DotRecoverFullFamily DotRecoverFullSplitData
open DotRecoverFullSkeleton DotRecoverFullResidualFamily

/-- Every support type gets a finite word of constant tags and
fields. Alignment ensures that comparison of distinct types
cannot mix unrelated windows; the words reproduce the global
strict order, not only orders inside each individual type. -/
def Encoded {ι : Type} (S : Family ι) : Prop :=
  ∃ l : ∀ i,List (Token (S.n i)),
    (∀ i j,Aligned (S.w i) (S.w j) (l i) (l j)) ∧
    ∀ i j (a : S.T i) (b : S.T j),
      S.lt ⟨i,a⟩ ⟨j,b⟩ ↔ lexG (values a.val (l i)) (values b.val (l j))

section Step
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (S : Family ι)
noncomputable def tag : ι→ℕ := S.system.tag
def Block (q : ℕ) := {i : ι // tag S i=q}

theorem block_inter {q : ℕ} (i j : Block S q) : S.system.Inter i.val j.val :=
  (S.system.tag_eq_iff S.classify _ _).mp (i.prop.trans j.prop.symm)

/-- A block receives a residual encoding after the first
primary field has been compared. The induction hypothesis ranges
over all finite families of smaller maximal arity. -/
theorem block_encode (N : ℕ) (H : ∀ i,S.n i≤N)
    (IH : ∀ m<N,∀ {J : Type} [Fintype J] [DecidableEq J],
      ∀ F : Family J,(∀ j,F.n j≤m)→Encoded F) (q : ℕ) :
    ∃ l : ∀ i : Block S q,List (Token (S.n i.val)),
      (∀ i j,Aligned (S.w i.val) (S.w j.val) (l i) (l j)) ∧
      ∀ i j (a : S.T i.val) (b : S.T j.val),
        S.lt ⟨i.val,a⟩ ⟨j.val,b⟩ ↔ lexG (values a.val (l i)) (values b.val (l j)) := by
  classical
  by_cases B : Nonempty (Block S q)
  · obtain ⟨i₀⟩:=B
    by_cases Empty : S.priority i₀.val=[]
    · have One (i : Block S q) : i=i₀ := by
        apply Subtype.ext
        by_contra N
        obtain ⟨p,t,q',r,P,Q,_,_⟩:=S.inter_active (block_inter S i i₀) N
        rw [Empty] at Q
        exact (List.cons_ne_nil _ _ Q.symm).elim
      refine ⟨fun _=>[],fun _ _=>.nil,?_⟩
      intro i j a b
      have E : j=i := (One j).trans (One i).symm
      subst j
      have P : S.priority i.val=[] := by rw [One i,Empty]
      have M : a=b := S.singleton P a b
      subst b
      exact ⟨fun L=>S.irrefl _ L,False.elim⟩
    · let J := Block S q
      haveI : Finite J := Finite.of_injective (fun j : J=>j.val) Subtype.val_injective
      letI : Fintype J := Fintype.ofFinite J
      let C : Family J := Family.restrict S Subtype.val Subtype.val_injective
      have Active (i : J) : C.priority i≠[] := by
        change S.priority i.val≠[]
        rcases eq_or_ne i.val i₀.val with E|N
        · rw [E];exact Empty
        · obtain ⟨p,t,q',r,P,Q,_,_⟩:=S.inter_active (block_inter S i i₀) N
          rw [P]
          exact List.cons_ne_nil _ _
      let R : ∀ i : J,Split (C.w i) (C.priority i) :=
        fun i=>make _ _ (C.all i) (C.nodup i) (Active i)
      let k := C.w i₀ (R i₀).head
      have Window (i : J) : C.w i (R i).head=k := by
        rcases eq_or_ne i i₀ with rfl|D
        · rfl
        · have NE : i.val≠i₀.val := fun E=>D (Subtype.ext E)
          obtain ⟨p,t,q',r,P,Q,W,_⟩:=S.inter_active (block_inter S i i₀) NE
          obtain ⟨u,U⟩:=(R i).starts
          obtain ⟨v,V⟩:=(R i₀).starts
          change S.priority i.val=(R i).head::u at U
          change S.priority i₀.val=(R i₀).head::v at V
          have A : (R i).head=p := (List.cons.inj (U.symm.trans P)).1
          have B : (R i₀).head=q' := (List.cons.inj (V.symm.trans Q)).1
          change S.w i.val (R i).head=S.w i₀.val (R i₀).head
          rwa [A,B]
      let D := Family.residual C R k Window
      have M : ∀ i : J,D.n i≤N-1 := by
        intro i
        have A := (R i).smaller
        have B := H i.val
        change (R i).m≤N-1
        change (R i).m<S.n i.val at A
        omega
      have Pos : 0<N := (Nat.zero_le _).trans_lt ((R i₀).smaller.trans_le (H i₀.val))
      obtain ⟨l,Align,Compare⟩:=IH (N-1) (by omega) D M
      let code (i : J) : List (Token (S.n i.val)) :=
        .inr (R i).head::liftWord (R i).back (l i)
      refine ⟨code,?_ ,?_⟩
      · intro i j
        exact .field ((Window i).trans (Window j).symm)
          (aligned_lift (R i).back_window (R j).back_window (Align i j))
      · intro i j a b
        have Primary : (a.val (R i).head<b.val (R j).head→S.lt ⟨i.val,a⟩ ⟨j.val,b⟩) ∧
            (b.val (R j).head<a.val (R i).head→S.lt ⟨j.val,b⟩ ⟨i.val,a⟩) := by
          rcases eq_or_ne i j with rfl|NE
          · obtain ⟨t,T⟩ := (R i).starts
            exact ⟨S.active T a b,S.active T b a⟩
          · obtain ⟨p,t,q',u,P,Q,_,K⟩ := S.inter_active (block_inter S i j) (fun E=>NE (Subtype.ext E))
            obtain ⟨v,V⟩:=(R i).starts
            obtain ⟨z,Z⟩:=(R j).starts
            have A : (R i).head=p := (List.cons.inj (V.symm.trans P)).1
            have B : (R j).head=q' := (List.cons.inj (Z.symm.trans Q)).1
            rw [A,B]
            exact K a b
        rcases lt_trichotomy (a.val (R i).head) (b.val (R j).head) with L|E|G
        · exact ⟨fun _=>Or.inl L,fun _=>Primary.1 L⟩
        · simp only [code,values,List.map_cons,Sum.elim_inr,lexG,E,lt_irrefl,false_or,true_and]
          let r := b.val (R j).head
          obtain ⟨a',A⟩:=(R i).expand_surj r a E
          obtain ⟨b',B⟩:=(R j).expand_surj r b rfl
          have K := (Family.residual_compare C R k Window r a' b').symm.trans (Compare i j a' b')
          have L := lex_lift (a:=a'.val) (b:=b'.val) k r
            (fun p=> (R i).expand_back r a' p |>.trans (by rw [Window i]; rfl))
            (fun p=> (R j).expand_back r b' p |>.trans (by rw [Window j]; rfl)) (Align i j)
          rw [A,B] at K L
          exact K.trans L.symm
        · constructor
          · intro K
            exact (S.asymm K (Primary.2 G)).elim
          · intro K
            change a.val (R i).head<b.val (R j).head ∨
              a.val (R i).head=b.val (R j).head ∧ _ at K
            rcases K with K|⟨K,_⟩
            · exact (G.not_gt K).elim
            · exact (G.ne K.symm).elim
  · let l : ∀ i : Block S q,List (Token (S.n i.val)) := fun i=>False.elim (B ⟨i⟩)
    exact ⟨l,fun i _=>False.elim (B ⟨i⟩),fun i _ _ _=>False.elim (B ⟨i⟩)⟩

/-- One induction step: numeric block tags decide comparisons
between entire classes; the block encoding decides comparisons
within the class. -/
theorem family_step (N : ℕ) (H : ∀ i,S.n i≤N)
    (IH : ∀ m<N,∀ {J : Type} [Fintype J] [DecidableEq J],
      ∀ F : Family J,(∀ j,F.n j≤m)→Encoded F) : Encoded S := by
  classical
  choose l Align Compare using fun q=>block_encode S N H IH q
  let code (i : ι) : List (Token (S.n i)) := .inl (tag S i)::l (tag S i) ⟨i,rfl⟩
  have CodeEq (j : ι) (q : ℕ) (H : tag S j=q) : code j=.inl q::l q ⟨j,H⟩ := by
    subst q; rfl
  refine ⟨code,?_ ,?_⟩
  · intro i j
    by_cases E : tag S i=tag S j
    · have K := Align (tag S i) ⟨i,rfl⟩ ⟨j,E.symm⟩
      rw [CodeEq j (tag S i) E.symm]
      exact .tagSame K
    · exact .tagDiff E
  · intro i j a b
    rcases lt_trichotomy (tag S i) (tag S j) with L|E|G
    · have K := (S.system.tag_lt_iff S.classify _ _).mp L a b
      have R : (tag S i:ℚ)<(tag S j:ℚ) := by exact_mod_cast L
      exact ⟨fun _=>Or.inl R,fun _=>K⟩
    · have K := Compare (tag S i) ⟨i,rfl⟩ ⟨j,E.symm⟩ a b
      rw [CodeEq j (tag S i) E.symm]
      simpa only [code,values,List.map_cons,Sum.elim_inl,lexG,lt_irrefl,false_or,true_and] using K
    · have K := (S.system.tag_lt_iff S.classify _ _).mp G b a
      have R : (tag S j:ℚ)<(tag S i:ℚ) := by exact_mod_cast G
      constructor
      · intro H
        exact (S.asymm H K).elim
      · intro H
        change (tag S i:ℚ)<(tag S j:ℚ) ∨ (tag S i:ℚ)=(tag S j:ℚ) ∧ _ at H
        rcases H with L|⟨E,_⟩
        · exact (R.not_gt L).elim
        · exact (R.ne E.symm).elim
end Step

/-- Main abstract theorem: any finite family of invariant,
priority-ordered tuple types has a finite lexicographic encoding.
No fixed bound on arity or number of types is imposed. -/
theorem encode_family (N : ℕ) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι],∀ S : Family ι,(∀ i,S.n i≤N)→Encoded S := by
  induction N using Nat.strong_induction_on with
  | h N IH =>
    intro ι _ _ S H
    exact family_step S N H (fun m M=>IH m M)

#print axioms block_encode
#print axioms family_step
#print axioms encode_family
end LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding

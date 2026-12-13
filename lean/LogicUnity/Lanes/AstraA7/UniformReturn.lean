import LogicUnity.Lanes.AstraA7.UniformFloor
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


variable {N : ℕ}

def lastRun (V : Pat) (n : ℕ) := V++copies (V.length+1) [pt 3 (V.length+1)] (2^(n+1))

def End (N : ℕ) (U P : Pat) :=
  ∃ V n,Ledger U V ∧ N≤n ∧ Pick P (lastRun V n)

def Returns (N i : ℕ) (D : Pat) :=
  Lower i D ∧ ∀ d (U : Pat),U.length+1=i+d →
    Valid (U++tr (sh i d) D) → Stable (U++tr (sh i d) D) →
    End N U (U++tr (sh i d) D)

theorem End.pre (x : End N V Q) (l : Ledger U V) (e : Pick P Q) : End N U P := by
  obtain ⟨W,n,z,k,a⟩ := x
  exact ⟨W,n,l.trans z,k,e.trans a⟩

theorem long_read (hi : 3< i) (ad : U.length+1=i)
    (v : Valid (U++(D++[pt i j]))) (s : Stable (U++(D++[pt i j]))) (N : ℕ) :
    ∃ n,N≤n ∧ N≤count n ∧ Pick (U++(D++[pt i j])) (U++copies i D (2^(n+1))) ∧
      Valid (U++copies i D (2^(n+1))) ∧ Stable (U++copies i D (2^(n+1))) := by
  let P := U++(D++[pt i j])
  let q (m) := U++copies i D (2^(m+1))
  have e (m) : rawStep P m=some (q m) := by
    unfold P q
    rw [←List.append_assoc] at v ⊢
    erw [(node_run (p:=i) hi.le v m).2,show i-1=U.length by omega,List.take_left,List.drop_left]
  have ca : Raw.case P=.limit := by
    have q := e 1
    cases z : Raw.case P <;> simp [rawStep,z] at q ⊢
  have a := limit_branch e
  obtain ⟨m,k⟩ := select a
  have big : N≤count (m+N) := by
    have := Nat.lt_two_pow_self (n:=m+N+1)
    have := count_eq (m+N)
    omega
  exact ⟨m+N,by omega,big,⟨.single ⟨_,e _⟩,fun z=>k.2
    (RawLimitCofinal.child_mono v s ca (Nat.le_add_right m N) (e m) (e _) z)⟩,a.post v s _⟩

theorem bottom (N) (hi : 3< i) : Returns N i (pair i) := by
  refine ⟨.start,fun d U ad v s=>?_⟩
  have t : tr (sh i d) (pair i)=pair (i+d) := by
    simp [tr,pair,pt,cap,mapRow,sh,hi,show 2< i by omega,show 1< i by omega,
      show 0< i by omega];omega
  rw [t] at v s ⊢
  have r := cap_branch (by omega) ad v s
  obtain ⟨m,e⟩ := select r
  obtain ⟨v',s'⟩ := r.post v s m
  obtain ⟨n,b,_,a,_⟩ := long_read (by omega) ad v' s' N
  exact ⟨U,n,.nil,b,by rw [lastRun,ad];exact e.trans a⟩

def FirstRead (N : ℕ) (U : Pat) (i : ℕ) (P : Pat) :=
  ∃ D n,Lower i D ∧ N≤n ∧ ∃ V m,Ledger (U++copies i D n) V ∧ N≤m ∧ Pick P (lastRun V m)

theorem FirstRead.endAt (x : FirstRead N U i P) (hi : 3< i) (ad : U.length+1=i) : End N U P := by
  obtain ⟨D,n,a,z,V,m,r,l,e⟩ := x
  exact ⟨V,m,(Ledger.copies ad hi a n).trans r,l,e⟩

theorem FirstRead.pre (x : FirstRead N U i Q) (e : Pick P Q) : FirstRead N U i P := by
  obtain ⟨D,n,a,z,V,m,r,l,k⟩ := x
  exact ⟨D,n,a,z,V,m,r,l,e.trans k⟩

def OnLower (N i j : ℕ) (E : Pat) := ∀ U D : Pat,3< i → U.length+1=i → i+D.length=j →
  Returns N i D → Valid (U++(D++E)) → Stable (U++(D++E)) → FirstRead N U i (U++(D++E))

theorem Returns.child (x : Returns N i D)
    (y : Mobile (fun a b F=>Live a b F ∧ OnLower N a b F) i j E)
    (hi : 3< i) (ad : i+D.length=j) : Returns N i (D++E) := by
  have p := x.1.pos
  refine ⟨.add x.1 (by rw [ad];exact y.weak),fun d U l v s=>?_⟩
  rw [tr_add] at v s ⊢
  have a : At i j (sh i d) :=
    ⟨(Move.shift hi d).after (by omega),by simp [sh];omega,by simp [sh,show ¬j< i by omega];omega⟩
  have r := (y.2 _ a).2.2
  rw [show sh i d i=i+d from if_neg (by omega),show sh i d j=j+d from if_neg (by omega)] at r
  apply FirstRead.endAt (r U _ (by omega) l (by rw [tr_len];omega) _ v s) (by omega) l
  refine ⟨x.1.shift hi d,fun k A e u t=>?_⟩
  have f : sh (i+d) k ∘ sh i d=sh i (d+k) := by
    funext a; simp only [Function.comp_apply,sh];split_ifs <;> omega
  rw [tr_comp,f] at u t ⊢
  exact x.2 _ _ (by omega) u t

theorem Returns.many (x : Returns N i D)
    (y : Mobile (fun a b F=>Live a b F ∧ OnLower N a b F) i j E)
    (hi : 3< i) (ad : i+D.length=j) (n) : Returns N i (D++copies j E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.child (slide y hi (by have := x.1.pos;omega) _) hi
      (by rw [List.length_append,copies_len];omega)

theorem onLower (x : Live i j E) (N) : OnLower N i j E := by
  apply x.ind (OnLower N)
  · intro i j U D hi l ad t v s
    obtain ⟨n,_,b,k,v',s'⟩ := long_read hi l v s N
    rw [←count_eq,RawTransientClosure.copies,←List.append_assoc U (copies i D _)] at k v' s'
    obtain ⟨V,m,r,z,a⟩ := t.2 (D.length*count n) _ (by rw [List.length_append,copies_len];omega) v' s'
    exact ⟨D,count n,t.1,b,V,m,r,z,k.trans a⟩
  intro i j E r U D hi l ad t v s
  rw [←List.append_assoc] at v s ⊢
  obtain ⟨q,br,g⟩ := r _ (by rw [List.length_append];omega) v s
  obtain ⟨m,p⟩ := select br
  obtain ⟨v',s'⟩ := br.post v s m
  obtain ⟨F,n,e,y⟩ := g m
  rw [e,RawTransientClosure.copies,←List.append_assoc,List.append_assoc U D (copies j F n)] at v' s' p
  have ij : i<j := by have := t.1.pos;omega
  have w := (slide y hi ij (F.length*n)).get hi (by omega)
  refine FirstRead.pre ?_ p
  rw [List.append_assoc U] at v' s' ⊢
  exact w.2.2 U _ hi l (by rw [List.length_append,copies_len];omega) (t.many y hi ad n) v' s'


theorem firstRead (N m) : FirstRead N (Stages.startTape 1) 5 (first m) := by
  have eq : first m=Stages.startTape 1++(pair 5++initialRows 5 7 (2^(m+1))) := by
    simp [first,head5,Floor.F,pair,cap,pt,nodeRow,List.append_assoc]
  obtain ⟨v,s,_⟩ := first_path m
  rw [eq] at v s ⊢
  exact onLower ((initial_good 5 7 _).get (by decide) (by decide)).2 N _ _
    (by decide) rfl rfl (bottom _ (by decide)) v s

#print axioms End.pre
#print axioms long_read
#print axioms bottom
#print axioms FirstRead.endAt
#print axioms FirstRead.pre
#print axioms Returns.child
#print axioms Returns.many
#print axioms onLower
#print axioms firstRead

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation

import LogicUnity.Lanes.AstraA7.FaceReturn
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
variable {h b i j k p q n m d : ℕ} {w v : Word} {l : L} {U Z D E : Pat}
open Tree
variable {t u x y : Tree}

variable {X Y : Config}

def heads (D : Pat) := (D.filter fun r=>r.1.length==5).map hd

theorem heads_append (D E : Pat) : heads (D++E)=heads D++heads E := by
  simp [heads]

theorem heads_arg (s : Legal w) : heads (arg h b i w)=[] := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    have e : heads (arg h b (i+1) w)=[] :=
      ih (fun _ u=>s _ (List.mem_cons_of_mem _ u))
    have a := s _ (List.mem_cons_self ..)
    cases l with
    | root => exact False.elim a
    | ptr | pair => exact e

theorem heads_chunk (s : Legal w) : heads (chunk h b w)=[h] := by
  rw [chunk,heads_append,heads_arg s];rfl

theorem bounds (a : Level k h b D) :
    ∃ T,heads D=h::T ∧ (∀ x∈T,b≤x) ∧ ((heads D).Pairwise (· < ·) → T.length≤k) := by
  induction a with
  | leaf s => exact ⟨[],heads_chunk s,by simp,by simp⟩
  | @resume k h b D w r s ih =>
    rw [block,heads_append,heads_arg (s.legal r.wide),List.append_nil]
    exact ih
  | @child k h b D E _ _ ih j =>
    obtain ⟨T,e,f,_⟩ := ih
    obtain ⟨S,q,g,u⟩ := j
    rw [heads_append,e,q,List.cons_append]
    refine ⟨_,rfl,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with m|m
      · exact f x m
      rcases List.mem_cons.mp m with rfl|m
      · exact le_rfl
      have := g x m;omega
    intro a
    have p := (List.pairwise_cons.mp a).2
    have small : T=[] := by
      by_contra ne
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil T ne
      have z := (List.pairwise_append.mp p).2.2 x hx b (List.mem_cons_self ..)
      exact (not_lt.mpr (f x hx)) z
    subst T
    have z := u (by rw [q];exact p)
    simpa using z

def keys (n : ℕ) : Word := List.replicate n key

theorem keys_legal (n) : Legal (keys n) := by
  intro l a
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
  simp [key,legal,slot]

theorem keys_succ (n) : keys (n+1)=keys n++[key] := by simp [keys,List.replicate_add]

def chain (h b : ℕ) : ℕ → Pat
  | 0 => chunk h b []
  | n+1 => chunk h b (keys n)++chain b (b+3+n) n

theorem chain_level (h b n) : Level n h b (chain h b n) := by
  induction n generalizing h b with
  | zero => exact .leaf (by simp [Legal])
  | succ n ih =>
    rw [chain]
    apply Level.child (.leaf (keys_legal n))
    rw [clen,←Nat.add_assoc,show (keys n).length=n by simp [keys]]
    exact ih ..

theorem chain_heads (hb : h<b) (n) :
    ∃ T, heads (chain h b n)=h::T ∧ T.length=n ∧ (∀ i∈T,b≤ i) ∧
      (heads (chain h b n)).Pairwise (· < ·) := by
  induction n generalizing h b with
  | zero => exact ⟨[],rfl,rfl,by simp,by change List.Pairwise _ [h];simp⟩
  | succ n ih =>
    obtain ⟨T,e,l,g,p⟩ := ih (show b<b+3+n by omega)
    rw [chain,heads_append,heads_chunk (keys_legal _),e,List.singleton_append]
    refine ⟨_,rfl,by simp [l],?_,List.pairwise_cons.mpr ⟨?_,by rw [←e];exact p⟩⟩
    all_goals
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      have := g i hi;omega

theorem minimum (hb : h<b) (a : Level k h b (chain h b n)) : n≤k := by
  obtain ⟨T,e,_,g⟩ := bounds a
  obtain ⟨S,q,l,_,p⟩ := chain_heads hb n
  rw [e] at q
  have := (List.cons.inj q).2
  exact l ▸ (this ▸ g p : S.length≤k)

theorem climb (f : Fit U h b (keys n)) :
    Calls (U++chain h b n) (showAt U h b (keys n)) ∧
    Valid (U++chain h b n) ∧ Stable (U++chain h b n) ∧
    (Ranked (showAt U h b (keys n)) ↔ Ranked (U++chain h b n)) := by
  induction n generalizing U h b with
  | zero => exact ⟨.refl,f.v,f.s,Iff.rfl⟩
  | succ n ih =>
    rw [keys_succ] at f ⊢
    have a := move_frame (w:=keys n) f
    have g : Fit (push U h b (keys n)) b (top b (keys n)) (keys n) :=
      OK.step (x:=⟨U,h,b,keys n++[key]⟩) f (.apply (w:=keys n) (l:=key) 0
        (by simp [key,legal,slot]))
    obtain ⟨p,v,s,r⟩ := ih g
    have e : U++chain h b (n+1)=push U h b (keys n)++chain b (top b (keys n)) n :=
      by simp [chain,push,showAt,top,keys,List.append_assoc]
    rw [e]
    exact ⟨p.trans (a.call 0).to_reflTransGen,v,s,
      a.iff_rank.trans ((by simp : (∀ _ : ℕ,Ranked (showAt (push U h b (keys n))
        b (top b (keys n)) (keys n))) ↔ _).trans r)⟩

def twoLetters : Word := [key,.ptr 7]

theorem two_letters (f : OK X) (p : twoLetters <+: X.w) :
    (∃ Y, Saved.Route Y X ∧ Y.w=twoLetters) ∧
    (Ranked (code X) ↔ ∀ Y,Saved.Route Y X → Y.w=twoLetters → Ranked (code Y)) := by
  induction next_accessible f with
  | intro X _ ih =>
    have fw : Ranked (code X) → ∀ Y,Saved.Route Y X → Y.w=twoLetters → Ranked (code Y) :=
      fun r _ e _=>(along f e).2 r
    obtain ⟨U,h,b,w⟩ := X
    obtain ⟨v,e⟩ := p
    change _=w at e
    subst w
    rcases RawPairWords.nil_or_snoc v with rfl|⟨v,l,rfl⟩
    · exact ⟨⟨_,.refl,rfl⟩,fw,fun g=>g _ .refl rfl⟩
    let W := twoLetters++v
    have t : Fit U h b (W++[l]) := by unfold W;rw [List.append_assoc];exact f
    have e : twoLetters++(v++[l])=W++[l] := (List.append_assoc ..).symm
    rw [e] at ih fw ⊢
    have d (m) : Next (child U h b W l m) ⟨U,h,b,W++[l]⟩ := .apply m t.endLetter
    have run (m) := ih _ (d m) (OK.step (x:=⟨U,h,b,W++[l]⟩) t (d m)) ((List.prefix_append twoLetters v).trans
      (Saved.keep W l m))
    obtain ⟨Y,r,s⟩ := (run 0).1
    refine ⟨⟨_,.tail r (d 0),s⟩,fw,fun g=>(reflect t).iff_rank.mpr ?_⟩
    exact fun m=>(run m).2.mpr fun Z u=>g _ (.tail u (d m))

theorem many_keys (m) : repeatAt [key] 7 m=keys (2^(m+1)) := by
  suffices ∀ n, blocks 7 [key] n=keys n from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [blocks,ih,keys_succ];rfl

def depth (m : ℕ) := 2^(m+1)

theorem spread (f : Fit U h b twoLetters) (N : ℕ) :
    (∀ m,Calls (U++chain h b (depth m)) (showAt U h b twoLetters) ∧
      Valid (U++chain h b (depth m)) ∧ Stable (U++chain h b (depth m))) ∧
    (Ranked (showAt U h b twoLetters) ↔ ∀ m,N≤m → Ranked (U++chain h b (depth m))) := by
  have g (m) : Fit U h b (keys (depth m)) := by
    have a := OK.step (x:=⟨U,h,b,twoLetters⟩) f
      (.apply (w:=[key]) (l:=.ptr 7) m (.inr le_rfl))
    change Fit U h b (repeatAt [key] 7 m) at a
    rw [many_keys] at a
    exact a
  have step (m) : rawStep (showAt U h b twoLetters) m=some (showAt U h b (keys (depth m))) :=
    by rw [depth,←many_keys];exact repeat_eq (w:=[key]) f le_rfl m
  have br := limit_branch step
  refine ⟨fun m=>⟨(climb (g m)).1.trans (br.call m).to_reflTransGen,
    (climb (g m)).2.1,(climb (g m)).2.2.1⟩,
    fun r m _=>(climb (g m)).2.2.2.mp (br.iff_rank.mp r m),fun r=>?_⟩
  apply br.iff_rank.mpr
  intro m
  have ca : case (showAt U h b twoLetters)=.limit := by
    have z := step 1
    cases e : case (showAt U h b twoLetters) <;> simp [rawStep,e] at z ⊢
  exact RawLimitCofinal.child_mono f.v f.s ca (Nat.le_max_left m N)
    (step m) (step _) ((climb (g _)).2.2.2.mpr (r _ (Nat.le_max_right m N)))

#print axioms heads_append
#print axioms heads_arg
#print axioms heads_chunk
#print axioms bounds
#print axioms keys_legal
#print axioms keys_succ
#print axioms chain_level
#print axioms chain_heads
#print axioms minimum
#print axioms climb
#print axioms two_letters
#print axioms many_keys
#print axioms spread
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest

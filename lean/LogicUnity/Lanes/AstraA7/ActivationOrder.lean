import LogicUnity.Lanes.AstraA7.ActivationNarrow

/-! An order on saved transformations. In particular a key can duplicate
a whole parent carrying a shorter argument. The parent may itself contain
saved stems, or be the result of earlier activations. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}

inductive Plan
  | old (t : Tree)
  | single
  | bank (r : ℕ)
  | full (r n : ℕ)
  | batchR (n : ℕ)
  | child (t u : Plan)
  | save (t u : Plan)
  | localW (t : Plan) (w : Word)
  | script (t : Plan) (w : Word)

open Plan
variable {t u x y : Plan}
def bottom := old (leaf [])
def cells : ℕ → Plan
  | 0 => bottom
  | k+1 => batchR k

def anchor : ℕ → Plan
  | 0 => single
  | r+1 => bank r

def group : ℕ → ℕ → Plan
  | 0 => cells
  | r+1 => full r

def many (op : Plan → Plan → Plan) (t u : Plan) : ℕ → Plan
  | 0 => t
  | k+1 => op (many op t u k) u

inductive Fall : Plan → Plan → Prop
  | tree {x y : Tree} : Less y x → Fall (old y) (old x)
  | localStep {t : Plan} {v w : Word} : Short v w → Fall (localW t v) (localW t w)
  | localDone {t : Plan} {w : Word} : Fall t (localW t w)
  | scriptStep {t : Plan} {v w : Word} : Short v w → Fall (script t v) (script t w)
  | scriptDone {t : Plan} {w : Word} : Fall t (script t w)
  | fire {t : Plan} {v w : Word} : Short v w → Fall (Plan.child (script t v) (script t v)) (script t w)
  | lastKey {t : Plan} {w : Word} : Fall (Plan.child t t) (script t w)
  | release {t : Plan} {w : Word} : Acc Short w → Fall (localW t w) (Plan.child t bottom)
  | children {t x y : Plan} (n : ℕ) : Fall y x → Fall (many Plan.child t y n) (Plan.child t x)
  | stems {t x y : Plan} (n : ℕ) : Fall y x → Fall (many save t y n) (save t x)
  | activate {t : Plan} : Fall (Plan.child t t) (save t single)
  | openOne {t : Plan} {w : Word} : Acc Short w → Fall (script t w) (save t (Plan.child single bottom))
  | jump (n : ℕ) : Fall (save (cells n) (Plan.child single (cells n))) (batchR n)

  | lower {t : Plan} (r : ℕ) :
      Fall (save t (Plan.child (anchor r) t)) (save t (bank r))
  | jumpFull (r n : ℕ) :
      Fall (save (full r n) (Plan.child (bank r) (full r n))) (full r (n+1))
  | popFull (r n : ℕ) : Fall (group r n) (full r 0)

theorem old_acc {a} (r : Acc Less a) : Acc Fall (old a) := by
  induction r with
  | intro a _ ih =>
    refine .intro _ ?_
    intro u g
    cases g with
    | tree d => exact ih _ d

theorem localW_acc (r : Acc Fall t) (s : Acc Short w) : Acc Fall (localW t w) := by
  induction s with
  | intro w _ ih =>
    refine .intro _ ?_
    intro u g
    cases g with
    | localDone => exact r
    | localStep d => exact ih _ d

theorem child_acc (r : Acc Fall t) (s : Acc Fall x) : Acc Fall (Plan.child t x) := by
  induction s generalizing t with
  | intro x _ ih =>
    refine .intro _ ?_
    intro u g
    cases g with
    | release a => exact localW_acc r a
    | children n d =>
      induction n with
      | zero => exact r
      | succ _ j => exact ih _ d j

theorem script_acc (r : Acc Fall t) (s : Acc Short w) : Acc Fall (script t w) := by
  induction s with
  | intro w _ ih =>
    refine .intro _ ?_
    intro u g
    cases g with
    | scriptDone => exact r
    | scriptStep d => exact ih _ d
    | fire d => exact child_acc (ih _ d) (ih _ d)
    | lastKey => exact child_acc r r

/-- A return to a translated root leaves one fewer translated root
on the same face. Children and resumed arguments preserve its base. -/
inductive Based (n : ℕ) : Plan → Prop
  | base : Based n (anchor n)
  | child {t x : Plan} : Based n t → Based n (Plan.child t x)
  | localW {t : Plan} {w : Word} : Based n t → Based n (Plan.localW t w)

theorem Based.mono (a : Based n x) (d : Fall y x) : Based n y := by
  cases a with
  | base => cases n <;> simp only [anchor] at d <;> cases d
  | child z =>
    cases d with
    | release => exact .localW z
    | children k =>
      induction k with
      | zero => exact z
      | succ _ ih => exact .child ih
  | localW z =>
    cases d with
    | localDone => exact z
    | localStep => exact .localW z

theorem anchor_acc (n) : Acc Fall (anchor n) := by
  cases n <;> exact .intro _ fun _ e=>by cases e

theorem save_based (n : ℕ) (r : Acc Fall t) (s : Acc Fall x) (a : Based n x) :
    Acc Fall (save t x) := by
  induction n using Nat.strong_induction_on generalizing t x with
  | h n outer =>
    induction s generalizing t with
    | intro x _ ih =>
      refine .intro _ ?_
      intro u g
      cases g with
      | activate => exact child_acc r r
      | openOne z => exact script_acc r z
      | stems k d =>
        induction k with
        | zero => exact r
        | succ _ j => exact ih _ d j (a.mono d)
      | lower k =>
        have lt : k<n := by
          generalize eq : bank k=z at a
          cases a <;> cases n <;> simp [anchor] at eq
          omega
        exact outer k lt r (child_acc (anchor_acc k) r) (.child .base)

theorem save_acc (r : Acc Fall t) (s : Acc Fall x) : Acc Fall (save t x) := by
  induction s generalizing t with
  | intro x _ ih =>
    refine .intro _ ?_
    intro u g
    cases g with
    | activate => exact child_acc r r
    | openOne a => exact script_acc r a
    | lower k => exact save_based k r (child_acc (anchor_acc k) r) (.child .base)
    | stems n d =>
      induction n with
      | zero => exact r
      | succ _ j => exact ih _ d j

theorem single_acc : Acc Fall single := .intro _ fun _ e=>by cases e

theorem cells_acc (n : ℕ) : Acc Fall (cells n) := by
  induction n with
  | zero => exact old_acc (leaf_acc (Saved.accessible (by simp [Legal])))
  | succ n ih =>
    rw [cells]
    refine .intro _ ?_
    intro u g
    cases g
    exact save_acc ih (child_acc single_acc ih)

theorem group_acc (r n) : Acc Fall (group r n) := by
  induction r generalizing n with
  | zero => exact cells_acc n
  | succ r outer =>
    rw [group]
    induction n with
    | zero =>
      refine .intro _ ?_
      intro y d
      cases d
      exact outer _
    | succ n ih =>
      refine .intro _ ?_
      intro y d
      cases d
      exact save_acc ih (child_acc (anchor_acc (r+1)) ih)

theorem script_word_acc (s : Legal w) (d) : Acc Short (word d w) := by
  have g : RawPairWords.Good (pad++word d w) := by
    apply RawPairWords.good_append.mpr
    refine ⟨by simp [RawPairWords.Good,pad,RawPairWords.GoodL],RawPairWords.good_append.mpr
      ⟨?_,s.good⟩⟩
    intro l a
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
    trivial
  suffices ∀ u, Acc RawPairWords.StepR u → ∀ v, pad++v <+: u → Acc Short v from
    this _ (RawPairWords.good_accessible _ g) _ (by simp)
  intro u a
  induction a with
  | intro u _ ih =>
    rintro v ⟨z,rfl⟩
    rcases RawPairWords.nil_or_snoc z with rfl|⟨z,l,rfl⟩
    · rw [List.append_nil] at ih
      exact .intro _ fun _ ⟨_,e,p⟩=>ih _ e _ p
    obtain ⟨T,e⟩ := RawPairWords.step_extends (pad++v++z) l
    exact ih _ ⟨0,by rw [←List.append_assoc];exact e⟩ v ⟨z++T,by simp⟩

def header (h b n : ℕ) := pt h b :: batch h b [.root] (n+1)

def roots (r : ℕ) : Word := List.replicate r .root
def fullBlock (h b r n : ℕ) := pt h b :: batch h b (roots (r+1)) (n+1)
def panel (h b c r : ℕ) := cell h b c (roots r)

@[simp] theorem panel_length (h b c r) : (panel h b c r).length=r+1 := by
  simp [panel,cell,roots]

theorem roots_succ (r) : roots (r+1)=roots r++[.root] := by simp [roots,List.replicate_add]

/-- The third address is the cut. Equality with b indicates a full
frame, and a strict inequality indicates a stem at the given cut. -/
inductive Shape : Plan → ℕ → ℕ → ℕ → Pat → Prop
  | old {a : Tree} {h b : ℕ} {D : Pat} : Has a h b D → Shape (.old a) h b b D
  | roots {h b n : ℕ} : Shape (.batchR n) h b b (header h b (n+1))
  | full {h b r n : ℕ} : Shape (.full r n) h b b (fullBlock h b (r+1) n)
  | bank {h b c r : ℕ} : b<c → 8≤c → Shape (.bank r) h b c (panel h b c (r+1))
  | short {t : Plan} {h b c : ℕ} {D : Pat} {w : Word} :
      Shape t h b c D → D.length=2 → 8≤c → Near 1 w → w≠[] →
      Shape (.localW t (word 5 w)) h b c (narrow 1 c D w)
  | face {h b c : ℕ} : b<c → Shape single h b c [Frames.face h b c]
  | child {t u : Plan} {h b c : ℕ} {D E : Pat} :
      Shape t h b c D → Shape u c (c+D.length) (c+D.length) E →
      Shape (.child t u) h b c (D++E)
  | save {t u : Plan} {h b : ℕ} {D E : Pat} :
      Shape t h b b D → Shape u h b (b+D.length) E →
      Shape (.save t u) h b b (D++E)
  | localW {t : Plan} {h b c : ℕ} {D : Pat} {w : Word} :
      Shape t h b c D → 3≤D.length → Local D.length w → w≠[] →
      Shape (.localW t (word D.length w)) h b c (block c D w)
  | script {t : Plan} {h b : ℕ} {D : Pat} {w : Word} :
      Shape t h b b D → keysAt D.length w → w≠[] →
      Shape (.script t (word D.length w)) h b b (mix h b D w)

theorem Shape.acc (a : Shape t h b c D) : Acc Fall t := by
  induction a with
  | old r => exact old_acc r.acc
  | @roots h b n => exact cells_acc (n+1)
  | @full h b r n => exact group_acc (r+1) n
  | @bank h b c r => exact anchor_acc (r+1)
  | short _ _ _ s _ i => exact localW_acc i (script_word_acc s.legal 5)
  | face => exact single_acc
  | child _ _ i j => exact child_acc i j
  | save _ _ i j => exact save_acc i j
  | localW _ z s _ i => exact localW_acc i (local_acc s z)
  | script _ s _ i => exact script_acc i (script_word_acc s.1 _)

theorem Shape.size (a : Shape t h b c D) :
    b≤c ∧ (3≤D.length ∨ (b<c ∧ ((t=single ∧ D=[Frames.face h b c]) ∨ (D.length=2 ∧ 8≤c)))) := by
  induction a with
  | old r => exact ⟨le_rfl,.inl r.wide⟩
  | roots => exact ⟨le_rfl,.inl (by simp [header])⟩
  | full => exact ⟨le_rfl,.inl (by simp [fullBlock,Activation.roots,Nat.mul_succ];omega)⟩
  | @bank h b c r lt hc =>
    refine ⟨lt.le,?_⟩
    cases r with
    | zero => exact .inr ⟨lt,.inr ⟨by simp,hc⟩⟩
    | succ => exact .inl (by simp)
  | short _ l _ _ ne i =>
    have := List.length_pos_of_ne_nil ne
    exact ⟨i.1,.inl (by rw [narrow,List.length_append,length];omega)⟩
  | face lt => exact ⟨lt.le,.inr ⟨lt,.inl ⟨rfl,rfl⟩⟩⟩
  | child _ _ i j => exact ⟨i.1,.inl (by rw [List.length_append];rcases j.2 with r|r;omega;have := r.1;omega)⟩
  | save _ _ i _ => exact ⟨le_rfl,.inl (by rw [List.length_append];rcases i.2 with r|r;omega;have := r.1;omega)⟩
  | localW _ z _ _ i => exact ⟨i.1,.inl (by rw [block_length];omega)⟩
  | script _ _ _ i => exact ⟨le_rfl,.inl (by rw [mix_length];rcases i.2 with r|r;omega;have := r.1;omega)⟩

theorem Shape.wide (a : Shape t h b b D) : 3≤D.length :=
  a.size.2.resolve_right fun r=>lt_irrefl _ r.1

theorem Shape.pos (a : Shape t h b c D) : 0<D.length := by
  rcases a.size.2 with z|⟨_,⟨_,rfl⟩|⟨l,_⟩⟩
  · omega
  · simp
  omega

theorem of_stem {r} (a : Stem r h b c D) (bc : b<c) : ∃ t,Shape t h b c D := by
  induction a with
  | base => exact ⟨_,.face bc⟩
  | child _ g i => exact ⟨_,.child (i bc).choose_spec (.old g)⟩
  | arg _ z s n i => exact ⟨_,.localW (i bc).choose_spec z s n⟩

theorem of_header (h b n : ℕ) : Shape (cells n) h b b (header h b n) := by
  cases n with
  | zero => exact .old (.base (by simp [Legal]))
  | succ => exact .roots

theorem of_group (h b r n : ℕ) : Shape (group r n) h b b (fullBlock h b r n) := by
  cases r with
  | zero => exact of_header h b n
  | succ => exact .full

theorem of_panel (h r : ℕ) (bc : b<c) (hc : 8≤c) :
    Shape (anchor r) h b c (panel h b c r) := by
  cases r with
  | zero => exact .face bc
  | succ => exact .bank bc hc

#print axioms old_acc
#print axioms localW_acc
#print axioms child_acc
#print axioms script_acc
#print axioms Based.mono
#print axioms anchor_acc
#print axioms save_based
#print axioms save_acc
#print axioms single_acc
#print axioms cells_acc
#print axioms group_acc
#print axioms script_word_acc
#print axioms panel_length
#print axioms roots_succ
#print axioms Shape.acc
#print axioms Shape.size
#print axioms Shape.wide
#print axioms Shape.pos
#print axioms of_stem
#print axioms of_header
#print axioms of_group
#print axioms of_panel
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation

import LogicUnity.CrossRepo.ReflectionForestEmbedding
import LogicUnity.CrossRepo.ReflectionTwoScaleCoverings
import LogicUnity.CrossRepo.ReflectionTwoScaleInitial

/-! The two-level Higman relation gives exact embeddings of the
actual allocated signed forests. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestWQO
open TwoScaleAllocator TwoScaleInitial ForestFootprint ForestEmbedding
open TwoScaleCoverings (Token)

def plain (n : ℕ) : Shape := ⟨n,[]⟩

def simple (n : ℕ) : Shape := if n=0 then plain 1 else bracket (plain n)

def word : List ℕ → Shape
  | [] => emptyShape
  | a::as => append (simple a) (word as)

def token : Token → Shape
  | .free => plain 1
  | .active body => bracket (word body)

def topWord : List Token → Shape
  | [] => emptyShape
  | a::as => append (token a) (topWord as)

theorem bounded_append {A B : Shape} (a : Bounded A) (b : Bounded B) :
    Bounded (append A B) := by
  intro p pm
  rcases List.mem_append.mp pm with left|right
  · exact ⟨(a p left).1,(a p left).2.trans_le (Nat.le_add_right _ _)⟩
  · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp right
    exact ⟨Nat.add_lt_add_left (b q qm).1 _,Nat.add_lt_add_left (b q qm).2 _⟩

theorem bounded_bracket {A : Shape} (a : Bounded A) : Bounded (bracket A) := by
  intro p pm
  rcases List.mem_cons.mp pm with rfl|inside
  · simp [bracket]
  · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp inside
    obtain ⟨first,last⟩ := a q qm
    simp only [shift,bracket]
    omega

theorem bounded_plain (n : ℕ) : Bounded (plain n) := by intro p pm; cases pm

theorem bounded_simple (n : ℕ) : Bounded (simple n) := by
  rw [simple]
  split
  · exact bounded_plain _
  · exact bounded_bracket (bounded_plain _)

theorem bounded_word (xs : List ℕ) : Bounded (word xs) := by
  induction xs with
  | nil => intro p pm; cases pm
  | cons a as ih => exact bounded_append (bounded_simple a) ih

theorem bounded_token (a : Token) : Bounded (token a) := by
  cases a with
  | free => exact bounded_plain _
  | active xs => exact bounded_bracket (bounded_word xs)

theorem bounded_top (xs : List Token) : Bounded (topWord xs) := by
  induction xs with
  | nil => intro p pm; cases pm
  | cons a as ih => exact bounded_append (bounded_token a) ih

def plain_embed {n m : ℕ} (le : n ≤ m) : Embed (plain n) (plain m) :=
  ⟨id,fun _ h => h.trans_le le,fun _ _ h _ => h,fun _ _ _ _ => Iff.rfl⟩

theorem simple_embed {a b : ℕ} (order : FirstWaveCoverings.TokenLE a b) :
    Nonempty (Embed (simple a) (simple b)) := by
  by_cases h : a=0
  · have j := order.1.mp h
    simp [simple,h,j]
    exact ⟨ForestEmbedding.refl _⟩
  · have j : b≠0 := fun e => h (order.1.mpr e)
    simpa [simple,h,j] using
      (show Nonempty (Embed (bracket (plain a)) (bracket (plain b))) from
        ⟨wrap (bounded_plain _) (bounded_plain _) (plain_embed order.2)⟩)

theorem word_embed {a b : List ℕ} (order : FirstWaveCoverings.Covers a b) :
    Nonempty (Embed (word a) (word b)) := by
  induction order with
  | nil => exact ⟨empty _⟩
  | @cons x y xs ys one _ ih =>
    obtain ⟨f⟩ := simple_embed one
    obtain ⟨g⟩ := ih
    exact ⟨join (bounded_simple x) (bounded_simple y) f g⟩
  | @cons_right y xs ys _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨trans f (skipLeft (bounded_simple y))⟩

theorem token_embed {a b : Token} (order : TwoScaleCoverings.TokenLE a b) :
    Nonempty (Embed (token a) (token b)) := by
  cases a <;> cases b
  · exact ⟨ForestEmbedding.refl _⟩
  · cases order
  · cases order
  · obtain ⟨f⟩ := word_embed order
    exact ⟨wrap (bounded_word _) (bounded_word _) f⟩

theorem top_embed {a b : List Token} (order : TwoScaleCoverings.Covers a b) :
    Nonempty (Embed (topWord a) (topWord b)) := by
  induction order with
  | nil => exact ⟨empty _⟩
  | @cons x y xs ys one _ ih =>
    obtain ⟨f⟩ := token_embed one
    obtain ⟨g⟩ := ih
    exact ⟨join (bounded_token x) (bounded_token y) f g⟩
  | @cons_right y xs ys _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨trans f (skipLeft (bounded_token y))⟩

def flatCode : Flat → ℕ
  | .free => 0
  | .pair n => n+1

def blockCode : Block → Token
  | .flat .free => .free
  | .flat (.pair n) => .active (List.replicate (n+1) 0)
  | .long body => .active (body.map flatCode)

theorem simple_code (x : Flat) : simple (flatCode x)=flatToken x := by
  cases x with
  | free => rfl
  | pair n => simp [simple,flatCode,flatToken,plain]

theorem word_code (xs : List Flat) : word (xs.map flatCode)=flatShape xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,word,flatShape,ih,simple_code]

theorem free_word (n : ℕ) : word (List.replicate n 0)=plain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,word,ih]
    simp [append,plain,simple,Nat.add_comm]

theorem block_code (a : Block) : token (blockCode a)=blockShape a := by
  cases a with
  | flat a =>
    cases a with
    | free => rfl
    | pair n => simp only [blockCode,token,blockShape,flatToken,free_word,plain]
  | long body => simp only [blockCode,token,blockShape,word_code]

theorem top_code (plan : List Block) : topWord (plan.map blockCode)=shape plan := by
  induction plan with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,topWord,shape,ih,block_code]

def ForestCovers (p q : List Block) : Prop :=
  TwoScaleCoverings.Covers (p.map blockCode) (q.map blockCode)

theorem forests_wqo : WellQuasiOrdered ForestCovers :=
  fun a => TwoScaleCoverings.two_scale_wqo (fun n => (a n).map blockCode)

theorem forests_embed {p q : List Block} (h : ForestCovers p q) :
    Nonempty (Embed (shape p) (shape q)) := by
  simpa only [top_code] using top_embed h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestWQO

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestWQO.forests_wqo
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestWQO.forests_embed

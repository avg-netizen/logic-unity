import LogicUnity.CrossRepo.RoadCrossRootLog

/-!
# Searching a finite list of translated moves for a starting block
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}

def earlier (i : ℕ) (V W : Pat) (r : Line) : Trial Bool :=
  if i=r.idx then
    if V=r.left then lessTrial W r.right else lessTrial V r.left
  else ret (decide (i<r.idx))

theorem earlier_exact (h : Block E r₀) (v : Here E V a) (w : Here E W b)
    (l : Logged E T F entry a' b' y) (i : ℕ) :
    ∃ d, Hits (earlier i V W entry) d ∧ (d=true ↔ Higher i a b entry.idx a' b') := by
  unfold earlier Higher
  by_cases e : i=entry.idx
  · subst i
    rw [if_pos rfl]
    rcases lt_trichotomy a a' with k|rfl|k
    · have ne : V≠entry.left := by rintro rfl;exact k.ne (hasRankRaw_unique v.block.rank l.left.block.rank)
      rw [if_neg ne]
      exact ⟨_,less_yes h v l.left k,by simp [k]⟩
    · rw [if_pos (v.same h l.left)]
      rcases lt_or_ge b b' with k|k
      · exact ⟨_,less_yes h w l.right k,by simp [k]⟩
      exact ⟨_,less_no h w l.right k,by simp [k.not_gt]⟩
    have ne : V≠entry.left := by rintro rfl;exact k.ne (hasRankRaw_unique l.left.block.rank v.block.rank)
    rw [if_neg ne]
    exact ⟨_,less_no h v l.left k.le,by simp [k.not_gt,k.ne']⟩
  rw [if_neg e]
  exact ⟨_,ret_hits _,by simp [e]⟩

def dominates (E : Pat) (T : ℕ → Pat) (F : O → O) (i : ℕ) (a b z : O) (log : List Line) :=
  ∀ r∈log, ∀ u v y, Logged E T F r u v y → Higher i a b r.idx u v → y≤z

def beforeMove (E : Pat) (T : ℕ → Pat) (F : O → O) (log : List Line) (y : O) :=
  ∀ r∈log, ∃ u v z, Logged E T F r u v z ∧ z<y

def chooseBase (i : ℕ) (V W : Pat) : List Line → Trial Pat
  | [] => ret factorRows
  | r::rs => (chooseBase i V W rs).thenDo fun X=>
    (earlier i V W r).thenDo fun d=>
      if d then (lessTrial X r.body).thenDo fun e=>ret (if e then r.body else X)
      else ret X

theorem dominates.extend (l : dominates E T F i a b z log₁)
    (u : Logged E T F entry a' b' y') (m : z≤y)
    (k : Higher i a b entry.idx a' b' → y'≤y) : dominates E T F i a b y (entry::log₁) := by
  intro r t p q c d e
  rcases List.mem_cons.mp t with rfl|t
  · obtain ⟨rfl,rfl,rfl⟩ := d.unique u
    exact k e
  exact (l r t _ _ _ d e).trans m

theorem choose_spec (h : Block E r₀) (g : Jumps T F) (v : Here E V a) (w : Here E W b)
    (root : Spare E (largeRows (lifted T i)) factorRows coreBound)
    (seed : coreBound≤a) (lt : a<y) (u : beforeMove E T F log₁ y) :
    ∃ U z, Hits (chooseBase i V W log₁) U ∧ Origin E (lifted T i) (stage F i) U V W z a b ∧
      coreBound≤z ∧ z<y ∧ dominates E T F i a b z log₁ := by
  induction log₁ with
  | nil =>
    exact ⟨_,_,ret_hits _,from_axis h (support g i) v w root
      (fun r=>(seed.not_gt r).elim),le_rfl,seed.trans_lt lt,by simp [dominates]⟩
  | cons r rs ih =>
    obtain ⟨U,z,k,p,s,j,m⟩ := ih (fun e t=>u _ (List.mem_cons_of_mem _ t))
    obtain ⟨l,q,t,f,b₀⟩ := u r List.mem_cons_self
    obtain ⟨d,w₁,o⟩ := earlier_exact h v w f i
    rw [chooseBase]
    cases d with
    | false =>
      refine ⟨U,z,k.next (w₁.next (ret_hits _)),p,s,j,m.extend f le_rfl ?_⟩
      intro a;cases o.mpr a
    | true =>
      rcases lt_or_ge z t with n|n
      · refine ⟨_,_,k.next (w₁.next ?_),f.origin g h v w (o.mp rfl),s.trans n.le,b₀,
          m.extend f n.le (fun _=>le_rfl)⟩
        exact (less_yes h p.here (f.here g) n).next (ret_hits _)
      refine ⟨U,z,k.next (w₁.next ?_),p,s,j,m.extend f le_rfl (fun _=>n)⟩
      exact (less_no h p.here (f.here g) n).next (ret_hits _)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.earlier_exact
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.dominates.extend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.choose_spec

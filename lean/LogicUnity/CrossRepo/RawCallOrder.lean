import LogicUnity.CrossRepo.OmegaLinedSeeds
import LogicUnity.CrossRepo.RawMacroRank
import Mathlib.Logic.Encodable.Basic

/-! A single executable Kleene–Brouwer presentation of the
literal raw call trees. Accessibility of the original calls
is the semantic hypothesis, not part of the comparison. -/
namespace LogicUnity.CrossRepo.RawCallOrder

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.OmegaLinedSeeds

inductive KB : List ℕ → List ℕ → Prop
  | beforeRoot (i : ℕ) (xs : List ℕ) : KB (i::xs) []
  | earlier {i j : ℕ} {xs ys : List ℕ} : i < j → KB (i::xs) (j::ys)
  | same {i : ℕ} {xs ys : List ℕ} : KB xs ys → KB (i::xs) (i::ys)

def kbCompare : List ℕ → List ℕ → Ordering
  | [],[] => .eq
  | [],_::_ => .gt
  | _::_,[] => .lt
  | i::xs,j::ys => if i < j then .lt else if j < i then .gt else kbCompare xs ys

theorem kb_decision : ∀ s t : List ℕ,kbCompare s t=.lt ↔ KB s t
  | [],[] => by constructor <;> intro h <;> cases h
  | [],_::_ => by constructor <;> intro h <;> cases h
  | i::s,[] => ⟨fun _=>.beforeRoot i s,fun _=>rfl⟩
  | i::s,j::t => by
    unfold kbCompare
    by_cases h : i < j
    · rw [if_pos h]
      exact ⟨fun _=>.earlier h,fun _=>rfl⟩
    · rw [if_neg h]
      by_cases g : j < i
      · rw [if_pos g]
        constructor
        · intro e; cases e
        · intro e
          cases e with
          | earlier bad => omega
          | same _ => omega
      · have eq : i=j := by omega
        subst j
        rw [if_neg (Nat.lt_irrefl _),kb_decision]
        constructor
        · exact KB.same
        · intro e
          cases e with
          | earlier bad => omega
          | same h' => exact h'

def walk {S : Type*} (step : S → ℕ → Option S) : S → List ℕ → Option S
  | p,[] => some p
  | p,i::is => (step p i).bind (fun q=>walk step q is)

def Live {S : Type*} (step : S → ℕ → Option S) (p : S) (xs : List ℕ) : Prop :=
  (walk step p xs).isSome

theorem live_cons {S : Type*} {step : S → ℕ → Option S} {p q : S}
    {i : ℕ} {xs : List ℕ} (e : step p i=some q) :
    Live step p (i::xs) ↔ Live step q xs := by
  unfold Live
  rw [walk,e,Option.bind_some]

def KBR {S : Type*} (step : S → ℕ → Option S) (p : S) (s t : List ℕ) : Prop :=
  KB s t ∧ Live step p s

def StepR {S : Type*} (step : S → ℕ → Option S) (q p : S) : Prop :=
  ∃ i,step p i=some q

private theorem lift_branch {S : Type*} {step : S → ℕ → Option S} {p q : S} {i : ℕ}
    (ec : step p i=some q)
    (earlier : ∀ j < i,∀ xs,Live step p (j::xs) → Acc (KBR step p) (j::xs))
    {xs : List ℕ} (h : Acc (KBR step q) xs) : Acc (KBR step p) (i::xs) := by
  induction h with
  | intro xs _ ih =>
    refine .intro _ ?_
    intro ys e
    obtain ⟨rel,ok⟩ := e
    cases rel with
    | earlier le => exact earlier _ le _ ok
    | same rel => exact ih _ ⟨rel,(live_cons ec).mp ok⟩

theorem kb_accessible {S : Type*} {step : S → ℕ → Option S} {p : S}
    (h : Acc (StepR step) p) (xs : List ℕ) (live : Live step p xs) :
    Acc (KBR step p) xs := by
  induction h generalizing xs with
  | intro p _ ih =>
    have all : ∀ i xs,Live step p (i::xs) → Acc (KBR step p) (i::xs) := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i earlier =>
        intro ys hl
        cases e : step p i with
        | none => simp [Live,walk,e] at hl
        | some q => exact lift_branch e earlier (ih q ⟨i,e⟩ _ ((live_cons e).mp hl))
    cases xs with
    | cons i xs => exact all i xs live
    | nil =>
      refine .intro _ ?_
      intro ys e
      obtain ⟨rel,hl⟩ := e
      cases rel with
      | beforeRoot i ys => exact all i ys hl

private theorem subtype_acc {α : Type*} {R : α → α → Prop} {P : α → Prop}
    {x : α} (h : Acc (fun y z=>R y z ∧ P y) x) (hp : P x) :
    Acc (fun y z : Subtype P=>R y.1 z.1) ⟨x,hp⟩ := by
  induction h with
  | intro x _ ih =>
    refine .intro _ ?_
    rintro ⟨y,hy⟩ h
    exact ih y ⟨h,hy⟩ hy

theorem kb_wellFounded {S : Type*} {step : S → ℕ → Option S} {p : S}
    (h : Acc (StepR step) p) :
    WellFounded (fun a b : {s : List ℕ // Live step p s}=>KB a.1 b.1) :=
  ⟨fun s=>subtype_acc (kb_accessible h s.1 s.2) s.2⟩

/-- Only positive E indices are used; an index zero on a
unary clause is the sole edge of that clause. -/
def rawStep (p : Pat) (j : ℕ) : Option Pat :=
  match case p with
  | .zero => none
  | .del => if j=0 then some p.dropLast else none
  | .successor => if j=0 then some p.dropLast else none
  | .M => if j=0 then M p else none
  | .limit => E p (j+1)

theorem raw_calls_accessible {p : Pat} {a : Ordinal.{0}} (h : HasRankRaw p a) :
    Acc (StepR rawStep) p := by
  induction h with
  | @zero p h =>
    refine .intro p ?_
    rintro q ⟨j,e⟩
    simp [rawStep,h] at e
  | @del p a h r ih =>
    refine .intro p ?_
    rintro q ⟨j,e⟩
    by_cases j0 : j=0
    · have eq : p.dropLast=q := by simpa [rawStep,h,j0] using e
      exact eq ▸ ih
    · simp [rawStep,h,j0] at e
  | @succ p a h r ih =>
    refine .intro p ?_
    rintro q ⟨j,e⟩
    by_cases j0 : j=0
    · have eq : p.dropLast=q := by simpa [rawStep,h,j0] using e
      exact eq ▸ ih
    · simp [rawStep,h,j0] at e
  | @trans p q a h hm r ih =>
    refine .intro p ?_
    rintro t ⟨j,e⟩
    by_cases j0 : j=0
    · have eq : q=t := by simpa [rawStep,h,j0,hm] using e
      exact eq ▸ ih
    · simp [rawStep,h,j0] at e
  | @lim p f c h child ranks ih =>
    refine .intro p ?_
    rintro t ⟨j,e⟩
    have hm : E p (j+1)=some t := by simpa [rawStep,h] using e
    have eq := Option.some.inj ((child j).symm.trans hm)
    exact eq ▸ ih j

def rootStep {S : Type*} (step : S → ℕ → Option S) (start : ℕ → Option S) :
    Option S → ℕ → Option (Option S)
  | none,i => (start i).map some
  | some p,i => (step p i).map some

private theorem root_lift {S : Type*} {step : S → ℕ → Option S} {start : ℕ → Option S}
    {p : S} (h : Acc (StepR step) p) : Acc (StepR (rootStep step start)) (some p) := by
  induction h with
  | intro p _ ih =>
    refine .intro _ ?_
    rintro q ⟨i,eq⟩
    obtain ⟨q0,hq,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ih q0 ⟨i,hq⟩

theorem root_acc {S : Type*} {step : S → ℕ → Option S} {start : ℕ → Option S}
    (all : ∀ i p,start i=some p → Acc (StepR step) p) :
    Acc (StepR (rootStep step start)) none := by
  refine .intro _ ?_
  rintro q ⟨i,e⟩
  obtain ⟨q0,hq,rfl⟩ := Option.map_eq_some_iff.mp e
  exact root_lift (all i q0 hq)

def startPattern (i : ℕ) : Option Pat :=
  (Encodable.decode (α:=Pat) i).filter (fun p=>patternSyntax p)

def universalStep := rootStep rawStep startPattern

def universalLive (xs : List ℕ) : Bool :=
  (walk universalStep none xs).isSome

theorem universal_wellFounded
    (rank : ∀ p,patternSyntax p=true → ∃ a,HasRankRaw p a) :
    WellFounded (fun a b : {s : List ℕ // universalLive s=true}=>KB a.1 b.1) := by
  apply kb_wellFounded (p:=none) (step:=universalStep)
  apply root_acc
  intro i p h
  have valid : patternSyntax p=true := (Option.filter_eq_some_iff.mp h).2
  obtain ⟨a,ha⟩ := rank p valid
  exact raw_calls_accessible ha

theorem kb_trichotomy : ∀ xs ys : List ℕ,KB xs ys ∨ xs=ys ∨ KB ys xs
  | [],[] => Or.inr (Or.inl rfl)
  | [],i::ys => Or.inr (Or.inr (.beforeRoot i ys))
  | i::xs,[] => Or.inl (.beforeRoot i xs)
  | i::xs,j::ys => by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact Or.inl (.earlier lt)
    · rcases kb_trichotomy xs ys with ht|rfl|ht
      · exact Or.inl (.same ht)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.same ht))
    · exact Or.inr (Or.inr (.earlier gt))

theorem kb_extension (s : List ℕ) (i : ℕ) : KB (s++[i]) s := by
  induction s with
  | nil => exact .beforeRoot _ _
  | cons _ _ ih => exact .same ih

abbrev Address := {s : List ℕ // universalLive s=true}
abbrev AddressLT (a b : Address) : Prop := KB a.1 b.1

theorem universal_isWellOrder
    (rank : ∀ p,patternSyntax p=true → ∃ a,HasRankRaw p a) : IsWellOrder Address AddressLT := by
  refine { wf := universal_wellFounded rank, trichotomous := ?_ }
  intro x y hxy hyx
  rcases kb_trichotomy x.1 y.1 with h|h|h
  · exact (hxy h).elim
  · exact Subtype.ext h
  · exact (hyx h).elim

theorem walk_append {S : Type*} (step : S → ℕ → Option S) (p : S) (s t : List ℕ) :
    walk step p (s++t)=(walk step p s).bind (fun q=>walk step q t) := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
    cases e : step p i with
    | none => simp [walk,e]
    | some q => simp [walk,e,ih]

theorem walk_snoc {s : List ℕ} {p q : Pat} {i : ℕ}
    (atP : walk universalStep none s=some (some p)) (move : rawStep p i=some q) :
    walk universalStep none (s++[i])=some (some q) := by
  rw [walk_append,atP,Option.bind_some,walk]
  simp [universalStep,rootStep,move,walk]

/-- Any increasing address labels bound the numeric raw rank.
In particular, no assertion of strict decrease of r itself
at a limit is used in the proof. -/
theorem raw_rank_bounded_by_addresses (label : List ℕ → Ordinal.{0})
    (rise : ∀ s p q i,walk universalStep none s=some (some p) → rawStep p i=some q →
      label (s++[i])<label s)
    {p : Pat} {a : Ordinal.{0}} (rank : HasRankRaw p a)
    (s : List ℕ) (atP : walk universalStep none s=some (some p)) :
    a≤label s := by
  induction rank generalizing s with
  | zero => exact zero_le
  | @del p a h r ih =>
    have m : rawStep p 0=some p.dropLast := by simp [rawStep,h]
    exact (ih _ (walk_snoc atP m)).trans (rise _ _ _ _ atP m).le
  | @succ p a h r ih =>
    have m : rawStep p 0=some p.dropLast := by simp [rawStep,h]
    exact add_one_le_of_lt ((ih _ (walk_snoc atP m)).trans_lt (rise _ _ _ _ atP m))
  | @trans p q a h hm r ih =>
    have m : rawStep p 0=some q := by simp [rawStep,h,hm]
    exact (ih _ (walk_snoc atP m)).trans (rise _ _ _ _ atP m).le
  | @lim p f q h ep rr ih =>
    apply Ordinal.iSup_le
    intro i
    have m : rawStep p i=some (q i) := by simpa [rawStep,h] using ep i
    exact (ih i _ (walk_snoc atP m)).trans (rise _ _ _ _ atP m).le

noncomputable def universalBound
    (rank : ∀ p,patternSyntax p=true → ∃ a,HasRankRaw p a) : Ordinal.{0} :=
  letI := universal_isWellOrder rank
  Ordinal.type AddressLT

theorem pattern_below_universalBound
    (rank : ∀ p,patternSyntax p=true → ∃ a,HasRankRaw p a)
    {p : Pat} (syntaxOK : patternSyntax p=true) {a : Ordinal.{0}} (ha : HasRankRaw p a) :
    a<universalBound rank := by
  letI := universal_isWellOrder rank
  classical
  let label (xs : List ℕ) : Ordinal.{0} :=
    if h : universalLive xs=true then Ordinal.typein AddressLT ⟨xs,h⟩ else 0
  have rise : ∀ s p q i,walk universalStep none s=some (some p) → rawStep p i=some q →
      label (s++[i])<label s := by
    intro s p q i atP m
    have last := walk_snoc atP m
    have a₀ : universalLive s=true := by simp [universalLive,atP]
    have a₁ : universalLive (s++[i])=true := by simp [universalLive,last]
    change (if h : universalLive (s++[i])=true then Ordinal.typein AddressLT ⟨s++[i],h⟩ else 0) <
      (if h : universalLive s=true then Ordinal.typein AddressLT ⟨s,h⟩ else 0)
    rw [dif_pos a₁,dif_pos a₀,Ordinal.typein_lt_typein]
    exact kb_extension s i
  let s := [Encodable.encode p]
  have path : walk universalStep none s=some (some p) := by
    simp [s,walk,universalStep,rootStep,startPattern,syntaxOK]
  have live : universalLive s=true := by simp [universalLive,path]
  have bound := raw_rank_bounded_by_addresses label rise ha s path
  have idx : label s=Ordinal.typein AddressLT ⟨s,live⟩ := dif_pos live
  exact (idx ▸ bound).trans_lt (Ordinal.typein_lt_type AddressLT _)

end LogicUnity.CrossRepo.RawCallOrder

#print axioms LogicUnity.CrossRepo.RawCallOrder.kb_decision
#print axioms LogicUnity.CrossRepo.RawCallOrder.universal_wellFounded

#print axioms LogicUnity.CrossRepo.RawCallOrder.pattern_below_universalBound

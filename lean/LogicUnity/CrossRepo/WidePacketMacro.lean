import LogicUnity.CrossRepo.WidePackedWarmStep
import LogicUnity.CrossRepo.WideWindowX
import LogicUnity.CrossRepo.RawMacroLeaves

/-! Join the literal packet rules into a well-founded macro
grammar. Its only unsolved leaves are actual older prefixes. -/
namespace LogicUnity.CrossRepo.WidePacketMacro

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedX WidePackedWord WidePackedWarmStep
open LogicUnity.CrossRepo.WidePacketWord WideCoreDeletion WideWarmExit WideWindowX
open LogicUnity.CrossRepo.WideNormalizationTrace WideXDrain RawMacroLeaves RawOrdinalCover
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

inductive State (k : ℕ) where
  | cold {Q : Pat} {depth : ℕ} (V : ColdWord Q k depth) : State k
  | opened {Q : Pat} {depth : ℕ} {V : ColdWord Q k depth} (S : Opened V) : State k

def State.code {k : ℕ} : State k → Pat
  | @State.cold _ Q _ _ => Q
  | .opened S => S.pattern

def State.word {k : ℕ} : State k → List ℕ
  | .cold V => V.packed.word
  | .opened S => S.packed.word

def State.phase {k : ℕ} : State k → Ordinal.{0}
  | .cold _ => 1
  | .opened _ => 0

noncomputable def State.budget {k : ℕ} (s : State k) : Ordinal.{0} :=
  ω*archiveWeight s.word+s.phase

theorem phase_small {k : ℕ} (s : State k) : s.phase<ω := by
  cases s <;> simp [State.phase]

theorem word_budget {k : ℕ} {s t : State k} (less : archiveWeight t.word<archiveWeight s.word) :
    t.budget<s.budget := lex_budget_lt (phase_small t) (Or.inl less)

structure Plan {k : ℕ} (s : State k) where
  bare : Option Pat
  next : State k → Prop
  lower : ∀ t,next t → t.budget<s.budget
  noNext : ∀ p,bare=some p → ∀ t,¬next t
  atBare : ∀ p,bare=some p → (Ranked s.code ↔ Ranked p)
  atBranch : bare=none → (Ranked s.code ↔ ∀ t,next t→Ranked t.code)

def terminal {k : ℕ} (s : State k) (P : Pat) (iffRank : Ranked s.code ↔ Ranked P) : Plan s where
  bare := some P
  next := fun _=>False
  lower := fun _ f=>f.elim
  noNext := by simp
  atBare := by intro p e; have := Option.some.inj e; subst p; exact iffRank
  atBranch := by simp

def branch {k : ℕ} (s : State k) {I : Type} (child : I→State k)
    (lower : ∀ i,(child i).budget<s.budget)
    (rule : Ranked s.code ↔ ∀ i,Ranked (child i).code) : Plan s where
  bare := none
  next := fun t=>∃ i,child i=t
  lower := by rintro _ ⟨i,rfl⟩; exact lower i
  noNext := by simp
  atBare := by simp
  atBranch := by
    intro _
    rw [rule]
    exact ⟨fun all _ ⟨i,e⟩=>e ▸ all i,fun all i=>all _ ⟨i,rfl⟩⟩

theorem replay_ranked {n : ℕ} {P Q : Pat} (r : Replay n P Q) : Ranked P ↔ Ranked Q :=
  ⟨fun ⟨a,h⟩=>⟨a,r.rank_iff.mp h⟩,fun ⟨a,h⟩=>⟨a,r.rank_iff.mpr h⟩⟩

theorem limit_ranked {P : Pat} {B : ℕ→Pat} (lim : case P=.limit)
    (E' : ∀ m,E P (m+1)=some (B m)) : Ranked P ↔ ∀ m,Ranked (B m) := by
  classical
  have rank {a : Ordinal.{0}} : HasRankRaw P a ↔
      ∃ f : ℕ→Ordinal.{0},(∀ m,HasRankRaw (B m) (f m)) ∧ a=⨆ m,f m :=
    limit_rank_iff_replay lim E' (fun m=>Replay.done (B m))
  constructor
  · rintro ⟨a,h⟩ m
    obtain ⟨f,hs,_⟩ := rank.mp h
    exact ⟨f m,hs m⟩
  · intro all
    choose f hs using all
    exact ⟨⨆ m,f m,rank.mpr ⟨f,hs,rfl⟩⟩

theorem cold_limit {Q : Pat} {k d : ℕ} (V : ColdWord Q k d) : case Q=.limit :=
  ColdWord.frame_shape V ▸ (ColdWord.frame V).is_limit

theorem cold_bare_ranked {Q : Pat} {k d : ℕ} (V : ColdWord Q k d)
    (empty : V.packed.word=[]) : Ranked Q ↔ Ranked V.older := by
  have end_at : V.start=V.owner+1 := by
    have h := V.start_at
    rw [V.packed.empty_word empty,List.length_singleton] at h
    omega
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,(V.packed.empty_core_rank empty V.owner_at V.base_in_older).mp ?_⟩
    rwa [←end_at,←V.shape]
  · rintro ⟨a,h⟩
    have r := (V.packed.empty_core_rank empty V.owner_at V.base_in_older).mpr h
    rw [←end_at,←V.shape] at r
    exact ⟨a,r⟩

theorem opened_bare_ranked {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (empty : S.packed.word=[]) : Ranked S.pattern ↔ Ranked S.older := by
  have desc := core_del S.packed.head.read S.packed.head.ordered S.packed.head.older
    S.packed.history.addresses.2 S.packed.before (V.base_in_older.trans S.earlier)
  rw [Opened.pattern,S.packed.empty_word empty]
  exact replay_ranked (.remove desc (by simpa using Replay.done S.older))

def repack {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (w : List ℕ) (order : w.Pairwise (·≥·)) : Opened V where
  older := S.older
  window := [core S.packed.head.p S.packed.head.q V.u V.v S.owner]++
    rows V.u V.v S.owner k (S.owner+1) w
  owner := S.owner
  older_at := S.older_at
  stable := S.stable
  earlier := S.earlier
  packed := ⟨S.packed.history,S.packed.before,S.packed.head,w,order,rfl⟩

theorem repeat_order (w : List ℕ) (d n : ℕ) (old : (w++[d+1]).Pairwise (·≥·)) :
    (w++List.replicate n d).Pairwise (·≥·) := by
  have ⟨hw,_,cross⟩ := List.pairwise_append.mp old
  have repeated : (List.replicate n d).Pairwise (·≥·) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.pairwise_cons]
      exact ⟨fun z hz=>by rw [(List.mem_replicate.mp hz).2],ih⟩
  refine List.pairwise_append.mpr ⟨hw,repeated,?_⟩
  intro x hx y hy
  rw [(List.mem_replicate.mp hy).2]
  exact le_trans (by omega : d≤d+1) (cross x hx (d+1) (by simp))

theorem snoc_or_empty (w : List ℕ) : w=[] ∨ ∃ r d,w=r++[d] := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton w x _ => exact Or.inr ⟨w,x,rfl⟩

noncomputable def coldPlan {Q : Pat} {k depth : ℕ} (V : ColdWord Q k depth) :
    Plan (State.cold V) := by
  classical
  by_cases empty : V.packed.word=[]
  · exact terminal (.cold V) V.older (cold_bare_ranked V empty)
  · have edges (m : ℕ) := ColdWord.outer_E V m
    choose S word step using edges
    refine branch (.cold V) (fun m=>.opened (S m)) (fun m=>?_ ) ?_
    · change ω*archiveWeight (S m).packed.word+0<ω*archiveWeight V.packed.word+1
      rw [word,add_zero]
      exact Order.lt_succ_iff.mpr le_rfl
    · exact limit_ranked (cold_limit V) step

noncomputable def openedPlan {Q : Pat} {k depth r : ℕ} {V : ColdWord Q k depth}
    (even : k=2*r) (S : Opened V) : Plan (State.opened S) := by
  classical
  by_cases empty : S.packed.word=[]
  · exact terminal (.opened S) S.older (opened_bare_ranked S empty)
  · let last := (snoc_or_empty S.packed.word).resolve_left empty
    let w := Classical.choose last
    let d := Classical.choose (Classical.choose_spec last)
    have eq : S.packed.word=w++[d] := Classical.choose_spec (Classical.choose_spec last)
    cases hd : d with
    | zero =>
      have eq0 : S.packed.word=w++[0] := by rw [←hd]; exact eq
      let popped := Opened.warm_step S w r even eq0
      let C := Classical.choose popped
      let T := Classical.choose (Classical.choose_spec popped)
      have info := Classical.choose_spec (Classical.choose_spec popped)
      obtain ⟨read,baseOld,newDepth,ww,low,run,_⟩ := info
      let targets (i : Σ n : ℕ,Choices (2^(n+1)-1)) : State k :=
        let F := frameOfWindow T.window read T.older baseOld (2^(i.1+1)-1)
        let G := xDrain _ F i.2
        let kept := packDrain _ F T.packing i.2
        .cold (coldOfFrame G kept)
      refine branch (.opened S) targets (fun i=>word_budget ?_) ?_
      · change archiveWeight ((packDrain (2^(i.1+1)-1)
          (frameOfWindow T.window read T.older baseOld _) T.packing i.2).word)<
          archiveWeight S.packed.word
        rw [packDrain_word]
        exact low
      · refine (replay_ranked run).trans ?_
        have hh := mixed_rank_iff_all_cold T.window read T.older baseOld
        exact hh.trans ⟨fun all i=>all i.1 i.2,fun all n x=>all ⟨n,x⟩⟩
    | succ d' =>
      have eq' : S.packed.word=w++[d'+1] := by rw [←hd]; exact eq
      have h := (eq' ▸ S.packed.ordered : (w++[d'+1]).Pairwise (·≥·))
      let child (m : ℕ) := repack S (w++List.replicate (2^(m+1)) d') (repeat_order w d' _ h)
      have move (m : ℕ) := S.child_E w d' m eq'
      refine branch (.opened S) (fun m=>.opened (child m)) (fun m=>word_budget (move m).2.2) ?_
      exact limit_ranked (P:=S.pattern) (B:=fun m=>(child m).pattern) (move 0).1 (fun m=>by
        simpa only [child,repack,Opened.pattern,List.append_assoc] using (move m).2.1)

noncomputable def plan {k r : ℕ} (even : k=2*r) (s : State k) : Plan s :=
  match s with
  | .cold V => coldPlan V
  | .opened S => openedPlan even S

noncomputable def compiled {k r : ℕ} (even : k=2*r) : RawMacroLeaves.Grammar (State k) where
  code := State.code
  budget := State.budget
  exit := fun s=>(plan even s).bare
  next := fun t s=>(plan even s).next t
  lower := fun {s t}=>(plan even s).lower t
  noNext := fun {s p}=>(plan even s).noNext p
  atExit := fun {s p}=>(plan even s).atBare p
  atBranch := fun {s}=>(plan even s).atBranch

theorem packet_rank_iff_bare {k r : ℕ} (even : k=2*r) (s : State k) :
    Ranked s.code ↔ ∀ t P,Relation.ReflTransGen (compiled even).next t s →
      (compiled even).exit t=some P → Ranked P :=
  (compiled even).rank_iff_all_exits s

end LogicUnity.CrossRepo.WidePacketMacro

#print axioms LogicUnity.CrossRepo.WidePacketMacro.packet_rank_iff_bare

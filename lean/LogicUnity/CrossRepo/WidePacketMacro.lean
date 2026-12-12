import LogicUnity.CrossRepo.WidePackedWarmStep
import LogicUnity.CrossRepo.WideWindowX
import LogicUnity.CrossRepo.RawNumericLeaves
import LogicUnity.CrossRepo.WideXSup
import LogicUnity.CrossRepo.WideBareX
import LogicUnity.CrossRepo.WideWarmArchiveRun
import LogicUnity.CrossRepo.WideReturnedOrigin

/-! Join the literal packet rules into a well-founded macro
grammar. Its only unsolved leaves are actual older prefixes. -/
namespace LogicUnity.CrossRepo.WidePacketMacro

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedX WidePackedWord WidePackedWarmStep
open LogicUnity.CrossRepo.WidePacketWord WideCoreDeletion WideWarmExit WideWindowX
open LogicUnity.CrossRepo.WideNormalizationTrace WideXDrain RawMacroLeaves RawOrdinalCover
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.RawNumericLeaves WideXSup WideBareX
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild WideBareExit WideLastWarmClone WideLastXArchive WideWarmArchiveRun WideBandOrigin WideReturnedOrigin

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

def State.Banded {k : ℕ} : State k → Prop
  | .cold V => ∃ B : Band V.older V.u V.v V.owner,Nonempty (Origin B)
  | @State.opened _ _ _ V S => ∃ B : Band S.older V.u V.v S.owner,Nonempty (Origin B)

def State.HasBand {k : ℕ} : State k → Prop
  | .cold V => Nonempty (Band V.older V.u V.v V.owner)
  | @State.opened _ _ _ V S => Nonempty (Band S.older V.u V.v S.owner)

def State.WeakReady {k : ℕ} (s : State k) : Prop := s.HasBand ∧ s.word≠[]

def State.LastWarm {k : ℕ} : State k → Prop
  | @State.cold _ _ d V =>
    ∃ X : EndX V.older V.u V.v V.owner k d,X.packing.word=V.packed.word
  | @State.opened _ _ d V S =>
    S.packed.word=[0] → ∃ n,Nonempty (WarmRun V.u V.v k d S.older S.owner (n+1))

def State.Ready {k : ℕ} (s : State k) : Prop := s.Banded ∧ s.word≠[] ∧ s.LastWarm

structure Plan {k : ℕ} (s : State k) where
  bare : Option Pat
  next : State k → Prop
  lower : ∀ t,next t → t.budget<s.budget
  noNext : ∀ p,bare=some p → ∀ t,¬next t
  atBare : ∀ p,bare=some p → (Ranked s.code ↔ Ranked p)
  atBranch : bare=none → (Ranked s.code ↔ ∀ t,next t→Ranked t.code)
  valueBare : ∀ p,bare=some p → Ranked s.code → value s.code=value p
  valueBranch : bare=none → Ranked s.code →
    value s.code=⨆ t : {t // next t},value t.1.code
  keepsWeak : ∀ t,next t → s.WeakReady → t.WeakReady
  basicHead : ∀ P,bare=some P → s.WeakReady → Nonempty (HeadExit P)
  keepsReady : ∀ t,next t → s.Ready → t.Ready
  headAtBare : ∀ P,bare=some P → s.Ready → Nonempty (ArchiveHead P k)

def terminal {k : ℕ} (s : State k) (P : Pat)
    (exactRank : ∀ α,HasRankRaw s.code α ↔ HasRankRaw P α)
    (basic : s.WeakReady → Nonempty (HeadExit P))
    (head : s.Ready → Nonempty (ArchiveHead P k)) : Plan s where
  bare := some P
  next := fun _=>False
  lower := fun _ f=>f.elim
  noNext := by simp
  atBare := by
    intro p e
    have := Option.some.inj e
    subst p
    exact ⟨fun ⟨a,r⟩=>⟨a,(exactRank a).mp r⟩,fun ⟨a,r⟩=>⟨a,(exactRank a).mpr r⟩⟩
  atBranch := by simp
  valueBare := by
    intro p e hr
    have := Option.some.inj e
    subst p
    exact (value_eq ((exactRank _).mp (value_rank hr))).symm
  valueBranch := by simp
  keepsWeak := by simp
  basicHead := by intro p e; have := Option.some.inj e; subst p; exact basic
  keepsReady := by simp
  headAtBare := by intro p e; have := Option.some.inj e; subst p; exact head

def branch {k : ℕ} (s : State k) {I : Type} (child : I→State k)
    (lower : ∀ i,(child i).budget<s.budget)
    (rule : Ranked s.code ↔ ∀ i,Ranked (child i).code)
    (charge : ∀ f : I→Ordinal.{0},(∀ i,HasRankRaw (child i).code (f i)) →
      HasRankRaw s.code (⨆ i,f i))
    (weak : ∀ i,s.WeakReady → (child i).WeakReady)
    (ready : ∀ i,s.Ready → (child i).Ready) : Plan s where
  bare := none
  next := fun t=>∃ i,child i=t
  lower := by rintro _ ⟨i,rfl⟩; exact lower i
  noNext := by simp
  atBare := by simp
  atBranch := by
    intro _
    rw [rule]
    exact ⟨fun all _ ⟨i,e⟩=>e ▸ all i,fun all i=>all _ ⟨i,rfl⟩⟩
  valueBare := by simp
  valueBranch := by
    intro _ h
    have all := rule.mp h
    rw [value_eq (charge (fun i=>value (child i).code) (fun i=>value_rank (all i)))]
    apply le_antisymm
    · exact Ordinal.iSup_le (fun i=>Ordinal.le_iSup
        (fun t : {t // ∃ i,child i=t}=>value t.1.code) ⟨child i,i,rfl⟩)
    · apply Ordinal.iSup_le
      rintro ⟨t,i,rfl⟩
      exact Ordinal.le_iSup (fun i=>value (child i).code) i
  keepsWeak := by rintro _ ⟨i,rfl⟩; exact weak i
  basicHead := by simp
  keepsReady := by rintro _ ⟨i,rfl⟩; exact ready i
  headAtBare := by simp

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

theorem cold_bare_value {Q : Pat} {k d : ℕ} (V : ColdWord Q k d)
    (empty : V.packed.word=[]) (α : Ordinal.{0}) : HasRankRaw Q α ↔ HasRankRaw V.older α := by
  have end_at : V.start=V.owner+1 := by
    have h := V.start_at
    rw [V.packed.empty_word empty,List.length_singleton] at h
    omega
  have eQ := V.shape.trans (congrArg (fun j=>(V.older++V.window)++[nodeRow V.owner j]) end_at)
  exact (congrArg (fun P=>HasRankRaw P α) eQ).to_iff.trans
    (V.packed.empty_core_rank empty V.owner_at V.base_in_older)

theorem cold_bare_ranked {Q : Pat} {k d : ℕ} (V : ColdWord Q k d)
    (empty : V.packed.word=[]) : Ranked Q ↔ Ranked V.older :=
  ⟨fun ⟨a,h⟩=>⟨a,(cold_bare_value V empty a).mp h⟩,fun ⟨a,h⟩=>⟨a,(cold_bare_value V empty a).mpr h⟩⟩

theorem opened_bare_value {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (empty : S.packed.word=[]) (α : Ordinal.{0}) :
    HasRankRaw S.pattern α ↔ HasRankRaw S.older α := by
  have desc := core_del S.packed.head.read S.packed.head.ordered S.packed.head.older
    S.packed.history.addresses.2 S.packed.before (V.base_in_older.trans S.earlier)
  rw [Opened.pattern,S.packed.empty_word empty]
  exact (Replay.remove desc (by simpa using Replay.done S.older)).rank_iff

theorem opened_bare_ranked {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (empty : S.packed.word=[]) : Ranked S.pattern ↔ Ranked S.older :=
  ⟨fun ⟨a,h⟩=>⟨a,(opened_bare_value S empty a).mp h⟩,fun ⟨a,h⟩=>⟨a,(opened_bare_value S empty a).mpr h⟩⟩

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
  · exact terminal (.cold V) V.older (cold_bare_value V empty)
      (fun h=>False.elim (h.2 empty)) (fun h=>False.elim (h.2.1 empty))
  · have edges (m : ℕ) := ColdWord.outer_E_withBand V m
    choose S word step band _archived _shift using edges
    refine branch (.cold V) (fun m=>.opened (S m)) (fun m=>?_ ) ?_ ?_ ?_ ?_
    · change ω*archiveWeight (S m).packed.word+0<ω*archiveWeight V.packed.word+1
      rw [word,add_zero]
      exact Order.lt_succ_iff.mpr le_rfl
    · exact limit_ranked (cold_limit V) step
    · exact fun f hr=>.lim f (fun m=>(S m).pattern) (cold_limit V) step hr
    · intro m h
      refine ⟨band m h.1,?_⟩
      change (S m).packed.word≠[]
      rw [word]; exact empty
    · intro m h
      obtain ⟨B,⟨O⟩⟩ := h.1
      obtain ⟨B'⟩ := band m ⟨B⟩
      refine ⟨⟨B',⟨O.extend B' (S m).earlier⟩⟩,?_,?_⟩
      · change (S m).packed.word≠[]
        rw [word]; exact empty
      · intro one
        obtain ⟨X,oldWord⟩ := h.2.2
        obtain ⟨n,_,archive⟩ := outer_archive_run m B X ((word m).symm.trans one) oldWord
          (_archived m) (_shift m)
        exact ⟨n,archive⟩

noncomputable def openedPlan {Q : Pat} {k depth r : ℕ} {V : ColdWord Q k depth}
    (even : k=2*r) (S : Opened V) : Plan (State.opened S) := by
  classical
  by_cases empty : S.packed.word=[]
  · exact terminal (.opened S) S.older (opened_bare_value S empty)
      (fun h=>False.elim (h.2 empty)) (fun h=>False.elim (h.2.1 empty))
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
      obtain ⟨read,baseOld,newDepth,ww,low,run,_,hu,hv,hp,pre⟩ := info
      by_cases final : w=[]
      · refine terminal (.opened S) T.window.older (fun α=>
          run.rank_iff.trans (mixed_bare_rank T.window read T.older baseOld T.packing (ww.trans final) α)) ?_ ?_
        · rintro ⟨⟨B⟩,_⟩
          exact ⟨from_warm S T B hu hv hp pre⟩
        · rintro ⟨⟨B,⟨O⟩⟩,_,last⟩
          obtain ⟨n,⟨tail⟩⟩ := last (eq0.trans (by rw [final,List.nil_append]))
          let H := from_warm S T B hu hv hp pre
          have old : ∃ B' : Band S.older C.u C.v C.parent,Nonempty (Origin B') := by
            rw [hu,hv,hp]
            exact ⟨B,⟨O⟩⟩
          obtain ⟨B',⟨O'⟩⟩ := old
          have origin : Origin H.band := O'.extend H.band ⟨[],by simp [H,from_warm]⟩
          refine ⟨⟨H,origin,depth,n,?_⟩⟩
          change WarmRun C.u C.v k depth S.older C.parent (n+1)
          rw [hu,hv,hp]
          exact tail
      · let targets (i : Σ n : ℕ,Choices (2^(n+1)-1)) : State k :=
          let F := frameOfWindow T.window read T.older baseOld (2^(i.1+1)-1)
          let G := xDrain _ F i.2
          let kept := packDrain _ F T.packing i.2
          .cold (coldOfFrame G kept)
        refine branch (.opened S) targets (fun i=>word_budget ?_) ?_ ?_ ?_ ?_
        · change archiveWeight ((packDrain (2^(i.1+1)-1)
            (frameOfWindow T.window read T.older baseOld _) T.packing i.2).word)<
            archiveWeight S.packed.word
          rw [packDrain_word]
          exact low
        · refine (replay_ranked run).trans ?_
          have hh := mixed_rank_iff_all_cold T.window read T.older baseOld
          exact hh.trans ⟨fun all i=>all i.1 i.2,fun all n x=>all ⟨n,x⟩⟩
        · intro f hf
          exact run.rank_iff.mpr (mixed_sup T.window read T.older baseOld f hf)
        · intro i _
          let F := frameOfWindow T.window read T.older baseOld (2^(i.1+1)-1)
          have reader : C.v+1<T.newU := C.parent_large.trans T.aboveParent
          refine ⟨⟨bandDrain _ F T.packing T.band (Or.inl reader) i.2⟩,?_⟩
          change (packDrain _ F T.packing i.2).word≠[]
          rw [packDrain_word,ww]
          exact final
        · intro i ready
          let F := frameOfWindow T.window read T.older baseOld (2^(i.1+1)-1)
          have reader : C.v+1<T.newU := C.parent_large.trans T.aboveParent
          obtain ⟨B,_⟩ := ready.1
          have old : Band S.older C.u C.v C.parent := by rw [hu,hv,hp]; exact B
          have lo : 3<C.u := hu.symm ▸ S.packed.history.addresses.1
          have gap : C.v+2<C.parent := by rw [hv,hp]; exact S.packed.before
          let origin := returned T old pre lo gap
          let new := bandDrain _ F T.packing T.band (Or.inl reader) i.2
          refine ⟨⟨new,⟨origin.extend new (drain_preserves_older _ F i.2)⟩⟩,?_,?_⟩
          · change (packDrain _ F T.packing i.2).word≠[]
            rw [packDrain_word,ww]
            exact final
          · have pos : 0<2^(i.1+1)-1 := by
              rw [pow_succ]; have := Nat.two_pow_pos i.1; omega
            exact drain_lastX_pos pos F T.packing T.band reader i.2
    | succ d' =>
      have eq' : S.packed.word=w++[d'+1] := by rw [←hd]; exact eq
      have h := (eq' ▸ S.packed.ordered : (w++[d'+1]).Pairwise (·≥·))
      let child (m : ℕ) := repack S (w++List.replicate (2^(m+1)) d') (repeat_order w d' _ h)
      have move (m : ℕ) := S.child_E w d' m eq'
      have e (m : ℕ) : E S.pattern (m+1)=some (child m).pattern := by
        simpa only [child,repack,Opened.pattern,List.append_assoc] using (move m).2.1
      refine branch (.opened S) (fun m=>.opened (child m)) (fun m=>word_budget (move m).2.2) ?_ ?_ ?_ ?_
      · exact limit_ranked (move 0).1 e
      · exact fun f hr=>.lim f (fun m=>(child m).pattern) (move 0).1 e hr
      · intro m h
        refine ⟨h.1,?_⟩
        change w++List.replicate (2^(m+1)) d'≠[]
        intro e
        have sz := congrArg List.length e
        simp only [List.length_append,List.length_replicate,List.length_nil] at sz
        have := Nat.two_pow_pos (m+1)
        omega
      · intro m h
        have many : 1<2^(m+1) := by
          rw [pow_succ]; have := Nat.two_pow_pos m; omega
        refine ⟨h.1,?_,?_⟩
        · change w++List.replicate (2^(m+1)) d'≠[]
          intro e
          have sz := congrArg List.length e
          simp only [List.length_append,List.length_replicate,List.length_nil] at sz
          omega
        · change (w++List.replicate (2^(m+1)) d'=[0]) → _
          intro e
          have sz := congrArg List.length e
          simp only [List.length_append,List.length_replicate,List.length_singleton] at sz
          omega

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

theorem weak_before {k r : ℕ} (even : k=2*r) {s t : State k}
    (path : Relation.ReflTransGen (compiled even).next t s) (h : s.WeakReady) : t.WeakReady := by
  induction path with
  | refl => exact h
  | tail _ step ih =>
    exact ih ((plan even _).keepsWeak _ step h)

theorem weak_head_at_exit {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.WeakReady)
    {P : Pat} (e : (compiled even).exit s=some P) : Nonempty (HeadExit P) :=
  (plan even s).basicHead P e ready

theorem ready_before {k r : ℕ} (even : k=2*r) {s t : State k}
    (path : Relation.ReflTransGen (compiled even).next t s) (h : s.Ready) : t.Ready := by
  induction path with
  | refl => exact h
  | tail _ step ih =>
    exact ih ((plan even _).keepsReady _ step h)

theorem archive_head_at_exit {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.Ready)
    {P : Pat} (e : (compiled even).exit s=some P) : Nonempty (ArchiveHead P k) :=
  (plan even s).headAtBare P e ready

theorem warm_head_at_exit {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.Ready)
    {P : Pat} (e : (compiled even).exit s=some P) : Nonempty (WarmHeadExit P k) :=
  (archive_head_at_exit even ready e).map ArchiveHead.oneWarm

theorem head_at_exit {k r : ℕ} (even : k=2*r) {s : State k} (ready : s.Ready)
    {P : Pat} (e : (compiled even).exit s=some P) : Nonempty (HeadExit P) :=
  (warm_head_at_exit even ready e).map WarmHeadExit.head

theorem compiled_numeric {k r : ℕ} (even : k=2*r) : Numeric (compiled even) where
  atExit := fun {s p}=>(plan even s).valueBare p
  atBranch := fun {s}=>(plan even s).valueBranch

theorem packet_rank_sup_bare {k r : ℕ} (even : k=2*r) (s : State k) {α : Ordinal.{0}}
    (rank : HasRankRaw s.code α) :
    α=⨆ P : Leaves (compiled even) s,value P.1 :=
  (compiled_numeric even).raw_rank_eq_sup_leaves rank

theorem packet_rank_iff_bare {k r : ℕ} (even : k=2*r) (s : State k) :
    Ranked s.code ↔ ∀ t P,Relation.ReflTransGen (compiled even).next t s →
      (compiled even).exit t=some P → Ranked P :=
  (compiled even).rank_iff_all_exits s

end LogicUnity.CrossRepo.WidePacketMacro

#print axioms LogicUnity.CrossRepo.WidePacketMacro.packet_rank_iff_bare
#print axioms LogicUnity.CrossRepo.WidePacketMacro.packet_rank_sup_bare

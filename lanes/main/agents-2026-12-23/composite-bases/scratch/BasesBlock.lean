import LogicUnity.CrossRepo.RoadCrossRootComposeRName
/-!
# Assembled blocks over any list of supported bases

`Compose.nameC` reads the class `CompositeInput`, whose blocks have their path leaves on the chain of
the epsilon base only. Here the leaves may lie on the chain of any base in a list `Ss`. A base `S` is
supported when it satisfies `Jumps S G` for some `G`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {T : ℕ → Pat} {F : O → O} {Ss Rs : List (ℕ → Pat)} {U V W X : Pat} {x y a : O}

/-- Every base of the list is supported. -/
def Supported (Ss : List (ℕ → Pat)) : Prop := ∀ S ∈ Ss, ∃ G, Jumps S G

/-- The blocks built by products, powers, diagonals, the next epsilon and index steps from pure
blocks and from blocks on the chains of the bases in `Ss`. -/
inductive Blk (Ss : List (ℕ → Pat)) : Pat → O → Prop
  | pure {U : Pat} {x : O} (l : Linked U) (v : Valid (stem++U))
      (q : RawNodeProjection.Pure (stem++U)) (r : HasRankRaw (stem++U) x) : Blk Ss U x
  | path {S : ℕ → Pat} {n : ℕ} {U : Pat} {x : O} (m : S ∈ Ss) (l : Linked U)
      (v : Reaches (family S n) (stem++U)) (r : HasRankRaw (stem++U) x) (b : x < powerLimit) :
      Blk Ss U x
  | mul {U V : Pat} {x y : O} (p : Blk Ss U x) (q : Blk Ss V y) : Blk Ss (product U V) (x*y)
  | pow {U V : Pat} {x y : O} (p : Blk Ss U x) (q : Blk Ss V y) (l : 0 < U.length) :
      Blk Ss (layer 1 U V) (x^y)
  | diag {U : Pat} {x : O} (p : Blk Ss U x) (l : 0 < U.length) : Blk Ss (Calc.ready U) (x^x)
  | next {U : Pat} {x : O} (p : Blk Ss U x) (l : 0 < U.length) :
      Blk Ss (Product.advance U) (endHeight x)
  | index {U V : Pat} {a y : O} (p : Blk Ss U (ε_ a)) (q : Blk Ss V y) (r : y < (ω:O)^ω) :
      Blk Ss (U++placed epsStep V (slot U)) (ε_ (a+y))

theorem omega_le (b : Block U x) (l : 0 < U.length) : ω ≤ x := by
  obtain ⟨a,rfl⟩ := (RankLinked.ofBlock b).power
  simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (positive_exponent b l))

/-- **A block of the class is a block of its rank, and the rank lies below ε_(ω^ω).** -/
theorem Blk.ok (s : Supported Ss) (h : Blk Ss U x) : Block U x ∧ x < powerLimit := by
  induction h with
  | @pure U x l v q r =>
    have e := hasRankRaw_unique r (PointerCover.Stack.score_exact v q)
    exact ⟨⟨l,BOPath.Projection.pure_ready v q,r⟩,by
      rw [e]; exact (note_small _).trans (base_step.normal.strictMono indexLimit.pos)⟩
  | @path S n U x m l v r b =>
    obtain ⟨G,g⟩ := s S m
    exact ⟨⟨l,(rootAt g n).1.reached v,r⟩,b⟩
  | mul _ _ p q => exact ⟨p.1.mul q.1,powerLimit_mul p.2 q.2⟩
  | @pow U V x y _ _ l p q =>
    refine ⟨p.1.opow q.1 l,?_⟩
    obtain ⟨p,b⟩ := p
    obtain ⟨a,rfl⟩ := (RankLinked.ofBlock p).power
    rw [←opow_mul]
    exact powerLimit_omega (powerLimit_mul ((right_le_opow a one_lt_omega0).trans_lt b) q.2)
  | @diag U x _ l p =>
    obtain ⟨p,b⟩ := p
    obtain ⟨a,rfl⟩ := (RankLinked.ofBlock p).power
    rw [←opow_mul]
    refine ⟨powerBody_block (d:=true) p p l fun _ => rfl,?_⟩
    exact powerLimit_omega (powerLimit_mul ((right_le_opow a one_lt_omega0).trans_lt b) b)
  | next _ l p => exact ⟨p.1.advance (omega_le p.1 l),next_inside (omega_le p.1 l) p.2⟩
  | @index U V a y _ _ r p q =>
    exact ⟨epsilon_add p.1 q.1,base_step.normal.strictMono
      (isPrincipal_add_omega0_opow _ (index_inside le_rfl p.2) r)⟩

theorem Blk.mono (s : Ss ⊆ Rs) (h : Blk Ss U x) : Blk Rs U x := by
  induction h with
  | pure l v q r => exact .pure l v q r
  | path m l v r b => exact .path (s m) l v r b
  | mul _ _ p q => exact .mul p q
  | pow _ _ l p q => exact .pow p q l
  | diag _ l p => exact .diag p l
  | next _ l p => exact .next p l
  | index _ _ r p q => exact .index p q r

/-! ## At the epsilon base these are the assembled blocks -/

theorem Assembled.blk (h : Assembled U x) : Blk [epsStep] U x := by
  obtain ⟨ij,h,w⟩ := h
  suffices ∀ {l : Label}, blocks.Builds l → ∃ y, Blk [epsStep] l.1 y by
    obtain ⟨y,p⟩ := this h
    have b := (p.ok fun S m => by rw [List.mem_singleton.mp m]; exact ⟨_,epsilon_jump⟩).1
    exact hasRankRaw_unique b.rank w.block.rank ▸ p
  intro l h
  induction h with
  | @leaf i v p =>
    obtain ⟨U,j⟩ := v
    change Hits (blockStart i) _ at p
    rw [blockStart] at p
    split at p
    · generalize tapeAt i.unpair.2 = X at p
      by_cases c : (X.all formOK && pureOK (stem++X)) = true
      · rw [pureBlock,if_pos c] at p
        obtain ⟨rfl,_⟩ := Prod.mk.inj ((ret_hits _).unique p)
        obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
        obtain ⟨v,q⟩ := pureOK_iff.mp t
        exact ⟨_,.pure (links_iff.mp s) v q (PointerCover.Stack.score_exact v q)⟩
      · rw [pureBlock,if_neg c] at p
        exact p.impossible.elim
    · generalize tapeAt i.unpair.2 = X at p
      obtain ⟨k,s,t⟩ := Hits.split p
      split at t
      next w =>
        obtain ⟨rfl,_⟩ := Prod.mk.inj ((ret_hits _).unique t)
        obtain ⟨n,r⟩ := (endpoint_iff epsilon_jump).mp ⟨_,s⟩
        obtain ⟨_,_,x,e,d⟩ := endpoint_sound epsilon_jump s
        obtain ⟨l,g⟩ := Bool.and_eq_true_iff.mp w
        exact ⟨x,.path List.mem_cons_self (links_iff.mp l) r e
          ((inRange_iff epsilon_jump d).mp (Bool.and_eq_true_iff.mp g).2)⟩
      next => exact t.impossible.elim
  | @join i u v w a b h p q =>
    obtain ⟨U,ij⟩ := u
    obtain ⟨V,kl⟩ := v
    obtain ⟨x,p⟩ := p
    obtain ⟨y,q⟩ := q
    dsimp only at p q
    change Hits (joinBlocks i (U,ij) (V,kl)) w at h
    match i with
    | 0 =>
      obtain ⟨_,_,t⟩ := Hits.split h
      obtain rfl := (ret_hits _).unique t
      exact ⟨_,p.mul q⟩
    | 1 =>
      rw [joinBlocks] at h
      split at h
      next l =>
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain ⟨_,_,t⟩ := t.split
        obtain ⟨_,_,t⟩ := t.split
        obtain rfl := (ret_hits _).unique t
        exact ⟨_,p.pow q l⟩
      next => exact h.impossible.elim
    | 2 =>
      rw [joinBlocks] at h
      split at h
      next l =>
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain ⟨_,_,t⟩ := t.split
        obtain ⟨_,_,t⟩ := t.split
        obtain rfl := (ret_hits _).unique t
        exact ⟨_,p.diag l⟩
      next => exact h.impossible.elim
    | 3 =>
      rw [joinBlocks] at h
      split at h
      next l =>
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain rfl := (ret_hits _).unique t
        exact ⟨_,p.next l⟩
      next => exact h.impossible.elim
    | n+4 =>
      change Hits (emitIndex (U,ij) (V,kl)) w at h
      have ok : Supported [epsStep] := fun S m => by
        rw [List.mem_singleton.mp m]; exact ⟨_,epsilon_jump⟩
      obtain ⟨_,c⟩ := blocks_ok a
      obtain ⟨_,d⟩ := blocks_ok b
      by_cases e : (blockFixed ij && blockSmall kl) = true
      · rw [emitIndex,if_pos e] at h
        obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp e
        obtain ⟨a',h',_⟩ := (fixedGuard_iff epsilon_jump (ij:=ij)).mp s
        obtain ⟨b',k',m⟩ := (indexGuard_iff epsilon_jump (ij:=kl)).mp t
        obtain rfl := qi_same c.name h'
        obtain rfl := qi_same d.name k'
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain ⟨_,_,t⟩ := t.split
        obtain ⟨_,_,t⟩ := t.split
        obtain rfl := (ret_hits _).unique t
        obtain rfl := hasRankRaw_unique (p.ok ok).1.rank c.block.rank
        obtain rfl := hasRankRaw_unique (q.ok ok).1.rank d.block.rank
        exact ⟨_,p.index q m⟩
      · rw [emitIndex,if_neg e] at h
        exact h.impossible.elim

theorem Blk.assembled (h : Blk [epsStep] U x) : Assembled U x := by
  induction h with
  | pure l v q r => exact .pure l v q r
  | path m l v r b => exact .path l (List.mem_singleton.mp m ▸ v) r b
  | mul _ _ p q => exact p.mul q
  | pow _ _ l p q => exact p.pow q l
  | diag _ l p => exact p.diag l
  | next _ l p => exact p.next l
  | index _ _ r p q => exact p.index q r

theorem blk_eps : Blk [epsStep] U x ↔ Assembled U x := ⟨Blk.assembled,Assembled.blk⟩

/-! ## The parser with leaves at several bases -/

/-- A leaf is read at the first base of the list where the budget suffices. -/
def leafB : List (ℕ → Pat) → ℕ → Pat → Option Tm
  | [],_,_ => none
  | S::Ss,fuel,U => (pathLeaf S fuel U).orElse fun _ => leafB Ss fuel U

theorem leafB_sound : ∀ {Ss : List (ℕ → Pat)}, Supported Ss → ∀ fuel, Sound (leafB Ss fuel)
  | [],_,_ => fun h => by cases h
  | S::Ss,s,fuel => fun h => by
    obtain ⟨G,g⟩ := s S List.mem_cons_self
    rcases orElse_cases h with h|h
    · exact pathLeaf_sound g fuel h
    · exact leafB_sound (fun R m => s R (List.mem_cons_of_mem _ m)) fuel h

theorem leafB_hits {S : ℕ → Pat} {fuel : ℕ} (e : (pathLeaf S fuel U).isSome = true) :
    ∀ {Ss : List (ℕ → Pat)}, S ∈ Ss → (leafB Ss fuel U).isSome = true
  | R::Ss,m => by
    rcases List.mem_cons.mp m with rfl|m
    · exact orElse_left e
    · exact orElse_right (leafB_hits e m)

/-- **The parser returns on every block of the class**, for all large budgets. -/
theorem Blk.ex (s : Supported Ss) (h : Blk Ss U x) :
    ∃ N, ∀ fuel, N ≤ fuel → Ex (leafB Ss fuel) U := by
  induction h with
  | pure l v q _ => exact ⟨0,fun _ _ => .pure l v q⟩
  | path m l v r b =>
    obtain ⟨G,g⟩ := s _ m
    obtain ⟨N,h⟩ := pathLeaf_halts g l v r b
    exact ⟨N,fun f hf => .leaf (leafB_hits (h f hf) m)⟩
  | mul _ _ p q =>
    obtain ⟨N,p⟩ := p
    obtain ⟨M,q⟩ := q
    exact ⟨max N M,fun f hf => (p f (by omega)).mul (q f (by omega))⟩
  | pow _ _ l p q =>
    obtain ⟨N,p⟩ := p
    obtain ⟨M,q⟩ := q
    exact ⟨max N M,fun f hf => (p f (by omega)).power (q f (by omega)) (List.length_pos_iff.mp l)⟩
  | diag _ l p =>
    obtain ⟨N,p⟩ := p
    exact ⟨N,fun f hf => (p f hf).self (List.length_pos_iff.mp l)⟩
  | next _ l p =>
    obtain ⟨N,p⟩ := p
    exact ⟨N,fun f hf => (p f hf).next (List.length_pos_iff.mp l)⟩
  | index a b r p q =>
    obtain ⟨N,p⟩ := p
    obtain ⟨M,q⟩ := q
    exact ⟨max N M,fun f hf => (p f (by omega)).index (leafB_sound s f) (q f (by omega))
      (a.ok s).1 (b.ok s).1 r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Blk.ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.blk_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.leafB_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Blk.ex

import LogicUnity.CrossRepo.CodexThirdEntryPass
import LogicUnity.CrossRepo.CodexThirdEntryAtEight
import LogicUnity.CrossRepo.CodexThirdEntryPeak

/-!
# Replaying histories at the fourth row of test 7

The donor starts at c. Its translation starts at n and changes
the first two names to c and i. The receiver may contain a whole
word between the root at i and the copy at n.
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.ThirdEntry.Inlet.Seven
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RawReplicaSweep RawRelativeClosure
open Stages (pairs)
open Older (pairs_len pairs_map after_pairs both_pairs closed closed_good)
variable {P S V U D T w : Pat} {i n k a j m : ℕ} {x y : Loc} {d e : Deck}
variable {L : List ℕ} {f : ℕ→ℕ}

theorem shift_names (d : Deck) (i n : ℕ) (h : d.c ≤ n) :
    let g := substAt (.up d) d.c i n
    g d.h = d.c ∧ g d.b = i ∧ g d.c = n ∧ Tail d.c g := by
  intro g
  have hb := d.hb
  have bc := d.bc
  have up (u : ℕ) (p : d.c ≤ u) : g u = n+u-d.c := by
    unfold g substAt
    simp only [Site.h, Site.b, Site.c]
    split_ifs <;> omega
  have c := up _ le_rfl
  refine ⟨?_,?_,by omega,⟨by omega,?_⟩⟩
  · unfold g substAt; simp only [Site.h, Site.b, Site.c]; split_ifs <;> omega
  · unfold g substAt; simp only [Site.h, Site.b, Site.c]; split_ifs <;> omega
  intro u p
  rw [up u p]
  omega

theorem of_good (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (u : Good (origin d) i (i+1) (w++tr (substAt (.up d) d.c i n) S)) :
    Replay d S i w n := by
  have hi : d.c < i := by have := q.pos; omega
  have r := (u.here (L:=[]) rfl hi rfl).2
  unfold Replay
  rw [List.append_assoc,List.append_assoc]
  exact (rooted_usable 0).rich ((rooted_usable 0).close r ad ⟨rfl,q⟩)

theorem pair_run (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (endAt : i+1+w.length=n) (g : Good (origin d) i (i+1) w)
    (shape : S = pairs d.h d.b d.c m) : Replay d S i w n := by
  apply of_good q ad
  obtain ⟨ha,hb,hc,t⟩ := shift_names d i n (by omega)
  rw [shape,pairs_map _ _ _ _ t,ha,hb,hc]
  exact after_pairs g endAt m

theorem delayed_root (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (shape : S = closed d.h d.b d.c k m) : Replay d S i [] (i+1) := by
  apply of_good q ad
  obtain ⟨ha,hb,hc,t⟩ := shift_names d i (i+1) (by omega)
  rw [shape,Older.closed_map _ _ _ _ _ t,ha,hb,hc,List.nil_append]
  exact closed_good (origin d) i (i+1) k m

#print axioms pair_run
#print axioms delayed_root


/-- A donor word built from pairs, concatenation and whole blocks
from the incoming world. A block can target the start of any subword. -/
inductive Bundle (d : Deck) : ℕ → Pat → Prop where
  | pair (k : ℕ) : Bundle d k [Stages.pair d.h d.b k]
  | join {k : ℕ} {T D : Pat} (left : Bundle d k T)
      (right : Bundle d (k+T.length) D) : Bundle d k (T++D)
  | child {k : ℕ} {T D : Pat} (parent : Bundle d k T)
      (child : Block d.M.world d.x k (k+T.length) D)
      (pos : 0 < T.length) : Bundle d k (T++D)

theorem Bundle.runs (d : Deck) (k m : ℕ) : Bundle d k (pairs d.h d.b k (m+1)) := by
  induction m with
  | zero => exact .pair _
  | succ m ih =>
    rw [Older.pairs_next]
    apply Bundle.join ih
    rw [pairs_len]
    exact .pair _

theorem Bundle.first (b : Bundle d k T) : [Stages.pair d.h d.b k] <+: T := by
  induction b with
  | pair => exact List.prefix_refl _
  | join _ _ ih _ => exact ih.trans (List.prefix_append ..)
  | child _ _ _ ih => exact ih.trans (List.prefix_append ..)

theorem Bundle.transport (b : Bundle d k T) (ck : d.c ≤ k)
    (fa : f d.h = d.c) (fb : f d.b = i) (t : Tail d.c f)
    (fix : ∀ u, u < d.h → f u = u) :
    Older.Both (origin d) i (f k) (tr f T) := by
  have rel : d.M.world.mor d.x d.x f := d.M.fix fun _ h => fix _ (h.trans_lt d.hh)
  induction b with
  | pair k =>
    rw [show tr f [Stages.pair d.h d.b k] = [Stages.pair d.c i (f k)] by
      simp [tr,mapRow,Stages.pair,fa,fb,(t.after ck).add]]
    exact Older.both_pair _ _ _
  | @join k T D _ _ left right =>
    rw [tr_add]
    exact (left ck).join (right (by omega)) (by rw [tr_len,(t.after ck).add])
  | @child k T D _ child pos parent =>
    have top : d.M.top d.x < d.c := d.hh.trans (d.hb.trans d.bc)
    have ample := (t.after ck).le
    have r : Map d.M.world d.x d.x k (k+T.length) f :=
      ⟨t.after (by omega),rel,by change d.M.top d.x < f k; omega,
        by rw [(t.after ck).add];omega⟩
    rw [tr_add]
    exact (parent ck).block ((loc_prior (origin d)).block (child.map r))
      (by rw [tr_len,(t.after ck).add]) (by rw [tr_len];exact pos)

theorem small_fixed (d : Deck) (i n : ℕ) :
    ∀ u, u < d.h → substAt (.up d) d.c i n u = u := by
  intro u h
  unfold substAt
  exact if_pos h

theorem replay_bundle (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (endAt : i+1+w.length=n) (g : Good (origin d) i (i+1) w)
    (b : Bundle d d.c S) : Replay d S i w n := by
  apply of_good q ad
  obtain ⟨ha,hb,hc,t⟩ := shift_names d i n (by omega)
  have u := b.transport le_rfl ha hb t (small_fixed d i n)
  rw [hc] at u
  exact u.plain.here (by change d.c< i;have := q.pos;omega) (by omega) endAt g


/-- A root can follow the first bundle. Its tail may be empty or
itself a bundle. -/
def SealedDonor (d : Deck) (S : Pat) : Prop :=
  ∃ T D : Pat, Bundle d d.c T ∧
    (D=[] ∨ Bundle d (d.c+T.length+1) D) ∧
    S=T++[pin d.h d.b d.c (d.c+T.length)]++D

theorem sealed_good (b : SealedDonor d S) (hi : d.c< i)
    (ha : f d.h=d.c) (hb : f d.b=i) (hc : f d.c=i+1)
    (t : Tail d.c f) (fix : ∀ u, u < d.h → f u = u) :
    Good (origin d) i (i+1) (tr f S) := by
  obtain ⟨T,D,bt,bd,rfl⟩ := b
  have first : [Stages.pair d.c i (f d.c)] <+: tr f T := by
    have eq : tr f [Stages.pair d.h d.b d.c] = [Stages.pair d.c i (f d.c)] := by
      simp [tr,mapRow,Stages.pair,ha,hb,t.add]
    rw [←eq]
    exact bt.first.map (mapRow f)
  have sealedWord := (bt.transport le_rfl ha hb t fix).seal first
    (show f d.c + (tr f T).length = f (d.c+T.length) by rw [tr_len,t.add])
  have pinmap : tr f [pin d.h d.b d.c (d.c+T.length)] =
      [pin d.c i (f d.c) (f (d.c+T.length))] := by
    have tk : Tail (d.c+T.length) f := t.after (by omega)
    simp [tr,mapRow,pin,ha,hb,tk.add]
  rw [tr_add,tr_add,pinmap,←hc]
  rcases bd with rfl|u
  · simpa only [tr,List.map_nil,List.append_nil] using sealedWord
  have v := u.transport (by omega) ha hb t fix
  exact v.plain.here hi (by omega) (by
    rw [List.length_append,tr_len,List.length_singleton,Nat.add_assoc d.c,t.add]) sealedWord

theorem replay_sealed (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (b : SealedDonor d S) : Replay d S i [] (i+1) := by
  apply of_good q ad
  rw [List.nil_append]
  obtain ⟨ha,hb,hc,t⟩ := shift_names d i (i+1) (by omega)
  exact sealed_good b (by have := q.pos;omega) ha hb hc t (small_fixed d i (i+1))


/-- The only remaining obligation involves a legal live M-call. -/
def Residual : Prop :=
  ∀ {d : Deck} {V S w : Pat} {i n : ℕ}, AnchorRich (.up d) S → d.c+S.length=i →
    i+1+w.length=n → Good (origin d) i (i+1) w →
    V.length+1=d.c →
    Valid (V++(S++(rootAt d [] i++w))++[fourth (origin d) i n]) →
    Stable (V++(S++(rootAt d [] i++w))++[fourth (origin d) i n]) →
    Raw.case (V++(S++(rootAt d [] i++w))++[fourth (origin d) i n])=.M →
    AstraA9.Supports (AstraA9.twoDom d.h d.b d.c) S →
    ¬ Bundle d d.c S → (w=[] → ¬ SealedDonor d S) → Replay d S i w n

theorem live_replay (r : Residual) (q : AnchorRich (.up d) S)
    (ad : d.c+S.length=i) (c : i+1+w.length=n) (g : Good (origin d) i (i+1) w)
    (vi : V.length+1=d.c)
    (v : Valid (V++(S++(rootAt d [] i++w))++[fourth (origin d) i n]))
    (s : Stable (V++(S++(rootAt d [] i++w))++[fourth (origin d) i n]))
    (ca : Raw.case (V++(S++(rootAt d [] i++w))++[fourth (origin d) i n])=.M) :
    Replay d S i w n := by
  by_cases b : Bundle d d.c S
  · exact replay_bundle q ad c g b
  by_cases u : w=[] ∧ SealedDonor d S
  · obtain ⟨rfl,sealedWord⟩ := u
    simp at c
    subst n
    exact replay_sealed q ad sealedWord
  apply r q ad c g vi v s ca _ b (fun e a => u ⟨e,a⟩)
  have hi : d.c < i := by have := q.pos;omega
  have dom := (AstraA9.copy_rule (fourth_rule hi (by omega : i<n)) (i:=d.c) (j:=i) rfl rfl
    (by omega) (by simp only [List.length_append];omega) ca).1
  rw [←List.append_assoc V,AstraA9.span_eq vi (by omega)] at dom
  exact dom

open GeminiRankWideSideFiveRows (tape7 tape7_iff_lim7)

theorem live_ready (r : Residual) (b : x.base=L.headD x.d.c)
    (rs : rooted L.length (.up x.d) L S) (ad : x.d.c+S.length=i)
    (lt : x.base< i) (c : i+(L.length+1)+w.length=n)
    (g : Good x i (i+(L.length+1)) w) :
    Ready (.up x.d) (S++(rootAt x.d L i++w)++[fourth x i n]) := by
  have rich := (rooted_usable _).rich
    ((rooted_usable _).close (g.here b lt rfl).2 ad rs)
  have o := x.ord
  have le := x.le
  apply Anchored.ready_internal rich (by change 2≤x.base;omega)
  intro V vi v s ca
  change V.length+1=x.d.c at vi
  cases L with
  | nil =>
    have e : x=origin x.d := by cases x;congr
    have src := (rooted_usable _).rich rs
    have hi : x.d.c< i := by have := src.pos;omega
    have gn : Good (origin x.d) i (i+1) w := by
      rw [←e]
      exact g
    let D := rootAt x.d [] i++w
    have t : fourth x i n=fourth (origin x.d) i n := by rw [fourth,fourth,b];rfl
    rw [t] at ca v s ⊢
    have q := live_replay r src ad c gn vi v s ca
    refine ⟨_,?_,q⟩
    rw [←List.append_assoc V]
    have step := fourth_call hi (by simp at c;omega : i<n) src vi ad
      (V:=V) (P:=V++(S++D)) (by rw [←List.append_assoc];exact List.prefix_append ..) v s ca
    simpa only [D,List.append_assoc] using step
  | cons p L =>
    have h := fourth_delete (L:=p::L) b (by simp) rs vi ad lt
        (by omega : i<n) (D:=rootAt x.d (p::L) i++w)
    rw [List.append_assoc V S] at h
    rw [Raw.case,if_neg (by simp;omega),if_pos h] at ca
    contradiction

theorem live_good (r : Residual) (g : Good x i k w)
    (c : k+w.length=n) : Good x i k (w++[fourth x i n]) := by
  apply good_intro
  intro y L f b lt m t at'
  obtain ⟨ft,al⟩ := g y L f b lt m t at'
  have fn : f n = f k+(tr f w).length := by rw [← c,t.add,tr_len]
  have tn : Tail n f := t.after (by omega)
  have o := y.ord
  have le := y.le
  rw [tr_add,fourth_map m tn]
  refine ⟨ft.append ?_,fun S rs ad=>?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨by simp [fourth];omega,by simp [fourth,suitable]⟩
  have hs := ((rooted_usable _).rich ((rooted_usable _).close al ad rs)).get
  rw [show S++(rootAt y.d L (f i)++(tr f w++[fourth y (f i) (f n)]))=
      S++(rootAt y.d L (f i)++tr f w)++[fourth y (f i) (f n)] by simp only [List.append_assoc]]
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with old|new
    · exact hs.safe _ old
    obtain rfl := List.mem_singleton.mp new
    simp [fourth,Site.h,Site.b,suitable]
    omega
  · intro p hp su
    rcases List.mem_append.mp hp with old|new
    · exact hs.high _ old su
    obtain rfl := List.mem_singleton.mp new
    simp [fourth,suitable] at su
  have a := g.map m t
  rw [at'] at a
  exact live_ready r b rs ad lt (by omega) a

theorem live_two (r : Residual) : Width.Supports 2 := by
  intro x i a y f m t _ k w _ e g
  change Good y (f i) k (w++tr f [fourth x i a])
  rw [fourth_map m t]
  exact live_good r g e

theorem seven_of_live (r : Residual) : Ranked tape7 := by
  obtain ⟨a,h⟩ := Width.capped_ranked (live_two r)
    (valid_iff_syntax.mpr (by decide +kernel)) (stable_of_local (by decide +kernel))
  exact ⟨a,tape7_iff_lim7.mpr h⟩

open GeminiRankWideSideFiveRows (tape3 U2 U3)

theorem all_of_live (r : Residual) :
    CodexWideRanks.Covered U2 ∧ CodexWideRanks.Covered U3 :=
  CodexWideRanks.ranked_iff_seven.mpr (seven_of_live r)

theorem three_of_live (r : Residual) : Ranked tape3 := by
  obtain ⟨b,t⟩ := seven_of_live r
  obtain ⟨a,u,_⟩ := CodexThirdEntry.full_chain t
  exact ⟨a,u⟩

#print axioms replay_bundle
#print axioms replay_sealed
#print axioms seven_of_live
#print axioms all_of_live


/-! ## Realizing the new donors at the start site -/

open RawStablePrefixAccess RawFrozenSuffixCopy RawRankCutCertificates
open RoadRankC ClaudeRank2Linked ClaudeRank2Sum
open CodexWidthDouble (ext extAt)
open RankLinked (Width)

theorem snoc_sound (q : AnchorRich (.up d) S) (ad : d.c+S.length=i) :
    AnchorSound (.up d) (S++[Stages.pair d.h d.b i]) := by
  have a := q.get
  have hb := d.hb
  have bc := d.bc
  refine ⟨a.anchor.append _,?_,?_,?_⟩
  · intro r m
    rcases List.mem_append.mp m with h|h
    · exact a.safe _ h
    obtain rfl := List.mem_singleton.mp h
    simp [Stages.pair,Site.h,Site.b,suitable];omega
  · intro r m
    rcases List.mem_append.mp m with h|h
    · exact a.high _ h
    obtain rfl := List.mem_singleton.mp h
    simp [Stages.pair,suitable]
  intro D eq saved
  rw [←List.append_assoc]
  let e : Deck := ⟨d.M,d.x,d.h,d.b,i,d.hh,hb,by omega⟩
  apply (seed (.up e)).anchor.get.ready
  · change d.b+(D++S).length=i
    rw [List.length_append]
    change d.b+D.length=d.c at eq
    omega
  · exact q.stem.get saved eq

theorem snoc_rich (q : AnchorRich (.up d) S) (ad : d.c+S.length=i) :
    AnchorRich (.up d) (S++[Stages.pair d.h d.b i]) := by
  intro o f a t
  cases o with
  | start => exact False.elim a.prev
  | up e =>
    change Tail d.c f at t
    have fh : f d.h=e.h := a.h
    have fb : f d.b=e.b := a.b
    have fc : f d.c=e.c := a.c
    have ti := t.after (by omega : d.c≤ i)
    rw [tr_add,show tr f [Stages.pair d.h d.b i]=[Stages.pair e.h e.b (f i)] by
      simp [tr,Stages.pair,mapRow,fh,fb,ti.add]]
    apply snoc_sound (q.map a t)
    rw [tr_len,←fc,←t.add,ad]

theorem rich_run (q : AnchorRich (.up d) S) (ad : d.c+S.length=i) (m : ℕ) :
    AnchorRich (.up d) (S++pairs d.h d.b i m) := by
  induction m with
  | zero => simpa [pairs] using q
  | succ m ih =>
    rw [Older.pairs_next,←List.append_assoc]
    exact snoc_rich ih (by rw [List.length_append,pairs_len];omega)

theorem rich_pairs (d : Deck) (k : ℕ) :
    AnchorRich (.up d) (pairs d.h d.b d.c (k+1)) := by
  induction k with
  | zero => exact (seed _).anchor
  | succ k ih =>
    rw [Older.pairs_next]
    exact snoc_rich ih (by rw [pairs_len])

theorem rich_closed (d : Deck) (k m : ℕ) :
    AnchorRich (.up d) (closed d.h d.b d.c k m) := by
  have p := (rich_pairs d k).root_at_saved
    (show d.c+(pairs d.h d.b d.c (k+1)).length=d.c+(k+1) by rw [pairs_len])
  exact rich_run p (i:=d.c+(k+1)+1)
    (by rw [List.length_append,pairs_len,List.length_singleton];omega) m


def capRows (h b c i : ℕ) : Pat :=
  [tip h b c i, RawInitFourth.fourthAt h b c i]

theorem cap_map {h b c : ℕ} (t : Tail i f) :
    tr f (capRows h b c i) = capRows (f h) (f b) (f c) (f i) := by
  simp [tr,capRows,tip,RawInitFourth.fourthAt,mapRow,t.add]

theorem cap_sound (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (pay : Replay d S i [] (i+1)) :
    AnchorSound (.up d) (S++capRows d.h d.b d.c i) := by
  have hi : d.c < i := by have := q.pos;omega
  have hb := d.hb
  have bc := d.bc
  have u : AnchorRich (.up d) (S++(rootAt d [] i++[])) := by
    rw [List.append_nil]
    exact q.root_at_saved ad
  have a := u.get
  rw [show S++capRows d.h d.b d.c i =
      S++(rootAt d [] i++[])++[fourth (origin d) i (i+1)] by
    rw [List.append_nil,List.append_assoc];rfl]
  refine ⟨a.anchor.append _,?_,?_,?_⟩
  · intro r m
    rcases List.mem_append.mp m with h|h
    · exact a.safe _ h
    obtain rfl := List.mem_singleton.mp h
    simp [fourth,Site.h,Site.b,suitable];omega
  · intro r m
    rcases List.mem_append.mp m with h|h
    · exact a.high _ h
    obtain rfl := List.mem_singleton.mp h
    simp [fourth,suitable]
  apply Anchored.ready_internal u (by change 2≤d.c;omega)
  intro V vi v s ca
  refine ⟨_,?_,pay⟩
  rw [←List.append_assoc V]
  have step := fourth_call hi (Nat.lt_succ_self i) q vi ad
    (V:=V) (P:=V++(S++(rootAt d [] i++[])))
    (by rw [←List.append_assoc];exact List.prefix_append ..) v s ca
  simpa only [List.append_assoc] using step

theorem cap_rich (q : AnchorRich (.up d) S) (ad : d.c+S.length=i)
    (shape : S=pairs d.h d.b d.c (k+1) ∨ S=closed d.h d.b d.c k m) :
    AnchorRich (.up d) (S++capRows d.h d.b d.c i) := by
  intro o f a t
  cases o with
  | start => exact False.elim a.prev
  | up e =>
    change Tail d.c f at t
    have fh : f d.h=e.h := a.h
    have fb : f d.b=e.b := a.b
    have fc : f d.c=e.c := a.c
    rw [tr_add,cap_map (t.after (by omega)),fh,fb,fc]
    have z : e.c+(tr f S).length=f i := by rw [tr_len,←fc,←t.add,ad]
    have v := q.map a t
    apply cap_sound v z
    rcases shape with r|r
    · exact pair_run v z rfl (good_nil _ _ _) (m:=k+1)
        (by rw [r,pairs_map _ _ _ _ t,fh,fb,fc])
    exact delayed_root v z (k:=k) (m:=m) (by rw [r,Older.closed_map _ _ _ _ _ t,fh,fb,fc])


def Legal (P : Pat) : Prop := Valid P ∧ Stable P

theorem Legal.add_pair (p : Legal P) (eq : P.length+1=i) :
    Legal (P++[Stages.pair 0 1 i]) := by
  let D := [Stages.pair 0 1 3]
  have v : Valid (base++D) := valid_iff_syntax.mpr (by decide +kernel)
  have s : Stable (base++D) := stable_of_local (by decide +kernel)
  have h : inflate P D = P++[Stages.pair 0 1 i] := by
    have l := p.1.base_len
    simp [inflate,RawFrozenSuffixCopy.Lift,D,mapRow,sh,Stages.pair]
    all_goals omega
  rw [←h]
  exact ⟨inflate_valid p.1 v,stable_after_copy v s p.1.starts p.2⟩

theorem Legal.add_root (p : Legal P) (eq : P.length+1=i) :
    Legal (P++[pin 0 1 2 i]) := by
  let D := [pin 0 1 2 3]
  have v : Valid (base++D) := valid_iff_syntax.mpr (by decide +kernel)
  have s : Stable (base++D) := stable_of_local (by decide +kernel)
  have h : inflate P D = P++[pin 0 1 2 i] := by
    have l := p.1.base_len
    simp [inflate,RawFrozenSuffixCopy.Lift,D,mapRow,sh,pin]
    all_goals omega
  rw [←h]
  exact ⟨inflate_valid p.1 v,stable_after_copy v s p.1.starts p.2⟩

theorem Legal.cap (p : Legal P) (eq : P.length+1=i) :
    Legal (P++capRows 0 1 2 i) := by
  let D := capRows 0 1 2 3
  have v : Valid (base++D) := valid_iff_syntax.mpr (by decide +kernel)
  have s : Stable (base++D) := stable_of_local (by decide +kernel)
  have h : inflate P D = P++capRows 0 1 2 i := by
    have l := p.1.base_len
    simp [inflate,RawFrozenSuffixCopy.Lift,D,mapRow,sh,capRows,tip,RawInitFourth.fourthAt]
    all_goals omega
  rw [←h]
  exact ⟨inflate_valid p.1 v,stable_after_copy v s p.1.starts p.2⟩


theorem Legal.after (p : Legal P) (eq : P.length+1=i) (m : ℕ) :
    Legal (P++pairs 0 1 i m) := by
  induction m with
  | zero => simpa [pairs] using p
  | succ m ih =>
    rw [Older.pairs_next,←List.append_assoc]
    exact ih.add_pair (by rw [List.length_append,pairs_len];omega)

theorem legal_pairs (k : ℕ) : Legal (firstRow++pairs 0 1 2 (k+1)) := by
  induction k with
  | zero => exact ⟨base_supported.valid,base_supported.stable⟩
  | succ k ih =>
    rw [Older.pairs_next,←List.append_assoc]
    exact ih.add_pair (by simp [firstRow];omega)

theorem legal_closed (k m : ℕ) : Legal (firstRow++closed 0 1 2 k m) := by
  rw [closed,←List.append_assoc,←List.append_assoc]
  have p := (legal_pairs k).add_root (i:=2+(k+1)) (by simp [firstRow];omega)
  exact p.after (by simp [firstRow];omega) m


def capped (S : Pat) : Pat :=
  (firstRow++S)++capRows 0 1 2 ((firstRow++S).length+1)

theorem pair_size {h b c : ℕ} {r : R} (z : r ∈ pairs h b c k) : r.1.length=4 := by
  simp only [pairs,List.mem_map] at z
  obtain ⟨_,_,rfl⟩ := z
  rfl

theorem supported_cap (p : Legal (firstRow++S))
    (shape : S=pairs 0 1 2 (k+1) ∨ S=closed 0 1 2 k m) : Supported (capped S) := by
  let i := (firstRow++S).length+1
  have hi : 2≤ i := by have := p.1.base_len;omega
  have u := p.cap rfl
  refine ⟨u.1,u.2,S++capRows 0 1 2 i,List.append_assoc ..,?_,fun d=>?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with old|new
    · rcases shape with rfl|rfl
      · rw [pair_size old];decide
      rw [closed] at old
      rcases List.mem_append.mp old with l|r'
      · rcases List.mem_append.mp l with l|l
        · rw [pair_size l];decide
        obtain rfl := List.mem_singleton.mp l
        simp [pin]
      rw [pair_size r'];decide
    simp [capRows] at new
    rcases new with rfl|rfl <;> simp [tip,RawInitFourth.fourthAt]
  have t := site_tail d
  have a : toSite d 0=d.h := rfl
  have b : toSite d 1=d.b := rfl
  have c : toSite d 2=d.c := rfl
  rw [tr_add, cap_map (t.after hi),a,b,c]
  have z := site_length d S
  rcases shape with rfl|rfl
  · rw [pairs_map _ _ _ _ t,a,b,c] at z ⊢
    exact cap_rich (m:=0) (rich_pairs d k) z (.inl rfl)
  rw [Older.closed_map _ _ _ _ _ t,a,b,c] at z ⊢
  exact cap_rich (rich_closed d k m) z (.inr rfl)

theorem capped_runs (k j : ℕ) :
    Ranked (CodexWidthBridge.narrow^[j] (capped (pairs 0 1 2 (k+1)))) :=
  ((supported_cap (k:=k) (m:=0) (legal_pairs k) (.inl rfl)).iterate j).ranked

theorem capped_closed (k m j : ℕ) :
    Ranked (CodexWidthBridge.narrow^[j] (capped (closed 0 1 2 k m))) :=
  ((supported_cap (k:=k) (m:=m) (legal_closed k m) (.inr rfl)).iterate j).ranked

#print axioms capped_runs
#print axioms capped_closed


/-! ## Width of terminal calls at a low cut -/

open RoadRank.FiveRows (call_iff)
open GeminiRankWidthFiveCompression (narrowRanks_add_omega_le)
open scoped Ordinal
variable {α : Ordinal.{0}} {t : R} {Q : Pat}

theorem suitable_high (v : Valid P) {r : R} (m : r ∈ P) (su : suitable r.1=true) :
    2 ≤ gapHi r := by
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp m
  have tag := v.rows a ha
  have st := tag.step
  unfold StepAllowed at st
  simp [suitable] at su
  have two : 2≤ P[a].2 := by omega
  have fit := tag.step_fits
  have inc := List.pairwise_iff_getElem.mp tag.increasing
  have s0 := inc 0 1 (by omega) (by omega) (by omega)
  have s1 := inc 1 P[a].2 (by omega) (by omega) (by omega)
  unfold gapHi
  rw [List.getD_eq_getElem _ _ (by omega)]
  omega

theorem copy_width (big : 2≤P.length) (v : Valid (P++[t]))
    (w : Width k P) (cp : copied (P++[t])=some Q) : Width k Q := by
  have tag : RowAt (P.length+1) t := by simpa using v.rows P.length (by simp)
  obtain ⟨_,D,rfl,_,desc⟩ := RawSeatedRoots.copied_desc big tag cp
  intro r m
  rcases List.mem_append.mp m with u|u
  · exact w _ u
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp u
  obtain ⟨h,row,img,eq⟩ := desc a ha
  rw [eq]
  change row.length ≤ k
  rw [←ap_length img]
  exact w _ (List.getElem_mem h)

/-- The last row may be wider than the whole prefix. No completion
can raise the width of the copied segment when the lower cut is ≤ 2. -/
theorem low_terminal (big : 2≤P.length) (v : Valid (P++[t])) (s : Stable (P++[t]))
    (w : Width k P) (low : cutLo t≤2)
    (cases' : Raw.case (P++[t])=.M ∨ Raw.case (P++[t])=.del)
    (r : HasRankRaw (P++[t]) α) : α ∈ narrowRanks k := by
  have vp : Valid P := by simpa using v.dropLast (by simp;omega)
  have sp := stable_prefix v s (List.prefix_append P [t])
  rcases cases' with ca|ca
  · have ne : copied (P++[t])≠none := by
      intro h
      simp [Raw.case,h] at ca
      split at ca <;> contradiction
    obtain ⟨Q,cp⟩ := Option.ne_none_iff_exists'.mp ne
    have actual : M (P++[t])=some Q := by
      apply Five.scheduled v sp cp
      intro e m su mv
      have mem : e∈P := List.mem_of_mem_drop (List.mem_of_mem_take m)
      exact False.elim ((suitable_high vp mem su).not_gt (mv.2.trans_le low))
    have step : StepR rawStep Q (P++[t]) := ⟨0,by rw [rawStep,ca];exact actual⟩
    exact ⟨Q,M_valid v actual,raw_stable v s step,copy_width big v w cp,
      (call_iff ca actual).mp r⟩
  refine ⟨P,vp,sp,w,?_⟩
  cases r with
  | zero h => rw [ca] at h;cases h
  | del _ p => simpa using p
  | succ h _ => rw [ca] at h;cases h
  | lim _ _ h _ _ => rw [ca] at h;cases h
  | trans h _ _ => rw [ca] at h;cases h

theorem fourth_narrow (p : Legal (firstRow++S)) (w : Width 5 S)
    (r : HasRankRaw (capped S) α) : α ∈ narrowRanks 5 := by
  let i := (firstRow++S).length+1
  let A := (firstRow++S)++[tip 0 1 2 i]
  let row := RawInitFourth.fourthAt 0 1 2 i
  have old := p.1.base_len
  have valid : Legal (A++[row]) := by
    unfold A
    rw [List.append_assoc]
    exact p.cap rfl
  have big : 2 ≤ A.length := by unfold A;rw [List.length_append];omega
  have wid : Width 5 A := by
    intro e m
    rcases List.mem_append.mp m with left|right
    · rcases List.mem_append.mp left with h|h
      · simp [firstRow] at h
        subst e
        decide
      exact w _ h
    obtain rfl := List.mem_singleton.mp right
    exact le_rfl
  have cl : Raw.case (A++[row])=.M ∨ Raw.case (A++[row])=.del := by
    cases cp : copied (A++[row]) with
    | none => right;rw [Raw.case,if_neg (by simp;omega),if_pos cp]
    | some Q => exact .inl (RawInitFourth.fourth_case big cp)
  apply low_terminal big valid.1 valid.2 wid (by exact le_rfl) cl
  unfold A
  rw [List.append_assoc]
  exact r


theorem below_five (p : Legal (firstRow++S))
    (shape : S=pairs 0 1 2 (k+1) ∨ S=closed 0 1 2 k m) :
    ∃ a, HasRankRaw (capped S) a ∧ a+ω ≤ narrowSup 5 := by
  obtain ⟨a,r⟩ := (supported_cap p shape).ranked
  refine ⟨a,r,narrowRanks_add_omega_le le_rfl (fourth_narrow p ?_ r)⟩
  intro e h
  rcases shape with rfl|rfl
  · rw [pair_size h];decide
  rw [closed] at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with u|u
    · rw [pair_size u];decide
    obtain rfl := List.mem_singleton.mp u
    exact le_rfl
  rw [pair_size h];decide

theorem runs_bound (k : ℕ) :
    ∃ a, HasRankRaw (capped (pairs 0 1 2 (k+1))) a ∧ a+ω ≤ narrowSup 5 :=
  below_five (k:=k) (m:=0) (legal_pairs k) (.inl rfl)

theorem closed_bound (k m : ℕ) :
    ∃ a, HasRankRaw (capped (closed 0 1 2 k m)) a ∧ a+ω ≤ narrowSup 5 :=
  below_five (k:=k) (m:=m) (legal_closed k m) (.inr rfl)

#print axioms low_terminal
#print axioms runs_bound
#print axioms closed_bound

end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.ThirdEntry.Inlet.Seven


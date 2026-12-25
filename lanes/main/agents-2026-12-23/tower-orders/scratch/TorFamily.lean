import TorNames
import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtOrd

/-!
# The family over all linear orders from the tower rule

`towerOrd n H`: the names over X are the diagrams of the tower rule over the critical names over X, with a point.

* `towerOrd_frame`: all laws of `OrdLaws` hold except that each name becomes a mark. `towerOrd_whole`: the support condition of a predilator.
* `towerOrd_reached`: only the marks become marks. `towerOrd_not_laws`: so the family does not have all laws, for every n. `towerOrd_least_fails`: the law
  "each relabelling is the least increasing map with its values on the names that become marks" fails, too.
* `towerOrd_keeps`: all relabellings and all words preserve and reflect both relations. `towerOrd_pair`: for n ≥ 1 a pair in the relation R₂ moves.
* `towerOrd_critical`: the critical names are the marks of the family. `towerOrd_wf`: the names over X are well-ordered iff the critical names over X are.
* `towered_into`: the names of `towered n H` below the end of the marks go into the names over ℕ, with order, relations, marks, omissions and words.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal
open Limit (skipEmb)
open RnDilatorIteratedCollapse (idEmb compEmb)
open Chain

universe u v

namespace Twr

variable (n : ℕ) (H : Leveled)

/-- The mark at the parameter x. -/
def markAt {X : Type u} [LinearOrder X] (x : X) : Pointed n X :=
  ⟨⟨bare n,fun _ => bare n⟩,.mark x,⟨{x},in_mark.mpr (Finset.mem_singleton_self x)⟩⟩

/-- The support of a value over the critical names. -/
noncomputable def footing {X : Type} [LinearOrder X] : Site n (Crit H X) → Finset X
  | .mid x _ => Limit.supp x
  | _ => ∅

/-- **The family**: diagrams of the tower rule, whose marks are the critical names over X. -/
noncomputable def towerOrd : OrdFamily.{0} where
  Name X _ := Pointed n (Crit H X)
  same x y := x.site = y.site
  below x y := x.site < y.site
  map p := Pointed.map (move H p)
  supp x := footing n H x.site
  fresh x y z := (¬ y.site < x.site ∧ z.site = x.site) ∨ (y.site < x.site ∧ z.site = y.site)
  mark k := markAt n ((ordCritical H).mark k)
  act c := Pointed.map (turn H c)

theorem footing_iff {X Y : Type} [LinearOrder X] [LinearOrder Y] (p q : X ↪o Y) (a : Site n (Crit H X)) :
    a.map (move H p) = a.map (move H q) ↔ ∀ x ∈ footing n H a, p x = q x := by
  rw [Site.map_supp]
  cases a with
  | mid x a =>
    refine Iff.trans ⟨fun h => h x rfl,?_⟩ ((ordCritical_laws H).supp_iff p q x)
    rintro h _ rfl
    exact h
  | _ => simp [Site.supp,footing]

variable {n} in
theorem mid_lt' {X : Type u} [LinearOrder X] (x y : X) : (Site.mid x 0 : Site n X) < Site.mid y 0 ↔ x < y := by
  simp [Site.lt_def,Site.enc,Prod.Lex.toLex_lt_toLex]

/-- **All laws over all linear orders hold, except that each name becomes a mark.** -/
theorem towerOrd_frame : OrdFrame H (towerOrd n H) where
  equiv _ _ := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  below_same {_ _ x y x' y'} h k l := by
    change x'.site < y'.site
    rw [← show x.site = x'.site from h,← show y.site = y'.site from k]
    exact l
  apart {_ _ x y} h l := (ne_of_lt (show x.site < y.site from l)) h
  linear x y := lt_trichotomy (Pointed.site x) (Pointed.site y)
  map_same p x y h := by
    change (Pointed.map (move H p) x).site = (Pointed.map (move H p) y).site
    rw [site_map,site_map,show Pointed.site x = Pointed.site y from h]
  map_below p x y := by
    change (Pointed.map (move H p) x).site < (Pointed.map (move H p) y).site ↔ _
    rw [site_map,site_map]
    exact Site.map_lt _ _ _
  map_id {X _} x := by
    change (Pointed.map (move H (idEmb X)) x).site = Pointed.site x
    rw [site_map]
    refine Eq.trans (congrArg (fun f => Site.map f (Pointed.site x)) (funext fun y => ?_)) (Site.map_id _)
    exact (ordCritical_laws H).map_id y
  map_comp q p x := by
    change (Pointed.map (move H (compEmb q p)) x).site = (Pointed.map (move H q) (Pointed.map (move H p) x)).site
    rw [site_map,site_map,site_map,← Site.map_comp]
    exact congrArg (fun f => Site.map f (Pointed.site x)) (funext fun y => (ordCritical_laws H).map_comp q p y)
  supp_iff p q x := by
    change (Pointed.map (move H p) x).site = (Pointed.map (move H q) x).site ↔ _
    rw [site_map,site_map]
    exact footing_iff n H p q _
  fresh_iff _ _ _ := Iff.rfl
  mark_below m k := (mid_lt' (X := Crit H ℕ) _ _).trans ((ordCritical_laws H).mark_below m k)
  mark_skip i k := congrArg (fun x => Site.mid x 0) ((ordCritical_laws H).mark_skip i k)
  mark_act c k := congrArg (fun x => Site.mid x 0) ((ordCritical_laws H).mark_act c k)
  act_same c x y h := by
    change (Pointed.map (turn H c) x).site = (Pointed.map (turn H c) y).site
    rw [site_map,site_map,show Pointed.site x = Pointed.site y from h]
  reuse i c x := by
    change (Pointed.map (move H (skipEmb i)) (Pointed.map (turn H c) x)).site =
      (Pointed.map (turn H _) (Pointed.map (move H (skipEmb i)) x)).site
    rw [site_map,site_map,site_map,site_map,← Site.map_comp,← Site.map_comp]
    exact congrArg (fun f => Site.map f (Pointed.site x)) (funext fun y => (ordCritical_laws H).reuse i c y)

/-- **The support condition of a predilator**: a name whose support lies in the range of p comes from there. -/
theorem towerOrd_whole : (towerOrd n H).Whole := by
  intro X Y _ _ p N h
  have f := site_fine N
  suffices k : ∃ s : Site n (Crit H X), s.Fine ∧ s.map (move H p) = N.site by
    obtain ⟨s,fs,e⟩ := k
    obtain ⟨M,rfl⟩ := fine_name fs
    exact ⟨M,(site_map _ _).trans e⟩
  have h : ∀ a ∈ footing n H N.site, a ∈ Set.range p := h
  revert f h
  cases N.site with
  | low a => exact fun f _ => ⟨.low a,f,rfl⟩
  | tail i => exact fun f _ => ⟨.tail i,f,rfl⟩
  | mid y a =>
    intro f h
    obtain ⟨x,e⟩ := ordCritical_whole H p y h
    exact ⟨.mid x a,f,congrArg (fun z => Site.mid z a) e⟩

/-- **The critical names are the marks of the family**: a natural embedding with all data. -/
theorem towerOrd_critical : OrdMap (ordCritical H) (towerOrd n H) (fun _ _ x => markAt n x) where
  same x y := ⟨fun h => (Site.mid.inj h).1,fun h => congrArg (fun x => Site.mid x 0) h⟩
  below {X _} x y := mid_lt' (X := Crit H X) x y
  map _ _ := rfl
  supp _ := rfl
  fresh {X _} x y z := by
    have eq (x y : Crit H X) : (Site.mid x 0 : Site n (Crit H X)) = Site.mid y 0 ↔ x = y :=
      ⟨fun h => (Site.mid.inj h).1,fun h => congrArg (fun x => Site.mid x 0) h⟩
    exact Iff.trans (or_congr (and_congr (not_congr (mid_lt' (X := Crit H X) y x)) (eq z x))
      (and_congr (mid_lt' (X := Crit H X) y x) (eq z y))) ((ordCritical_laws H).fresh_iff x y z).symm
  mark _ := rfl
  act _ _ := rfl

/-- **Only the marks become marks**, over any larger order. -/
theorem towerOrd_reached {X : Type} [LinearOrder X] (N : Pointed n (Crit H X)) :
    OrdReached (towerOrd n H) (X := X) N ↔ ∃ x, N.site = .mid x 0 := by
  constructor
  · rintro ⟨Y,_,r,q,k,h⟩
    have h' : (Pointed.map (move H r) N).site = (Pointed.map (move H q) (markAt n ((ordCritical H).mark k))).site := h
    rw [site_map,site_map] at h'
    revert h'
    cases N.site with
    | mid x a => intro h'; exact ⟨x,by rw [(Site.mid.inj h').2]⟩
    | _ => intro h'; exact absurd h' (by simp [Site.map,markAt,Pointed.site,site])
  · rintro ⟨x,e⟩
    obtain ⟨Y,_,p,q,k,h⟩ := (ordCritical_laws H).reached x
    refine ⟨Y,_,p,q,k,?_⟩
    change (Pointed.map (move H p) N).site = (Pointed.map (move H q) (markAt n ((ordCritical H).mark k))).site
    rw [site_map,site_map,e]
    exact congrArg (fun x => Site.mid x 0) h

/-- There is a name over ℕ that never becomes a mark, although the omission of 0 moves it. -/
theorem towerOrd_inner : ∃ N : Pointed n (Crit H ℕ), ¬ OrdReached (towerOrd n H) (X := ℕ) N ∧
    ¬ (towerOrd n H).same ((towerOrd n H).map (skipEmb 0) N) N := by
  have one : (1 : Ordinal.{0}) < block n := by simpa using one_add_block (block_pos n)
  obtain ⟨N,e⟩ := fine_name (X := Crit H ℕ) (s := .mid ((ordCritical H).mark 0) 1) one
  refine ⟨N,fun h => ?_,fun h => ?_⟩
  · obtain ⟨x,k⟩ := (towerOrd_reached n H N).mp h
    rw [e] at k; exact one_ne_zero (Site.mid.inj k).2
  · have h' : (Pointed.map (move H (skipEmb 0)) N).site = N.site := h
    rw [site_map,e] at h'
    have k : (ordCritical H).map (skipEmb 0) ((ordCritical H).mark 0) = (ordCritical H).mark 0 := (Site.mid.inj h').1
    have k' := (((ordCritical_laws H).mark_skip 0 0).symm.trans k : (ordCritical H).mark (slot H 0 0) = (ordCritical H).mark 0)
    exact (ordCritical_laws H).apart k'.symm (((ordCritical_laws H).mark_below 0 (slot H 0 0)).mpr (slot_zero 0))

/-- **So the family does not have all laws**, for every n. -/
theorem towerOrd_not_laws : ¬ OrdLaws H (towerOrd n H) := by
  intro T
  obtain ⟨N,h,-⟩ := towerOrd_inner n H
  exact h (((ordLaws_iff_ordFrame H _).mp T).2 ℕ N)

/-- **All relabellings and all words preserve and reflect both relations.** -/
theorem towerOrd_keeps {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) (x y : Pointed n (Crit H X)) (c : Code)
    (a b : Pointed n (Crit H ℕ)) :
    ((Pointed.site ((towerOrd n H).map p x)).one (Pointed.site ((towerOrd n H).map p y)) ↔ x.site.one y.site) ∧
    ((Pointed.site ((towerOrd n H).map p x)).two (Pointed.site ((towerOrd n H).map p y)) ↔ x.site.two y.site) ∧
    ((Pointed.site ((towerOrd n H).act c a)).one (Pointed.site ((towerOrd n H).act c b)) ↔ a.site.one b.site) ∧
    ((Pointed.site ((towerOrd n H).act c a)).two (Pointed.site ((towerOrd n H).act c b)) ↔ a.site.two b.site) := by
  change ((Pointed.map (move H p) x).site.one (Pointed.map (move H p) y).site ↔ _) ∧
    ((Pointed.map (move H p) x).site.two (Pointed.map (move H p) y).site ↔ _) ∧
    ((Pointed.map (turn H c) a).site.one (Pointed.map (turn H c) b).site ↔ _) ∧
    ((Pointed.map (turn H c) a).site.two (Pointed.map (turn H c) b).site ↔ _)
  rw [site_map,site_map,site_map,site_map]
  exact ⟨Site.one_map _ _ _,Site.two_map _ _ _,Site.one_map _ _ _,Site.two_map _ _ _⟩

/-- **For n ≥ 1 a pair in the relation R₂ moves**: behind each critical name x there are two names in the relation R₂, and a relabelling that moves x moves
both, to a pair in the relation R₂. -/
theorem towerOrd_pair (p : 0 < n) {X : Type} [LinearOrder X] (x : Crit H X) : ∃ a b : Pointed n (Crit H X),
    a.site < b.site ∧ a.site.two b.site ∧ ∀ q : X ↪o X, (ordCritical H).map q x ≠ x →
      ¬ (towerOrd n H).same ((towerOrd n H).map q a) a ∧ ¬ (towerOrd n H).same ((towerOrd n H).map q b) b := by
  let D : Tower n (Crit H X) := ⟨bare n,fun _ => pair n p⟩
  have ha : (.inner x 0 : Spot n (Crit H X)) ∈ (pict D {x}).U := in_inner.mpr ⟨Finset.mem_singleton_self x,by simp [D,pair]⟩
  have hb : (.inner x 1 : Spot n (Crit H X)) ∈ (pict D {x}).U := in_inner.mpr ⟨Finset.mem_singleton_self x,by simp [D,pair]⟩
  refine ⟨⟨D,_,_,ha⟩,⟨D,_,_,hb⟩,site_lt ha hb (by simp),(site_rel ha hb).2.mpr ⟨rfl,by change (0 : ℚ) ≤ 1; norm_num⟩,fun q m => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have h' := (site_map (move H q) ⟨D,_,_,ha⟩).symm.trans h
    exact m (Site.mid.inj h').1
  · have h' := (site_map (move H q) ⟨D,_,_,hb⟩).symm.trans h
    exact m (Site.mid.inj h').1

/-- Over ℕ the omission of 0 moves both points of such a pair. -/
theorem towerOrd_pair_moves (p : 0 < n) : ∃ a b : Pointed n (Crit H ℕ), a.site < b.site ∧ a.site.two b.site ∧
    ¬ (towerOrd n H).same ((towerOrd n H).map (skipEmb 0) a) a ∧ ¬ (towerOrd n H).same ((towerOrd n H).map (skipEmb 0) b) b := by
  obtain ⟨a,b,l,t,m⟩ := towerOrd_pair n H p (X := ℕ) ((ordCritical H).mark 0)
  refine ⟨a,b,l,t,m (skipEmb 0) fun k => ?_⟩
  have k' := (((ordCritical_laws H).mark_skip 0 0).symm.trans k : (ordCritical H).mark (slot H 0 0) = (ordCritical H).mark 0)
  exact (ordCritical_laws H).apart k'.symm (((ordCritical_laws H).mark_below 0 (slot H 0 0)).mpr (slot_zero 0))

/-- **The names over X are well-ordered iff the critical names over X are.** -/
theorem towerOrd_wf (X : Type) [LinearOrder X] : WellFounded ((towerOrd n H).below (X := X)) ↔ WellFounded ((ordCritical H).below (X := X)) := by
  constructor
  · intro h
    exact Subrelation.wf (fun {x y} l => ((towerOrd_critical n H).below x y).mpr l) (InvImage.wf (fun x : Crit H X => markAt n x) h)
  · intro h
    haveI : WellFoundedLT (Crit H X) := ⟨h⟩
    exact InvImage.wf Pointed.site (wellFounded_lt (α := Site n (Crit H X)))

/-- **Over each well-order the names are well-ordered iff the critical predilator is a dilator.** -/
theorem towerOrd_dilator : (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFounded ((towerOrd n H).below (X := X))) ↔
    ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFounded ((ordCritical H).below (X := X)) :=
  forall_congr' fun X => forall_congr' fun _ => forall_congr' fun _ => towerOrd_wf n H X

/-- **The law of least relabellings fails over all orders**: over the empty order there is no mark, and the end chain can be moved down. -/
theorem towerOrd_least_fails : ¬ OrdLeast (towerOrd n H) := by
  intro h
  haveI := crit_empty H
  let p : Empty ↪o ℕ := ⟨⟨Empty.elim,fun a => a.elim⟩,fun {a} => a.elim⟩
  let k : Site n (Crit H Empty) → Site n (Crit H ℕ) := fun
    | .low a => .low a
    | .mid x _ => (IsEmpty.false x).elim
    | .tail i => if i = 0 then .mid ((ordCritical H).mark 0) 0 else .tail (i - 1)
  have fine (N : Pointed n (Crit H Empty)) : (k N.site).Fine := by
    have f := site_fine N
    revert f
    cases N.site with
    | low a => exact id
    | mid x _ => exact (IsEmpty.false x).elim
    | tail i =>
      intro _
      by_cases e : i = 0
      · simp only [k,if_pos e]; exact block_pos n
      · simp only [k,if_neg e]; trivial
  choose g hg using fun N => fine_name (fine N)
  obtain ⟨N,hN⟩ := fine_name (X := Crit H Empty) (s := (.tail 0 : Site n _)) trivial
  have sub {i j : Fin (n+2)} (hi : i ≠ 0) (l : i < j) : i - 1 < j - 1 := by
    have hj : j ≠ 0 := fun e => by rw [e] at l; exact absurd l (Fin.not_lt_zero i)
    rw [Fin.lt_def,Fin.val_sub_one_of_ne_zero hi,Fin.val_sub_one_of_ne_zero hj]
    have := Fin.lt_def.mp l
    have : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
    omega
  refine h (X := Empty) (Y := ℕ) p g ?_ ?_ N ?_
  · intro x y l
    change (g x).site < (g y).site
    have l : Pointed.site x < Pointed.site y := l
    rw [hg,hg]
    revert l
    generalize Pointed.site x = s
    generalize Pointed.site y = t
    intro l
    cases s with
    | mid x _ => exact (IsEmpty.false x).elim
    | low a =>
      cases t with
      | mid x _ => exact (IsEmpty.false x).elim
      | low b => simpa [k,Site.lt_def,Site.enc] using l
      | tail j => by_cases e : j = 0 <;> simp [k,e,Site.lt_def,Site.enc]
    | tail i =>
      cases t with
      | mid x _ => exact (IsEmpty.false x).elim
      | low b => simp [Site.lt_def,Site.enc] at l
      | tail j =>
        have l : i < j := by simpa [Site.lt_def,Site.enc] using l
        have hj : j ≠ 0 := fun e => by rw [e] at l; exact absurd l (Fin.not_lt_zero i)
        by_cases e : i = 0
        · simp [k,e,hj,Site.lt_def,Site.enc]
        · have := sub e l
          simpa [k,e,hj,Site.lt_def,Site.enc] using this
  · intro x r
    obtain ⟨c,-⟩ := (towerOrd_reached n H x).mp r
    exact (IsEmpty.false c).elim
  · change (g N).site < (Pointed.map (move H p) N).site
    rw [hg,site_map,hN]
    simp [k,Site.map,Site.lt_def,Site.enc]

/-! ### The names over ℕ and the action `towered` -/

/-- The marks as critical names over ℕ. -/
noncomputable def marksIn : ℕ ↪o Crit H ℕ :=
  OrderEmbedding.ofStrictMono (fun k => ((ordCritical H).mark k : Crit H ℕ)) fun a b l => ((ordCritical_laws H).mark_below a b).mpr l

/-- Below the end of the marks. -/
def BelowEnd (p : PointedPattern) : Prop := ∃ k, p.iota < post n k

/-- **The names of `towered n H` below the end of the marks go into the names over ℕ of the family**, with equality, order, both relations, marks,
omissions and words. (Whether the map is onto the names that are no end points is the question whether each critical name over ℕ is a mark; nothing is
claimed about it.) -/
theorem towered_into : ∃ f : PointedPattern → Pointed n (Crit H ℕ),
    (∀ p q, BelowEnd n p → BelowEnd n q → ((f p).site = (f q).site ↔ p.iota = q.iota) ∧ ((f p).site < (f q).site ↔ p.iota < q.iota) ∧
      ((f p).site.one (f q).site ↔ R1 p.iota q.iota) ∧ ((f p).site.two (f q).site ↔ R2 p.iota q.iota)) ∧
    (∀ k, (towerOrd n H).same (f ((towered n H).mark k)) ((towerOrd n H).mark k)) ∧
    (∀ i p, BelowEnd n p → (towerOrd n H).same (f ((towered n H).skip i p)) ((towerOrd n H).map (skipEmb i) (f p))) ∧
    ∀ c p, BelowEnd n p → (towerOrd n H).same (f ((towered n H).act c p)) ((towerOrd n H).act c (f p)) := by
  classical
  have ex (p : PointedPattern) : ∃ N : Pointed n ℕ, BelowEnd n p → N.site.ord = p.iota := by
    by_cases h : BelowEnd n p
    · obtain ⟨N,e⟩ := (ord_onto p.iota).mpr (Or.inl h); exact ⟨N,fun _ => e⟩
    · exact ⟨markAt n 0,fun h' => (h h').elim⟩
  choose g hg using ex
  have up (p : PointedPattern) (h : ℕ ↪o ℕ) (hp : BelowEnd n p) : ∃ k, shove n h p.iota < post n k := by
    obtain ⟨k,l⟩ := hp
    exact ⟨h k,by rw [← show shove n h (post n k) = post n (h k) from go_mark (post_mono n) k]; exact shove_mono (n := n) h.strictMono l⟩
  -- a move of the marks
  have move_eq (p q : PointedPattern) (h : ℕ ↪o ℕ) (t : Crit H ℕ ↪o Crit H ℕ) (hp : BelowEnd n p) (e : q.iota = shove n h p.iota)
      (ht : ∀ k, t (marksIn H k) = marksIn H (h k)) : ((g q).map (marksIn H)).site = (((g p).map (marksIn H)).map t).site := by
    have hq : BelowEnd n q := by obtain ⟨k,l⟩ := up p h hp; exact ⟨k,e ▸ l⟩
    have s : (g q).site = ((g p).map h).site := (ord_rel _ _).1.mpr (by rw [hg q hq,ord_map,hg p hp,e])
    rw [site_map,s,site_map,site_map,site_map,← Site.map_comp,← Site.map_comp]
    exact congrArg (fun f => Site.map f (g p).site) (funext fun k => (ht k).symm)
  refine ⟨fun p => (g p).map (marksIn H),fun p q hp hq => ?_,fun k => ?_,fun i p hp => ?_,fun c p hp => ?_⟩
  · have r := ord_rel (g p) (g q)
    rw [hg p hp,hg q hq] at r
    beta_reduce
    rw [site_map,site_map]
    exact ⟨Iff.trans ⟨Site.map_inj _,congrArg _⟩ r.1,(Site.map_lt _ _ _).trans r.2.1,(Site.one_map _ _ _).trans r.2.2.1,
      (Site.two_map _ _ _).trans r.2.2.2⟩
  · have e := towered_mark n H k
    have s : (g ((towered n H).mark k)).site = (markAt n k).site := (ord_rel _ _).1.mpr (by
      rw [hg _ ⟨k+1,by rw [e]; exact post_mono n (Nat.lt_succ_self k)⟩,e]; exact (add_zero _).symm)
    change ((g ((towered n H).mark k)).map (marksIn H)).site = (markAt (X := Crit H ℕ) n ((ordCritical H).mark k)).site
    rw [site_map,s]; rfl
  · exact move_eq p _ (OrderEmbedding.ofStrictMono _ (slot_mono H i)) (move H (skipEmb i)) hp (towered_skip n H i p)
      fun k => (ordCritical_laws H).mark_skip i k
  · exact move_eq p _ (OrderEmbedding.ofStrictMono _ (point_mono c)) (turn H c) hp (towered_act n H c p)
      fun k => (ordCritical_laws H).mark_act c k

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_frame
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_whole
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_least_fails
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_pair
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towered_into

import LogicUnity.CrossRepo.RawAffineTransient

/-! Arbitrary support-restricted reattachment of completion-free raw tails.
The external sources of an internal child are inherited from the parent. -/
namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

abbrev R := Row × ℕ
abbrev A := Acc (StepR rawStep)
def hd (r : R) := r.1.headD 0
def src (r : R) := if hd r < 3 then fromEnd r.1 3 else cutLo r

def Nice (r : R) : Prop :=
  (∃ i j, r=([0,1,2,i,j],2)) ∨ (∃ p i j, 3≤p ∧ r=([0,1,2,p,i,j],3)) ∨
  (3≤hd r ∧ suitable r.1=false)

def Clean (P : Pat) : Prop := ∀ r∈P, 3≤fromEnd r.1 2 → Nice r

theorem clean_pre {P Q : Pat} (c : Clean Q) (h : P<+:Q) : Clean P :=
  fun r hr => c r (h.subset hr)

theorem clean_app {P V : Pat} (c : Clean P) (a : ∀ r∈V, Nice r) : Clean (P++V) := by
  intro r hr h
  rcases List.mem_append.mp hr with u|v
  · exact c _ u h
  · exact a _ v

theorem clean_tail {P V : Pat} (v : Valid (P++V)) (c : Clean (P++V)) (p : 2≤P.length) :
    ∀ r∈V, Nice r := by
  intro r hr
  apply c r (List.mem_append_right _ hr)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  have e := (v.rows (P.length+i) (by simp [hi])).own
  rw [List.getElem_append_right (by omega)] at e
  simp only [Nat.add_sub_cancel_left] at e
  omega

theorem clean_stable {P : Pat} (v : Valid P) (c : Clean P) : Stable P := by
  intro D r hr su
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  have u := suitable_after_base v hi su
  have o := (v.rows _ hi).own
  have nice := c _ hr (by omega)
  obtain ⟨T,e⟩ := v.starts.trans (List.prefix_append P D)
  have b : (P++D).getD 1 ([],0)=([0,1,2,3],1) := by rw [←e]; rfl
  generalize P[i]=t at nice su ⊢
  rcases nice with ⟨i,j,rfl⟩|⟨p,i,j,_,rfl⟩|h
  · apply triv_of_predecessor (r:=([0,1,2,i,j],2)) (Nat.lt_succ_self 1)
    change fromEnd ((P++D).getD 1 ([],0)).1 3 ≤ 1
    rw [b]; decide
  · simp [suitable] at su
  · simp [h.2] at su

theorem end_mem {s : Row} {k : ℕ} (a : 0<k) (b : k≤s.length) : fromEnd s k∈s := by
  rw [fromEnd,List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem head_mem {r : R} {n : ℕ} (h : RowAt n r) : hd r∈r.1 := by
  have := h.nontrivial
  rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

def OnRows (S : ℕ→Prop) (V : Pat) := ∀ r∈V, ∀ x∈r.1, S x

structure Ren (n m : ℕ) (S : ℕ→Prop) (f : ℕ→ℕ) : Prop where
  baseLen : 2≤n
  le : n≤m
  small : ∀ x, x≤2 → S x
  fix : ∀ x, x≤2 → f x=x
  high : ∀ x, n<x → S x
  shift : ∀ x, n<x → f x=x+(m-n)
  lt : ∀ {x y}, S x → S y → x<y → f x<f y

variable {n m : ℕ} {S : ℕ→Prop} {f : ℕ→ℕ} {r : R}

theorem Ren.low (F : Ren n m S f) {x : ℕ} (s : S x) (a : x≤n) : f x≤m := by
  have := F.lt s (F.high (n+1) (by omega)) (by omega)
  rw [F.shift (n+1) (by omega)] at this
  have := F.le
  omega

theorem Ren.big (F : Ren n m S f) {x : ℕ} (s : S x) (a : 3≤x) : 3≤f x := by
  have := F.lt (F.small 2 le_rfl) s (by omega)
  rw [F.fix _ le_rfl] at this
  omega

theorem Ren.cmp (F : Ren n m S f) {x y : ℕ} (a : S x) (b : S y) :
    f x<f y ↔ x<y := by
  refine ⟨fun h => ?_, F.lt a b⟩
  rcases lt_trichotomy x y with h'|h'|h'
  · exact h'
  · subst y; omega
  · have := F.lt b a h'; omega

theorem Ren.get (F : Ren n m S f) (s : Row) (i : ℕ) :
    (s.map f).getD i 0=f (s.getD i 0) := by
  conv_lhs => rw [←F.fix 0 (by decide)]
  rw [List.getD_map]

theorem Ren.last (F : Ren n m S f) (s : Row) (i : ℕ) :
    fromEnd (s.map f) i=f (fromEnd s i) := by
  simp only [fromEnd,List.length_map,F.get]

theorem Ren.head (F : Ren n m S f) (t : R) : hd (mapRow f t)=f (hd t) := by
  simp only [hd,mapRow,head_getD,F.get]

theorem Ren.nice (F : Ren n m S f) (g : Nice r) (s : ∀ x∈r.1,S x) :
    Nice (mapRow f r) := by
  rcases g with ⟨i,j,rfl⟩|⟨p,i,j,h,rfl⟩|h
  · exact .inl ⟨f i,f j,by simp [mapRow,F.fix]⟩
  · exact .inr (.inl ⟨f p,f i,f j,F.big (s _ (by simp)) h,by simp [mapRow,F.fix]⟩)
  · have sm : S (hd r) := by
      have := h.1
      unfold hd at *
      cases e : r.1 with
      | nil => simp [e] at this
      | cons a l => exact s a (by simp [e])
    exact .inr (.inr ⟨by rw [F.head]; exact F.big sm h.1,
      by simpa only [mapRow,suitable,List.length_map] using h.2⟩)

theorem Ren.src (F : Ren n m S f) (t : R) (s : S (hd t)) :
    AstraA8.src (mapRow f t)=f (AstraA8.src t) := by
  unfold AstraA8.src
  rw [F.head]
  by_cases b : hd t<3
  · rw [F.fix _ (by omega),if_pos b,if_pos b]; exact F.last _ _
  · rw [if_neg (not_lt.mpr (F.big s (by omega))),if_neg b]; exact F.last _ _

theorem Ren.idx (F : Ren n m S f) {x : ℕ} (a : S x) (t : Row) (s : ∀ y∈t,S y) :
    (t.map f).idxOf (f x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    by_cases e : y=x
    · subst y; simp
    have u := s y (by simp)
    have ne : f y≠f x := by
      rcases lt_or_gt_of_ne e with h|h
      · exact (F.lt u a h).ne
      · exact (F.lt a u h).ne'
    simp only [List.map_cons,List.idxOf_cons_ne _ e,List.idxOf_cons_ne _ ne,
      ih (fun z hz=>s z (by simp [hz]))]

theorem Ren.entry (F : Ren n m S f) {i : ℕ} (t : RowAt i r)
    (s : ∀ y∈r.1,S y) (inside : n<cutLo r) {x : ℕ} (a : S x) :
    apEntry (r.1.map f) r.2 (f x)=(apEntry r.1 r.2 x).map f := by
  have fit := t.step_fits
  have o := t.own
  have b := cuts t
  have l := F.le
  have h : (r.1.map f).headD 0=f (r.1.headD 0) := F.head r
  have mem : f x ∈ r.1.map f ↔ x∈r.1 := by
    refine ⟨fun e=>?_,List.mem_map_of_mem⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.mp e
    rcases lt_trichotomy y x with u|u|u
    · exact absurd e (F.lt (s _ hy) a u).ne
    · rwa [←u]
    · exact absurd e (F.lt a (s _ hy) u).ne'
  have ch := F.cmp (s _ (end_mem (k:=r.2+1) (by omega) (by omega))) a
  have cl := F.cmp a (s _ (end_mem (k:=r.2+2) (by omega) fit))
  have hh : f x<f (r.1.headD 0) ↔ x<r.1.headD 0 := F.cmp a (s _ (head_mem t))
  unfold apEntry
  simp only [F.last,h,ch,cl,hh,mem,F.idx a r.1 s,F.get]
  split_ifs <;> try rfl
  simp only [Option.map_some,Option.some.injEq]
  unfold cutLo cutHi at *
  rw [F.shift _ (by omega),F.shift x (by omega),F.shift (fromEnd r.1 (r.2+2)) inside,
    F.shift _ (by omega)]
  omega

/-- Extend the partial copy function affinely above the source. -/
def act (t : R) (x : ℕ) :=
  if x<cutLo t then (apEntry t.1 t.2 x).getD 0 else x+(fromEnd t.1 2-cutLo t)

def Dom (t : R) (x : ℕ) := x<cutLo t → ∃ y, apEntry t.1 t.2 x=some y

theorem act_eq {i x y : ℕ} (t : RowAt i r) (e : apEntry r.1 r.2 x=some y) :
    act r x=y := by
  unfold act
  split
  · rw [e]; rfl
  · have up : x≤cutHi r := by
      by_contra! bad
      unfold apEntry at e
      erw [if_pos bad] at e
      contradiction
    have lo : cutLo r≤x := by omega
    rw [entry_affine t.increasing t.step_fits lo up,t.own] at e
    have := cuts t
    rw [t.own]
    change some (i+x-cutLo r)=_ at e
    have eq := Option.some.inj e
    omega

theorem act_ren {i : ℕ} (t : RowAt i r) (h : 3≤hd r) :
    Ren (cutLo r-1) (i-1) (Dom r) (act r) := by
  have ha : hd r≤cutLo r := head_le_cut t.increasing t.step_fits
  have bd := cuts t
  have sm : ∀ x, x≤2 → apEntry r.1 r.2 x=some x := by
    intro x hx
    unfold apEntry
    erw [if_neg (show ¬cutHi r<x by omega),if_pos (show x<hd r by omega)]
  have defn : ∀ x, Dom r x → x≤cutLo r → apEntry r.1 r.2 x=some (act r x) := by
    intro x d le
    have e : ∃ y, apEntry r.1 r.2 x=some y := by
      rcases lt_or_eq_of_le le with l|l
      · exact d l
      · exact ⟨_,entry_affine t.increasing t.step_fits l.ge (le.trans bd.1.le)⟩
    obtain ⟨y,e⟩ := e
    rwa [act_eq t e]
  have shf : ∀ x, cutLo r≤x → act r x=x+(i-cutLo r) := by
    intro x u; rw [act,if_neg (not_lt.mpr u),t.own]
  refine ⟨by omega,by omega,fun x hx _=>⟨x,sm x hx⟩,fun x hx=>act_eq t (sm x hx),
    fun x hx u=>by omega,fun x hx=>by rw [shf x (by omega)]; omega,?_⟩
  intro x y dx dy xy
  by_cases u : y≤cutLo r
  · exact apEntry_strict t.increasing t.step_pos t.step_fits xy
      (defn x dx (by omega)) (defn y dy u)
  rw [shf y (by omega)]
  by_cases v : cutLo r≤x
  · rw [shf x v]; omega
  have l := apEntry_strict t.increasing t.step_pos t.step_fits (lt_of_not_ge v)
    (defn x dx (by omega)) (defn (cutLo r) (fun e=>by omega) le_rfl)
  rw [shf _ le_rfl] at l
  omega

/-- A moved entry never lands below the lower cut. -/
theorem act_band {i x : ℕ} (t : RowAt i r) (d : Dom r x) (a : hd r≤x) :
    cutLo r≤act r x := by
  by_cases low : x<cutLo r
  · obtain ⟨y,e⟩ := d low
    have bd := cuts t
    rw [act_eq t e]
    unfold apEntry at e
    erw [if_neg (show ¬cutHi r<x by omega),if_neg (not_lt.mpr a),if_pos low] at e
    split at e
    · rename_i mem
      have u := List.idxOf_lt_length_of_mem mem
      have fit := t.step_fits
      have j : r.1.length-(r.2+2)<r.1.length := by omega
      have lt : r.1.idxOf x < r.1.length-(r.2+2) := by
        have cmp : r.1[r.1.idxOf x] < r.1[r.1.length-(r.2+2)] := by
          rw [List.getElem_idxOf,←List.getD_eq_getElem _ _ j]
          exact low
        by_contra! b
        rcases b.eq_or_lt with z|z
        · exact cmp.ne (by congr 1; omega)
        · exact (List.pairwise_iff_getElem.mp t.increasing _ _ j u z).asymm cmp
      have k : r.1.idxOf x+r.2<r.1.length := by omega
      have st := t.step
      have le : r.1.length-(r.2+2)≤r.1.idxOf x+r.2 := by unfold StepAllowed at st; omega
      rw [List.getD_eq_getElem _ _ k] at e
      rw [cutLo,fromEnd,List.getD_eq_getElem _ _ j,←Option.some.inj e]
      rcases le.eq_or_lt with z|z
      · exact le_of_eq (by congr 1)
      · exact (List.pairwise_iff_getElem.mp t.increasing _ _ j k z).le
    · contradiction
  · rw [act,if_neg low]; omega

theorem external {i x b : ℕ} (t : RowAt i r) (a : b<cutLo r) (d : Dom r x)
    (u : act r x≤b) : act r x=x ∧ x<hd r := by
  have l : x<hd r := by
    by_contra! h
    have := act_band t d h
    omega
  have bd := cuts t
  have hc : hd r≤cutLo r := head_le_cut t.increasing t.step_fits
  refine ⟨act_eq t ?_,l⟩
  unfold apEntry
  erw [if_neg (show ¬cutHi r<x by omega),if_pos l]

def Fits (t : R) (B : Pat) := ∀ r∈B, ∀ x∈r.1, ∃ y, apEntry t.1 t.2 x=some y

theorem opt_forall {α β : Type} {g : α→Option β} {v : List α} {w : List β}
    (e : optMap g v=some w) : ∀ x∈v, ∃ y,g x=some y := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have rel := optMap_rel _ e
  exact ⟨_,rel.get hj (by rw [←rel.length_eq]; exact hj)⟩

theorem copied_form {Z : Pat} (v : Valid (Z++[r])) (h : 3≤hd r) :
    copied (Z++[r])=(optMap (remap r) (spanRows Z r)).map (Z++·) := by
  have t := rowAt_last v
  have hc : hd r≤cutLo r := head_le_cut t.increasing t.step_fits
  have b := cuts t
  have fit := t.step_fits
  obtain ⟨a,l⟩ := r
  rw [copied_concat (by omega)]
  change (if a.length<l+2 ∨ cutLo (a,l)<1 then none else
    (optMap (remap (a,l)) (spanRows (Z++[(a,l)]) (a,l))).map ((Z++[(a,l)]).dropLast++·))=_
  change l+2≤a.length at fit
  rw [if_neg (by omega),span_snoc (by omega) b.1 b.2,List.dropLast_concat]

theorem fits_of_copy {Z : Pat} (v : Valid (Z++[r])) (h : 3≤hd r)
    (e : copied (Z++[r])≠none) : Fits r (spanRows Z r) := by
  rw [copied_form v h] at e
  cases a : optMap (remap r) (spanRows Z r) with
  | none => simp [a] at e
  | some W =>
    intro t ht
    obtain ⟨u,hu⟩ := opt_forall a t ht
    obtain ⟨z,hz,_⟩ := Option.map_eq_some_iff.mp hu
    unfold ap at hz
    split at hz
    · contradiction
    exact opt_forall hz

theorem copied_of_fits {Z : Pat} (v : Valid (Z++[r])) (h : 3≤hd r)
    (a : Fits r (spanRows Z r)) :
    copied (Z++[r])=some (Z++(spanRows Z r).map (mapRow (act r))) := by
  rw [copied_form v h]
  have t := rowAt_last v
  have pos : 3≤cutLo r := h.trans (head_le_cut t.increasing t.step_fits)
  have fit := t.step_fits
  have e : optMap (remap r) (spanRows Z r)=some ((spanRows Z r).map (mapRow (act r))) := by
    apply optMap_eq_map
    intro q hq
    unfold remap ap
    erw [if_neg (show ¬(r.1.length<r.2+2 ∨ cutLo r=0) by omega)]
    rw [optMap_eq_map (g:=act r) (by
      intro x hx
      obtain ⟨y,hy⟩ := a q hq x hx
      rwa [act_eq t hy])]
    rfl
  rw [e]; rfl

theorem src_mem {i : ℕ} (t : RowAt i r) : src r∈r.1 := by
  unfold src
  split
  · exact end_mem (by decide) t.nontrivial
  · exact end_mem (by omega) t.step_fits

theorem hd_src {i : ℕ} (t : RowAt i r) : hd r ≤ src r := by
  unfold src
  split
  · exact head_le_cut (l:=1) t.increasing t.nontrivial
  · exact head_le_cut t.increasing t.step_fits

theorem row_mem {P : Pat} (v : Valid P) (h : r∈P) : ∃ i, RowAt i r := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  exact ⟨_,v.rows _ hi⟩

theorem sub_span {B : Pat} (h : r∈spanRows B t) : r∈B :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem nice_span {Z : Pat} (v : Valid Z) (c : Clean Z) (a : 3≤cutLo r) :
    ∀ t∈spanRows Z r, Nice t := by
  intro t ht
  apply c _ (sub_span ht)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ht
  obtain ⟨j,e⟩ := span_get i hi
  rw [e,(v.rows _ j).own]
  omega

theorem Fits.dom {B : Pat} (h : Fits r B) : OnRows (Dom r) B :=
  fun t ht x hx _ => h t ht x hx

theorem clean_copied {Z : Pat} (v : Valid (Z++[r])) (c : Clean Z)
    (a : 3≤hd r) (b : Fits r (spanRows Z r)) :
    Clean (Z++(spanRows Z r).map (mapRow (act r))) := by
  have t := rowAt_last v
  have l : 3≤cutLo r := a.trans (head_le_cut t.increasing t.step_fits)
  have bd := cuts t
  have vz : Valid Z := by
    simpa using v.dropLast (by simp; omega)
  apply clean_app c
  intro q hq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  exact (act_ren t a).nice (nice_span vz c l u hu) (b.dom u hu)

theorem high_case {Z : Pat} (v : Valid (Z++[r])) (a : 3≤hd r)
    (b : Fits r (spanRows Z r)) : Raw.case (Z++[r])=.M := by
  have t := rowAt_last v
  have l : 3≤cutLo r := a.trans (head_le_cut t.increasing t.step_fits)
  have bd := cuts t
  have ne : r.1.take 3≠[0,1,2] := by
    intro e
    unfold hd at a
    cases h : r.1 <;> simp [h] at a e
    omega
  unfold Raw.case
  rw [if_neg (by simp; omega),copied_of_fits v a b,if_neg (by simp)]
  obtain ⟨s,k⟩ := r
  rw [kind_concat (by omega)]
  simp only at ne
  simp [ne]

theorem m_run {Z : Pat} (v : Valid (Z++[r])) (c : Clean Z) (a : 3≤hd r)
    (b : Fits r (spanRows Z r)) :
    M (Z++[r])=some (Z++(spanRows Z r).map (mapRow (act r))) := by
  have e := copied_of_fits v a b
  apply M_of_triv e
  simpa only [List.append_nil] using
    clean_stable (copied_valid v e) (clean_copied v c a b) []

/-- Retain the arity, step and all parameters through the source. -/
abbrev Stamp := ℕ × ℕ × Row
def stamp (r : R) : Stamp := (r.1.length,r.2,r.1.filter (fun x=>decide (x≤src r)))

theorem stamp_fixed {p q : ℕ} {T : ℕ→Prop} {g : ℕ→ℕ} (G : Ren p q T g)
    {i : ℕ} (t : RowAt i r) (d : ∀ x∈r.1,T x)
    (ext : ∀ x,T x→g x≤n→g x=x) (lo : g (src r)≤n) : stamp (mapRow g r)=stamp r := by
  have eq : ∀ L : Row, (∀ x∈L,T x) →
      (L.map g).filter (fun x=>decide (x≤g (src r)))=L.filter (fun x=>decide (x≤src r)) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro u
      have dx := u x (by simp)
      have cmp : g x≤g (src r) ↔ x≤src r := by
        rw [←not_lt,←not_lt,G.cmp (d _ (src_mem t)) dx]
      simp only [List.map_cons,List.filter_cons,ih (fun y hy=>u _ (by simp [hy])),cmp]
      by_cases h : x≤src r
      · simp [h,ext x dx ((cmp.mpr h).trans lo)]
      · simp [h]
  unfold stamp
  rw [G.src r (d _ (head_mem t))]
  exact Prod.ext (List.length_map g) (Prod.ext rfl (eq _ d))

/-- S controls the domain of the map, E the possible external exits. -/
def Mark (n : ℕ) (S : ℕ→Prop) (E : ℕ→ℕ→Stamp→Prop) (V : Pat) :=
  OnRows S V ∧ ∀ t∈V, src t≤n → E (src t) (hd t) (stamp t)

variable {E : ℕ→ℕ→Stamp→Prop} {B V : Pat}

theorem Mark.sub (u : Mark n S E V) (a : B⊆V) : Mark n S E B :=
  ⟨fun _ h=>u.1 _ (a h),fun _ h=>u.2 _ (a h)⟩

theorem Mark.app (u : Mark n S E V) (v : Mark n S E B) : Mark n S E (V++B) := by
  constructor <;> intro t h <;> rcases List.mem_append.mp h with h|h
  · exact u.1 _ h
  · exact v.1 _ h
  · exact u.2 _ h
  · exact v.2 _ h

theorem Mark.move (F : Ren n m S f) (u : Mark n S E B) {p q : ℕ}
    {T : ℕ→Prop} {g : ℕ→ℕ} (G : Ren p q T g)
    (d : OnRows T B) (v : ∀ t∈B,∃ i,RowAt i t)
    (ext : ∀ x,T x→g x≤n→g x=x) : Mark n S E (B.map (mapRow g)) := by
  constructor
  · intro t ht y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    by_cases l : g x≤n
    · rw [ext _ (d _ hr _ hx) l]
      exact u.1 _ hr _ hx
    exact F.high _ (by omega)
  · intro t ht h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,hi⟩ := v _ hr
    have s := d _ hr _ (head_mem hi)
    rw [G.src r s] at h ⊢
    have frozen := stamp_fixed G hi (d _ hr) ext h
    have e := ext _ (d _ hr _ (src_mem hi)) h
    rw [e] at h
    have hh := hd_src hi
    have l : g (hd r)≤n := by
      rcases hh.eq_or_lt with h'|h'
      · rw [h',e]; exact h
      · have := G.lt s (d _ hr _ (src_mem hi)) h'; omega
    rw [G.head,ext _ s l,e,frozen]
    exact u.2 _ hr h

theorem shift_ren {p : ℕ} (a : 3≤p) (d : ℕ) :
    Ren (p-1) (p-1+d) (fun _=>True) (sh p d) :=
  ⟨by omega,by omega,fun _ _=>trivial,fun x h=>if_pos (by omega),fun _ _=>trivial,
    fun x h=>by unfold sh; split <;> omega,fun _ _ lt=>shift_mono _ _ lt⟩

theorem Mark.blocks (F : Ren n m S f) (u : Mark n S E B) (p : ℕ) (a : n<p)
    (v : ∀ t∈B,∃ i,RowAt i t) (k : ℕ) : Mark n S E (RawTransientClosure.copies p B k) := by
  have := F.baseLen
  induction k with
  | zero => exact ⟨fun _ h=>by simp [RawTransientClosure.copies] at h,fun _ h=>by simp [RawTransientClosure.copies] at h⟩
  | succ k ih =>
    apply ih.app
    apply u.move F (shift_ren (by omega : 3≤p) _) (fun _ _ _ _=>trivial) v
    intro x _ h
    unfold sh at h ⊢; split_ifs at * <;> omega

theorem Ren.blocks (F : Ren n m S f) (s : OnRows S B) (p : ℕ) (a : n<p) (k : ℕ) :
    RawTransientClosure.copies (f p) (B.map (mapRow f)) k=(RawTransientClosure.copies p B k).map (mapRow f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [RawTransientClosure.copies,ih,List.map_append,List.map_map,List.length_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply,sh,F.cmp (s _ hr _ hx) (F.high p a)]
    split
    · rfl
    · rw [F.shift x (by omega), F.shift (x+_) (by omega)]; omega

variable {H K : Pat}

theorem Ren.drop (F : Ren H.length K.length S f) {p : ℕ} (l : H.length<p) (V : Pat) :
    (K++V.map (mapRow f)).drop (f p-1)=((H++V).drop (p-1)).map (mapRow f) := by
  have := F.le
  rw [F.shift _ l,List.drop_append,List.drop_of_length_le (by omega),List.nil_append,
    List.drop_append,List.drop_of_length_le (show H.length≤p-1 by omega),List.nil_append,List.map_drop]
  congr 1
  omega

theorem Ren.span (F : Ren H.length K.length S f) {i : ℕ} (t : RowAt i r)
    (l : H.length<cutLo r) (V : Pat) :
    spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f) := by
  have b := cuts t
  have lo : cutLo (mapRow f r)=f (cutLo r) := F.last _ _
  have hi : cutHi (mapRow f r)=f (cutHi r) := F.last _ _
  rw [spanRows,lo,hi,F.drop l,spanRows,List.map_take,F.shift _ l,F.shift (cutHi r) (by omega)]
  congr 1
  omega

theorem Ren.mirror (F : Ren H.length K.length S f)
    (v : Valid (H++V++[r])) (s : OnRows S (V++[r]))
    (l : H.length<cutLo r)
    (b : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r))) :
    Fits r (spanRows (H++V) r) ∧
    (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f) := by
  have t := rowAt_last v
  rw [F.span t l] at b ⊢
  have ok : ∀ q∈spanRows (H++V) r, ∀ x∈q.1,
      ∃ y, apEntry r.1 r.2 x=some y ∧ apEntry (r.1.map f) r.2 (f x)=some (f y) := by
    intro q hq x hx
    have sub : q∈V := by
      unfold spanRows at hq
      rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append] at hq
      exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
    obtain ⟨z,hz⟩ := b _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hx)
    change apEntry (r.1.map f) r.2 (f x)=_ at hz
    have e := F.entry t (s r (by simp)) l (s q (by simp [sub]) x hx)
    rw [e] at hz
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨y,hy,by rw [e,hy]; rfl⟩
  refine ⟨fun q hq x hx=>by obtain ⟨y,e,_⟩ := ok q hq x hx; exact ⟨y,e⟩,?_⟩
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x hx
  obtain ⟨y,hy,hy'⟩ := ok q hq x hx
  simp only [Function.comp_apply]
  rw [act_eq t hy]
  have ta : RowAt ((H++V).length+1+(K.length-H.length)) (mapRow f r) := by
    have sup := s r (by simp)
    refine ⟨?_,by simpa [mapRow] using t.nontrivial,?_,?_,by simpa [mapRow] using t.step⟩
    · rw [Increasing,mapRow,List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hx hy lt=>F.lt (sup _ hx) (sup _ hy) lt) t.increasing
    · change fromEnd (r.1.map f) 2=_
      rw [F.last,t.own,F.shift _ (by simp)]
    · change fromEnd (r.1.map f) 1=_
      rw [F.last,t.next,F.shift _ (by simp; omega)]; omega
  exact act_eq ta hy'

theorem clean_blocks {W : Pat} (c : Clean (H++W)) (v : Valid (H++W))
    {p : ℕ} (a : 3≤p) (l : H.length+1=p) (k : ℕ) :
    Clean (H++RawTransientClosure.copies p W k) := by
  have cw := clean_tail v c (by omega)
  apply clean_app (clean_pre c (List.prefix_append ..))
  induction k with
  | zero => simp [RawTransientClosure.copies]
  | succ k ih =>
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact ih _ h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact (shift_ren a _).nice (cw _ hu) (fun _ _=>trivial)

theorem tail_drop {p : ℕ} (a : H.length<p) (V : Pat) :
    (H++V).drop (p-1) ⊆ V := by
  rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append]
  exact fun _ h=>List.mem_of_mem_drop h

theorem lay {p : ℕ} (a : H.length<p) (V : Pat) (k : ℕ) :
    (H++V).take (p-1)++RawTransientClosure.copies p ((H++V).drop (p-1)) k =
    H++(V.take (p-1-H.length)++RawTransientClosure.copies p ((H++V).drop (p-1)) k) := by
  rw [List.take_append,List.take_of_length_le (by omega),List.append_assoc]

theorem Ren.lay (F : Ren H.length K.length S f) (s : OnRows S V) {p : ℕ} (a : H.length<p)
    (k : ℕ) :
    (K++V.map (mapRow f)).take (f p-1)++
      RawTransientClosure.copies (f p) ((K++V.map (mapRow f)).drop (f p-1)) k =
    K++(V.take (p-1-H.length)++RawTransientClosure.copies p ((H++V).drop (p-1)) k).map
      (mapRow f) := by
  have u : K.length<f p := by rw [F.shift p a]; have := F.le; omega
  have e : f p-1-K.length=p-1-H.length := by rw [F.shift p a]; have := F.le; omega
  rw [AstraA8.lay u,e,←List.map_take,F.drop a,F.blocks (fun _ h=>s _ (tail_drop a V h)) p a,
    List.map_append]

theorem node_run {Z : Pat} {p i j : ℕ} (a : 3≤p)
    (v : Valid (Z++[([0,1,2,p,i,j],3)])) (k : ℕ) :
    p≤Z.length ∧ rawStep (Z++[([0,1,2,p,i,j],3)]) k=
      some (Z.take (p-1)++RawTransientClosure.copies p (Z.drop (p-1)) (2^(k+1))) := by
  have r := rowAt_last v
  have e : i=Z.length+1 := r.own
  have e' : j=Z.length+1+1 := r.next
  have b : p < i := (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp (List.pairwise_cons.mp r.increasing).2).2).2).1 i (by simp)
  have same : (([0,1,2,p,i,j] : Row),3)=nodeRow p (Z.length+1) := by
    simp [nodeRow,show p≠0 by omega,e,e']
  rw [same] at v ⊢
  exact ⟨by omega,node_step v a (by omega) k⟩

theorem root_case {Z : Pat} {i j : ℕ} (b : base<+:Z) :
    Raw.case (Z++[([0,1,2,i,j],2)])≠.M ∧ Raw.case (Z++[([0,1,2,i,j],2)])≠.limit := by
  have l : 2≤Z.length := b.length_le
  unfold Raw.case
  rw [kind_concat (by omega)]
  simp
  split_ifs <;> simp

structure Closed (D : Pat→Prop) : Prop where
  pre : ∀ {P Q}, D Q → P<+:Q → base<+:P → D P
  step : ∀ {P Q}, D P → StepR rawStep Q P → D Q

def Bad (D : Pat→Prop) (p b : ℕ) :=
  ∃ Z t, Valid Z ∧ Valid (Z++[t]) ∧ Clean (Z++[t]) ∧ D (Z++[t]) ∧
    A Z ∧ ¬ A (Z++[t]) ∧ src t=p ∧ hd t=b

theorem earlier {X Y : Pat} (v : Valid X) (c : Clean X) (a : A X)
    (b : base<+:Y) (e : Y<+:X) (l : Y.length<X.length) :
    TransGen (StepR rawStep) Y X := by
  have h := complete_proper_prefix_strict v (clean_stable v c) ((ranked_iff_acc v).mpr a)
    b.length_le l
  obtain ⟨T,rfl⟩ := e
  rwa [List.take_left] at h

theorem acc_pre {X Y : Pat} (v : Valid X) (c : Clean X) (a : A X)
    (b : base<+:Y) (e : Y<+:X) : A Y := by
  rcases e.length_le.eq_or_lt with h|h
  · obtain ⟨T,rfl⟩ := e
    simp at h
    simpa [h] using a
  · exact acc_transGen_iff.mp ((acc_transGen_iff.mpr a).inv (earlier v c a b e h))

/-- Restrict the obstruction to a given tape. Prefix passage here is
an extra relation, since we have no rank hypothesis on the tape. -/
inductive Below (P : Pat) : Pat→Prop
  | self : Below P P
  | pre {Y Z} : Below P Y → Z<+:Y → base<+:Z → Below P Z
  | step {Y Z} : Below P Y → StepR rawStep Z Y → Below P Z

/-- The failing terminal still lies over K. Before transport it is a
ranked extension of H bearing the original external row signature. -/
def Follow (D : Pat→Prop) (H K V : Pat) (S : ℕ→Prop) (f : ℕ→ℕ) (p b : ℕ) (sig : Stamp) :=
  ∃ B t, src t=p ∧ hd t=b ∧ stamp t=sig ∧
    OnRows S (B++[t]) ∧ RawLiteralReach.Reaches (H++V) (H++B++[t]) ∧
    Valid (H++B++[t]) ∧ Clean (H++B++[t]) ∧ A (H++B++[t]) ∧
    let W := K++B.map (mapRow f)
    let q := mapRow f t
    src q=f p ∧ hd q=f b ∧ Valid W ∧ Valid (W++[q]) ∧ Clean (W++[q]) ∧ D (W++[q]) ∧
      Below (K++V.map (mapRow f)) (W++[q]) ∧ A W ∧ ¬ A (W++[q])

theorem Follow.bad {D : Pat→Prop} {p b : ℕ} {sig : Stamp}
    (h : Follow D H K V S f p b sig) : Bad D (f p) (f b) := by
  obtain ⟨B,t,_,_,_,_,_,_,_,_,se,he,vw,vq,cq,dq,_,a,nok⟩ := h
  exact ⟨_,_,vw,vq,cq,dq,a,nok,se,he⟩

set_option maxHeartbeats 1800000 in
/-- Reattach with any partial increasing renaming. Only external
(source,head) pairs actually present in the tail require closure. -/
theorem attach_exact {D : Pat→Prop} (cl : Closed D) (F : Ren H.length K.length S f)
    (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (exits : ∀ p b sig, E p b sig → ¬ Follow D H K V S f p b sig)
    (vx : Valid (H++V)) (cx : Clean (H++V)) (ax : A (H++V)) (u : Mark H.length S E V)
    (vy : Valid (K++V.map (mapRow f))) (cy : Clean (K++V.map (mapRow f)))
    (dy : D (K++V.map (mapRow f))) : A (K++V.map (mapRow f)) := by
  have aux : ∀ X, Acc (TransGen (StepR rawStep)) X → ∀ W, X=H++W →
      Valid X → Clean X → Mark H.length S E W →
      Valid (K++W.map (mapRow f)) → Clean (K++W.map (mapRow f)) →
      D (K++W.map (mapRow f)) → RawLiteralReach.Reaches (H++V) X →
      Below (K++V.map (mapRow f)) (K++W.map (mapRow f)) → A (K++W.map (mapRow f)) := by
    intro X hX
    induction hX with
    | intro X h ih =>
      intro W e v c mark w g d path lower
      have ac : A X := acc_transGen_iff.mp (.intro X h)
      rcases nil_or_last W with rfl|⟨B,t,rfl⟩
      · simpa using ak
      rw [←List.append_assoc] at e
      subst X
      rw [List.map_append,List.map_singleton,←List.append_assoc] at w g d lower ⊢
      have hp := bh.trans (List.prefix_append H B)
      have kp := bk.trans (List.prefix_append K (B.map (mapRow f)))
      have vp := v.prefix hp (List.prefix_append ..)
      have wp := w.prefix kp (List.prefix_append ..)
      have cp := clean_pre c (List.prefix_append (H++B) [t])
      have gp := clean_pre g (List.prefix_append (K++B.map (mapRow f)) [mapRow f t])
      have mb : Mark H.length S E B := mark.sub (List.subset_append_left ..)
      have pref := earlier v c ac hp (List.prefix_append ..) (by simp)
      have pre := ih _ pref B rfl vp cp mb wp gp (cl.pre d (List.prefix_append ..) kp)
        (path.trans pref.to_reflTransGen) (lower.pre (List.prefix_append ..) kp)
      have rt := rowAt_last v
      have st := mark.1 t (by simp)
      have shd := st _ (head_mem rt)
      by_cases out : src t≤H.length
      · by_contra bad
        apply exits _ _ _ (mark.2 t (by simp) out)
        exact ⟨B,t,rfl,rfl,rfl,mark.1,path,v,c,ac,F.src t shd,F.head t,wp,w,g,d,lower,pre,bad⟩
      have nice := c t (by simp) (by rw [rt.own]; have := vp.base_len; omega)
      refine Acc.intro _ ?_
      rintro Z ⟨k,hz⟩
      have vz := raw_call_valid w hz
      have dz := cl.step d ⟨k,hz⟩
      have down := lower.step ⟨k,hz⟩
      rcases nice with ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|⟨a,_⟩
      · change ¬ 2≤H.length at out
        exact absurd bh.length_le out
      · change ¬ p≤H.length at out
        have l : H.length<p := by omega
        have ps := st p (by simp)
        obtain ⟨le,run⟩ := node_run pa v k
        have nt : mapRow f (([0,1,2,p,i,j] : Row),3)=([0,1,2,f p,f i,f j],3) := by
          simp [mapRow,F.fix]
        rw [nt] at w hz
        have rt' := (node_run (F.big ps pa) w k).2
        rw [F.lay mb.1 l] at rt'
        rw [rt'] at hz
        cases hz
        rw [lay l] at run
        have vin := raw_call_valid v run
        have gl : K.length<f p := by rw [F.shift p l]; have := F.le; omega
        have le' := (node_run (F.big ps pa) w k).1
        have copied_clean : ∀ P : Pat, Valid P → Clean P → ∀ q,3≤q → q≤P.length →
            Clean (P.take (q-1)++RawTransientClosure.copies q (P.drop (q-1)) (2^(k+1))) := by
          intro P vp cp q qa qb
          exact clean_blocks (by rw [List.take_append_drop]; exact cp)
            (by rw [List.take_append_drop]; exact vp) qa (by rw [List.length_take]; omega) _
        have cg := copied_clean _ wp gp _ (F.big ps pa) le'
        rw [F.lay mb.1 l] at cg
        have ci := copied_clean _ vp cp _ pa le
        rw [lay l] at ci
        refine ih _ (.single ⟨k,run⟩) _ rfl vin ci ?_ vz cg dz (path.trans (.call ⟨k,run⟩)) down
        exact (mb.sub (fun _ h=>List.mem_of_mem_take h)).app
          ((mb.sub (tail_drop l B)).blocks F p l
            (fun _ h=>row_mem vp (List.mem_of_mem_drop h)) _)
      · rw [src,if_neg (not_lt.mpr a)] at out
        have l : H.length<cutLo t := by omega
        have ha := F.big shd a
        by_cases fail : copied (K++B.map (mapRow f)++[mapRow f t])=none
        · have cs : Raw.case (K++B.map (mapRow f)++[mapRow f t])=.del := by
            unfold Raw.case
            rw [if_neg (by have := bk.length_le; change 2≤K.length at this; simp; omega),if_pos fail]
          rw [step_del cs hz,List.dropLast_concat]
          exact pre
        rw [←F.head] at ha
        have fit := fits_of_copy w ha fail
        obtain ⟨orig,same⟩ := F.mirror v mark.1 l fit
        have e := step_M (high_case w ha fit) (m_run w gp ha fit) hz
        rw [same,List.append_assoc,←List.map_append] at e
        subst Z
        have run : rawStep (H++B++[t]) 0=
            some (H++(B++(spanRows (H++B) t).map (mapRow (act t)))) := by
          simp only [rawStep,high_case v a orig,if_pos,m_run v cp a orig]; rw [List.append_assoc]
        have ci := clean_copied v cp a orig
        rw [List.append_assoc] at ci
        have cg := clean_copied w gp ha fit
        rw [same,List.append_assoc,←List.map_append] at cg
        refine ih _ (.single ⟨0,run⟩) _ rfl (raw_call_valid v run) ci ?_ vz cg dz
          (path.trans (.call ⟨0,run⟩)) down
        have sub : spanRows (H++B) t ⊆ B :=
          fun _ h=>tail_drop l B (List.mem_of_mem_take h)
        exact mb.app ((mb.sub sub).move F (act_ren rt a) orig.dom
          (fun _ h=>row_mem vp (sub_span h)) (fun _ dx z=>(external rt l dx z).1))
  exact aux _ (acc_transGen_iff.mpr ax) V rfl vx cx u vy cy dy (.refl _) .self

theorem attach {D : Pat→Prop} {E : ℕ→ℕ→Prop} (cl : Closed D) (F : Ren H.length K.length S f)
    (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (exits : ∀ p b, E p b → ¬ Bad D (f p) (f b))
    (vx : Valid (H++V)) (cx : Clean (H++V)) (ax : A (H++V))
    (u : Mark H.length S (fun p b _=>E p b) V)
    (vy : Valid (K++V.map (mapRow f))) (cy : Clean (K++V.map (mapRow f)))
    (dy : D (K++V.map (mapRow f))) : A (K++V.map (mapRow f)) :=
  attach_exact cl F bh bk ak (fun p b _ e h=>exits p b e h.bad) vx cx ax u vy cy dy

#print axioms attach_exact
#print axioms attach
end LogicUnity.Lanes.AstraA8

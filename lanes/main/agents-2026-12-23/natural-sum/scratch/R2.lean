import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt
import LogicUnity.CrossRepo.RoadCrossRootOpsNsum
import LogicUnity.CrossRepo.RoadCrossRootOpsLongest
import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
import LogicUnity.CrossRepo.RoadCrossRootOpsHardy

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open RawFrozenSuffixCopy RawIsolatedProduct

section
variable {P Q : Pat} {i j : ℕ}
variable {x y z u v w a b : O}

theorem hsum_left (h : u < x) : hsum u y < hsum x y := (hsum_le_iff.mp le_rfl).1 u h
theorem hsum_right (h : v < y) : hsum x v < hsum x y := (hsum_le_iff.mp le_rfl).2 v h
theorem hsum_mono (h : u ≤ x) (k : v ≤ y) : hsum u v ≤ hsum x y := by
  refine le_trans (b:=hsum x v) ?_ ?_
  · rcases h.eq_or_lt with rfl|h
    exacts [le_rfl,(hsum_left h).le]
  · rcases k.eq_or_lt with rfl|k
    exacts [le_rfl,(hsum_right k).le]

/-- Below a natural sum. -/
theorem lt_hsum : z < hsum x y ↔ (∃ u < x, z ≤ hsum u y) ∨ ∃ v < y, z ≤ hsum x v := by
  rw [← not_le,hsum_le_iff]; push Not
  constructor
  · intro h
    by_cases k : ∀ u < x, hsum u y < z
    · exact .inr (h k)
    · push Not at k; exact .inl k
  · rintro (⟨u,l,e⟩|h) k
    · exact absurd (k u l) (not_lt.mpr e)
    · exact h

theorem hsum_comm (x y : O) : hsum x y = hsum y x := by
  induction x using WellFoundedLT.induction generalizing y with
  | ind x ih =>
    induction y using WellFoundedLT.induction with
    | ind y jh =>
      refine eq_of_forall_ge_iff fun z => ?_
      rw [hsum_le_iff,hsum_le_iff,and_comm]
      exact and_congr (forall₂_congr fun v l => by rw [jh v l]) (forall₂_congr fun u l => by rw [ih u l])

theorem hsum_zero (x : O) : hsum x 0 = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_ge_iff fun z => ?_
    rw [hsum_le_iff]
    constructor
    · rintro ⟨h,-⟩; exact le_of_forall_lt fun u l => by have := h u l; rwa [ih u l] at this
    · exact fun h => ⟨fun u l => by rw [ih u l]; exact l.trans_le h,fun v l => absurd l (not_lt.mpr zero_le)⟩
theorem zero_hsum (x : O) : hsum 0 x = x := by rw [hsum_comm,hsum_zero]

theorem hsum_assoc (x y z : O) : hsum (hsum x y) z = hsum x (hsum y z) := by
  induction x using WellFoundedLT.induction generalizing y z with
  | ind x ih =>
  induction y using WellFoundedLT.induction generalizing z with
  | ind y jh =>
  induction z using WellFoundedLT.induction with
  | ind z kh =>
    apply le_antisymm
    · refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => by rw [kh v l]; exact hsum_right (hsum_right l)⟩
      rcases lt_hsum.mp l with ⟨a,l,e⟩|⟨a,l,e⟩
      · exact (hsum_mono e le_rfl).trans_lt (by rw [ih a l]; exact hsum_left l)
      · exact (hsum_mono e le_rfl).trans_lt (by rw [jh a l]; exact hsum_right (hsum_left l))
    · refine hsum_le_iff.mpr ⟨fun u l => by rw [← ih u l]; exact hsum_left (hsum_left l),fun v l => ?_⟩
      rcases lt_hsum.mp l with ⟨a,l,e⟩|⟨a,l,e⟩
      · exact (hsum_mono le_rfl e).trans_lt (by rw [← jh a l]; exact hsum_left (hsum_right l))
      · exact (hsum_mono le_rfl e).trans_lt (by rw [← kh a l]; exact hsum_right l)

theorem hsum_one (x : O) : hsum x 1 = x+1 := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_ge_iff fun z => ?_
    rw [hsum_le_iff,Order.add_one_le_iff]
    constructor
    · rintro ⟨-,h⟩; have := h 0 zero_lt_one; rwa [hsum_zero] at this
    · refine fun h => ⟨fun u l => by rw [ih u l]; exact (Order.add_one_le_of_lt l).trans_lt h,fun v l => ?_⟩
      obtain rfl := Order.lt_one_iff.mp l
      rwa [hsum_zero]

/-- Digits at `ω^d` add, as an upper bound, if the ordinals below `ω^d` are closed. -/
theorem hsum_digits (cl : ∀ r s : O, r < ω^w → s < ω^w → hsum r s < ω^w) : ∀ (x y : O) (m n : ℕ) (r s : O), r < ω^w → s < ω^w →
    x = ω^w*(m:O)+r → y = ω^w*(n:O)+s → hsum x y ≤ ω^w*((m+n : ℕ):O)+hsum r s := by
  have pp : (0:O) < ω^w := Ordinal.opow_pos _ omega0_pos
  have lower : ∀ (m : ℕ) (r u : O), r < ω^w → u < ω^w*(m:O)+r → ∃ (m' : ℕ) (r' : O), r' < ω^w ∧ u = ω^w*(m':O)+r' ∧ (m' < m ∨ m' = m ∧ r' < r) := by
    intro m r u hr hu
    have q : u/ω^w < ω := by
      refine (Ordinal.lt_mul_iff_div_lt pp.ne').mp (hu.trans ?_)
      calc ω^w*(m:O)+r < ω^w*(m:O)+ω^w := by gcongr
        _ = ω^w*((m+1 : ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
        _ < ω^w*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) pp
    obtain ⟨m',e⟩ := lt_omega0.mp q
    have d := Ordinal.div_add_mod u (ω^w)
    rw [e] at d
    refine ⟨m',u%ω^w,Ordinal.mod_lt _ pp.ne',d.symm,?_⟩
    rcases lt_trichotomy m' m with h|h|h
    · exact .inl h
    · subst h; rw [← d] at hu; exact .inr ⟨rfl,by simpa using hu⟩
    · exfalso
      have : ω^w*((m+1 : ℕ):O) ≤ u := by
        rw [← d]
        exact (mul_le_mul_right (by exact_mod_cast h) _).trans le_self_add
      rw [Nat.cast_succ,mul_add_one] at this
      exact absurd (this.trans_lt hu) (not_lt.mpr (by gcongr))
  have up : ∀ (m m' n : ℕ) (r r' s : O), r < ω^w → r' < ω^w → s < ω^w → (m' < m ∨ m' = m ∧ r' < r) →
      ω^w*((m'+n : ℕ):O)+hsum r' s < ω^w*((m+n : ℕ):O)+hsum r s := by
    intro m m' n r r' s _ hr' hs h
    rcases h with h|⟨rfl,h⟩
    · calc _ < ω^w*((m'+n : ℕ):O)+ω^w := by gcongr; exact cl _ _ hr' hs
        _ = ω^w*((m'+n+1 : ℕ):O) := by rw [Nat.cast_succ (m'+n),mul_add_one]
        _ ≤ ω^w*((m+n : ℕ):O) := mul_le_mul_right (by exact_mod_cast (by omega)) _
        _ ≤ _ := le_self_add
    · gcongr; exact hsum_left h
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  intro y
  induction y using WellFoundedLT.induction with
  | ind y jh =>
    intro m n r s hr hs ex ey
    refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => ?_⟩
    · obtain ⟨m',r',h',e,c⟩ := lower m r u hr (ex ▸ l)
      exact (ih u l y m' n r' s h' hs e ey).trans_lt (up m m' n r r' s hr h' hs c)
    · obtain ⟨n',s',h',e,c⟩ := lower n s v hs (ey ▸ l)
      have := up n n' m s s' r hs h' hr c
      rw [hsum_comm s' r,hsum_comm s r,Nat.add_comm n' m,Nat.add_comm n m] at this
      exact (jh v l m n' r s' hr h' ex e).trans_lt this

/-- **The ordinals below a power of ω are closed under the natural sum.** -/
theorem hsum_pow (e : O) : ∀ x y : O, x < ω^e → y < ω^e → hsum x y < ω^e := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro x y hx hy
    by_cases z : e = 0
    · subst z
      rw [opow_zero,Order.lt_one_iff] at hx hy ⊢
      subst hx hy; exact hsum_zero 0
    obtain ⟨c,hc,m,hm⟩ := (lt_omega0_opow z).mp hx
    obtain ⟨d,hd,n,hn⟩ := (lt_omega0_opow z).mp hy
    have g : max c d < e := max_lt hc hd
    have p1 := hm.trans_le (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_left c d)) (m:O))
    have p2 := hn.trans_le (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_right c d)) (n:O))
    have q := hsum_digits (ih _ g) _ _ m n 0 0 (Ordinal.opow_pos _ omega0_pos) (Ordinal.opow_pos _ omega0_pos) rfl rfl
    rw [hsum_zero,add_zero,add_zero,add_zero] at q
    refine ((hsum_mono p1.le p2.le).trans q).trans_lt ?_
    exact (lt_omega0_opow z).mpr ⟨max c d,g,m+n+1,mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self _) (Ordinal.opow_pos _ omega0_pos)⟩

instance : LeftCommutative hsum := ⟨fun a b c => by rw [← hsum_assoc,hsum_comm a b,hsum_assoc]⟩

/-- **The natural sum of finitely many ordinals.** -/
noncomputable def msum (s : Multiset O) : O := s.foldr hsum 0

theorem msum_zero : msum 0 = 0 := rfl
theorem msum_cons (x : O) (s : Multiset O) : msum (x ::ₘ s) = hsum x (msum s) := Multiset.foldr_cons _ _ _ _
theorem msum_one (x : O) : msum {x} = x := by rw [← Multiset.cons_zero,msum_cons,msum_zero,hsum_zero]
theorem msum_add (s t : Multiset O) : msum (s+t) = hsum (msum s) (msum t) := by
  induction s using Multiset.induction with
  | empty => rw [zero_add,msum_zero,zero_hsum]
  | cons x s ih => rw [Multiset.cons_add,msum_cons,msum_cons,ih,hsum_assoc]

/-- Below a power of ω: finitely many summands below it. -/
theorem msum_lt_pow (e : O) (s : Multiset O) (h : ∀ x ∈ s, x < ω^e) : msum s < ω^e := by
  induction s using Multiset.induction with
  | empty => exact Ordinal.opow_pos _ omega0_pos
  | cons x s ih =>
    rw [msum_cons]
    exact hsum_pow e _ _ (h x (Multiset.mem_cons_self _ _)) (ih fun y m => h y (Multiset.mem_cons_of_mem m))

theorem replicate_ge (x : O) (n : ℕ) : x*(n:O) ≤ msum (Multiset.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ,msum_cons,hsum_comm,Nat.cast_succ,mul_add_one]
    refine (add_le_add_left ih x).trans ?_
    have : ∀ y z : O, y+z ≤ hsum y z := by
      intro y z
      induction z using WellFoundedLT.induction with
      | ind z jh =>
        refine le_of_forall_lt fun c l => ?_
        rcases lt_or_ge c y with g|g
        · exact g.trans_le ((hsum_zero y).symm.le.trans (hsum_mono le_rfl zero_le))
        · obtain ⟨d,rfl⟩ := exists_add_of_le g
          have l := (add_lt_add_iff_left y).mp l
          exact (jh d l).trans_lt (hsum_right l)
    exact this _ _
/-! ## Ranks of relations -/
universe u₁
variable {S T : Type}

/-- **How a rank is found.** `f` falls at every step from a point of `C`, the steps stay in `C`, and below `f p` every ordinal is reached by one step. Then `f` is the rank:
the supremum of the successors of the ranks after one step (`Acc.rank_eq`). -/
theorem rank_of {r : S → S → Prop} {C : S → Prop} {f : S → O} (cl : ∀ {p q}, C p → r q p → C q) (lt : ∀ {p q}, C p → r q p → f q < f p)
    (co : ∀ {p z}, C p → z < f p → ∃ q, r q p ∧ z ≤ f q) (p : S) (h : C p) : ∃ a : Acc r p, a.rank = f p := by
  have key : ∀ x p, C p → f p = x → ∃ a : Acc r p, a.rank = f p := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro p h e
      have g : ∀ q, r q p → ∃ a : Acc r q, a.rank = f q := fun q s => ih (f q) (e ▸ lt h s) q (cl h s) rfl
      have a : Acc r p := ⟨p,fun q s => (g q s).1⟩
      refine ⟨a,le_antisymm ?_ (le_of_forall_lt fun z l => ?_)⟩
      · rw [a.rank_eq]
        refine Ordinal.iSup_le fun ⟨q,s⟩ => Order.succ_le_of_lt ?_
        obtain ⟨b,k⟩ := g q s
        exact k.trans_lt (lt h s)
      · obtain ⟨q,s,l⟩ := co h l
        obtain ⟨b,k⟩ := g q s
        exact (l.trans k.symm.le).trans_lt (Acc.rank_lt_of_rel a s)
  exact key _ p h rfl

/-- The rank by calls has the two properties of `rank_of`, on the accessible points. -/
noncomputable def accR (r : S → S → Prop) (p : S) : O := open Classical in if h : Acc r p then h.rank else 0
theorem accR_eq {r : S → S → Prop} (h : Acc r p) : accR r p = h.rank := dif_pos h
theorem accR_lt {r : S → S → Prop} (h : Acc r p) (s : r q p) : accR r q < accR r p := by
  rw [accR_eq h,accR_eq (h.inv s)]; exact Acc.rank_lt_of_rel h s
theorem accR_co {r : S → S → Prop} (h : Acc r p) (l : z < accR r p) : ∃ q, r q p ∧ z ≤ accR r q := by
  rw [accR_eq h,h.rank_eq] at l
  obtain ⟨⟨q,s⟩,l⟩ := Ordinal.lt_iSup_iff.mp l
  exact ⟨q,s,by rw [accR_eq (h.inv s)]; exact Order.lt_succ_iff.mp l⟩

/-- **One step of a pair**: one step of the left or of the right component. -/
inductive PairR (r : S → S → Prop) (s : T → T → Prop) : S × T → S × T → Prop
  | left {p p' : S} (q : T) : r p' p → PairR r s (p',q) (p,q)
  | right (p : S) {q q' : T} : s q' q → PairR r s (p,q') (p,q)

/-- **One step of a list**: one step of one entry. -/
inductive ListR (r : S → S → Prop) : List S → List S → Prop
  | mk (a : List S) {p q : S} (b : List S) : r q p → ListR r (a++q::b) (a++p::b)

/-- **One step of a multiset**: `p` is taken away, and finitely many points are put back, each of them one step below `p`; repetitions are allowed. -/
inductive CutR (r : S → S → Prop) : Multiset S → Multiset S → Prop
  | mk {p : S} (k m : Multiset S) : (∀ q ∈ k, r q p) → CutR r (k+m) (p ::ₘ m)

/-- The hypotheses of `rank_of` as one statement: `f` is the rank by calls on `C`. -/
structure IsRk (r : S → S → Prop) (C : S → Prop) (f : S → O) : Prop where
  cl : ∀ {p q}, C p → r q p → C q
  lt : ∀ {p q}, C p → r q p → f q < f p
  co : ∀ {p z}, C p → z < f p → ∃ q, r q p ∧ z ≤ f q

theorem IsRk.rank {r : S → S → Prop} {C : S → Prop} {f : S → O} (h : IsRk r C f) (p : S) (c : C p) : ∃ a : Acc r p, a.rank = f p := rank_of (r:=r) (C:=C) (f:=f) (fun a b => h.cl a b) (fun a b => h.lt a b) (fun a b => h.co a b) p c
theorem isRk_acc (r : S → S → Prop) : IsRk r (Acc r) (accR r) := ⟨fun h s => h.inv s,accR_lt,accR_co⟩

section
variable {r : S → S → Prop} {s : T → T → Prop} {C : S → Prop} {D : T → Prop} {f : S → O} {g : T → O}

/-- **The rank of a pair is the natural sum of the ranks.** -/
theorem IsRk.pair (h : IsRk r C f) (k : IsRk s D g) : IsRk (PairR r s) (fun p => C p.1 ∧ D p.2) (fun p => hsum (f p.1) (g p.2)) where
  cl := by rintro _ _ ⟨a,b⟩ (⟨_,e⟩|⟨_,e⟩); exacts [⟨h.cl a e,b⟩,⟨a,k.cl b e⟩]
  lt := by rintro _ _ ⟨a,b⟩ (⟨_,e⟩|⟨_,e⟩); exacts [hsum_left (h.lt a e),hsum_right (k.lt b e)]
  co := by
    rintro ⟨p,q⟩ z ⟨a,b⟩ l
    rcases lt_hsum.mp l with ⟨u,l,e⟩|⟨u,l,e⟩
    · obtain ⟨p',c,i⟩ := h.co a l
      exact ⟨(p',q),.left q c,e.trans (hsum_mono i le_rfl)⟩
    · obtain ⟨q',c,i⟩ := k.co b l
      exact ⟨(p,q'),.right p c,e.trans (hsum_mono le_rfl i)⟩

/-- The natural sum of the values of `f`. -/
noncomputable def fsum (f : S → O) (l : List S) : O := msum (Multiset.map f (l : Multiset S))
theorem fsum_nil : fsum f [] = 0 := rfl
theorem fsum_cons (p : S) (l : List S) : fsum f (p::l) = hsum (f p) (fsum f l) := by
  rw [fsum,← Multiset.cons_coe,Multiset.map_cons,msum_cons]; rfl
theorem fsum_mid (a : List S) (p : S) (b : List S) : fsum f (a++p::b) = hsum (f p) (fsum f (a++b)) := by
  rw [← fsum_cons]; unfold fsum
  rw [Multiset.coe_eq_coe.mpr List.perm_middle]

theorem lt_fsum : ∀ {l : List S}, z < fsum f l → ∃ a p b, l = a++p::b ∧ ∃ u < f p, z ≤ hsum u (fsum f (a++b)) := by
  intro l
  induction l generalizing z with
  | nil => intro l; exact absurd l (not_lt.mpr zero_le)
  | cons p l ih =>
    intro h
    rw [fsum_cons] at h
    rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
    · exact ⟨[],p,l,rfl,u,h,e⟩
    · obtain ⟨a,q,b,rfl,u,i,j⟩ := ih h
      refine ⟨p::a,q,b,rfl,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
      rw [List.cons_append,fsum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]

/-- **The rank of a finite list is the natural sum of the ranks.** -/
theorem IsRk.list (h : IsRk r C f) : IsRk (ListR r) (fun l => ∀ p ∈ l, C p) (fsum f) where
  cl := by
    rintro _ _ a ⟨x,y,e⟩ q m
    rcases List.mem_append.mp m with m|m
    · exact a _ (List.mem_append_left _ m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact h.cl (a _ (by simp)) e
      · exact a _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  lt := by
    rintro _ _ a ⟨x,y,e⟩
    rw [fsum_mid,fsum_mid]; exact hsum_left (h.lt (a _ (by simp)) e)
  co := by
    intro l z a i
    obtain ⟨x,p,y,rfl,u,j,e⟩ := lt_fsum i
    obtain ⟨q,c,i⟩ := h.co (a p (by simp)) j
    exact ⟨_,.mk x y c,by rw [fsum_mid]; exact e.trans (hsum_mono i le_rfl)⟩

/-- The natural sum of the powers `ω^(f p)`. -/
noncomputable def psum (f : S → O) (m : Multiset S) : O := msum (m.map fun p => ω^f p)
theorem psum_cons (p : S) (m : Multiset S) : psum f (p ::ₘ m) = hsum (ω^f p) (psum f m) := by rw [psum,Multiset.map_cons,msum_cons]; rfl
theorem psum_add (k m : Multiset S) : psum f (k+m) = hsum (psum f k) (psum f m) := by rw [psum,Multiset.map_add,msum_add]; rfl

theorem lt_psum {m : Multiset S} : z < psum f m → ∃ p n, m = p ::ₘ n ∧ ∃ u < ω^f p, z ≤ hsum u (psum f n) := by
  induction m using Multiset.induction generalizing z with
  | empty => intro l; exact absurd l (not_lt.mpr zero_le)
  | cons p m ih =>
    intro h
    rw [psum_cons] at h
    rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
    · exact ⟨p,m,rfl,u,h,e⟩
    · obtain ⟨q,n,rfl,u,i,j⟩ := ih h
      refine ⟨q,p ::ₘ n,Multiset.cons_swap _ _ _,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
      rw [psum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]

/-- **The rank of a multiset, if a point is replaced by finitely many points below it, is the natural sum of the powers `ω^rank`.** -/
theorem IsRk.cut (h : IsRk r C f) : IsRk (CutR r) (fun m => ∀ p ∈ m, C p) (psum f) where
  cl := by
    rintro _ _ a ⟨k,m,e⟩ q i
    rcases Multiset.mem_add.mp i with i|i
    · exact h.cl (a _ (Multiset.mem_cons_self _ _)) (e q i)
    · exact a _ (Multiset.mem_cons_of_mem i)
  lt := by
    rintro _ _ a ⟨k,m,e⟩
    rw [psum_add,psum_cons]
    refine hsum_left (msum_lt_pow _ _ fun x i => ?_)
    obtain ⟨q,j,rfl⟩ := Multiset.mem_map.mp i
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (h.lt (a _ (Multiset.mem_cons_self _ _)) (e q j))
  co := by
    intro m z a i
    obtain ⟨p,n,rfl,u,j,e⟩ := lt_psum i
    have cp := a p (Multiset.mem_cons_self _ _)
    suffices ∃ k : Multiset S, (∀ q ∈ k, r q p) ∧ u ≤ psum f k by
      obtain ⟨k,b,l⟩ := this
      exact ⟨_,.mk k n b,by rw [psum_add]; exact e.trans (hsum_mono l le_rfl)⟩
    by_cases z0 : f p = 0
    · rw [z0,opow_zero,Order.lt_one_iff] at j
      exact ⟨0,by simp,by rw [j]; exact zero_le⟩
    obtain ⟨c,l,n,b⟩ := (lt_omega0_opow z0).mp j
    obtain ⟨q,s,l⟩ := h.co cp l
    refine ⟨Multiset.replicate n q,fun x i => by rw [Multiset.eq_of_mem_replicate i]; exact s,?_⟩
    rw [psum,Multiset.map_replicate]
    exact (b.le.trans (mul_le_mul_left (opow_le_opow_right omega0_pos l) _)).trans (replicate_ge _ _)
end

/-! ## Tapes -/

/-- **A call that lowers the rank**: rules 2 and 5 as long as they apply, then rule 3, or rule 4 with any number `n`. -/
def CallS (Q P : Pat) : Prop := ∃ k i, (Raw.case (tie k P) = .successor ∨ Raw.case (tie k P) = .limit) ∧ rawStep (tie k P) i = some Q

/-- **A walk that lowers the rank**: any number of calls, by any rules, to a tape of smaller rank. -/
def DropS (Q P : Pat) : Prop := Reaches P Q ∧ ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ y < x

/-- The rank of a tape as a function; 0 if there is none. -/
noncomputable def rkT (P : Pat) : O := open Classical in if h : Ranked P then h.choose else 0
theorem rkT_eq (r : HasRankRaw P x) : rkT P = x := by
  have h : Ranked P := ⟨x,r⟩
  rw [rkT,dif_pos h]; exact hasRankRaw_unique h.choose_spec r
theorem rkT_spec (h : Ranked P) : HasRankRaw P (rkT P) := by obtain ⟨x,r⟩ := h; rwa [rkT_eq r]

theorem tie_rank : ∀ (k : ℕ) {P : Pat}, HasRankRaw P x → HasRankRaw (tie k P) x ∧ Reaches P (tie k P) := by
  intro k
  induction k with
  | zero => exact fun r => ⟨r,.refl _⟩
  | succ k ih =>
    intro P r
    have h : HasRankRaw (tie1 P) x ∧ Reaches P (tie1 P) := by
      cases r with
      | zero c => have t : tie1 P = P := by simp only [tie1,c]
                  rw [t]; exact ⟨.zero c,.refl _⟩
      | del c r => have t : tie1 P = P.dropLast := by simp only [tie1,c]
                   rw [t]; exact ⟨r,.call ⟨0,by simp [rawStep,c]⟩⟩
      | succ c r => have t : tie1 P = P := by simp only [tie1,c]
                    rw [t]; exact ⟨.succ c r,.refl _⟩
      | lim f q c e r => have t : tie1 P = P := by simp only [tie1,c]
                         rw [t]; exact ⟨.lim f q c e r,.refl _⟩
      | @trans _ q _ c m r => have t : tie1 P = q := by simp only [tie1,c,m,Option.getD_some]
                              rw [t]; exact ⟨r,.call ⟨0,by simp [rawStep,c,m]⟩⟩
    obtain ⟨a,b⟩ := ih h.1
    exact ⟨a,h.2.trans b⟩

theorem CallS.path (h : CallS Q P) (r : Ranked P) : Reaches P Q := by
  obtain ⟨k,i,-,e⟩ := h; obtain ⟨x,r⟩ := r
  exact (tie_rank k r).2.trans (.call ⟨i,e⟩)

/-- **In the cones of roots: the rank by calls that lower the rank is the rank.** -/
theorem call_rk : IsRk CallS Root rkT where
  cl := fun h s => h.reached (s.path h.ranked)
  lt := by
    rintro P Q h ⟨k,i,c,e⟩
    obtain ⟨x,r⟩ := h.ranked
    obtain ⟨rk,w⟩ := tie_rank k r
    obtain ⟨y,s⟩ := ((h.reached w).child e).ranked
    rw [rkT_eq r,rkT_eq s]
    exact ((h.reached w).strict_iff e rk s).mpr (by rcases c with c|c <;> rw [c] <;> decide)
  co := by
    intro P z h l
    obtain ⟨x,r⟩ := h.ranked
    rw [rkT_eq r] at l
    obtain ⟨k,⟨c1,c2⟩,w,q⟩ := tie_stop r
    cases c : Raw.case (tie k P) with
    | M => exact absurd c c1
    | del => exact absurd c c2
    | zero => cases q with
      | zero _ => exact absurd l (not_lt.mpr zero_le)
      | del h _ | succ h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
    | successor => cases q with
      | @succ _ a _ s => exact ⟨(tie k P).dropLast,⟨k,0,.inl c,by simp [rawStep,c]⟩,by rw [rkT_eq s]; exact Order.lt_add_one_iff.mp l⟩
      | zero h | del h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
    | limit =>
      obtain ⟨n,A,a,e,ra,l⟩ := calls_sup c q l
      exact ⟨A,⟨k,n,.inr c,e⟩,by rw [rkT_eq ra]; exact l.le⟩

/-- **For every ranked tape: the rank by walks that lower the rank is the rank.** -/
theorem drop_rk : IsRk DropS Ranked rkT where
  cl := fun _ s => by obtain ⟨-,x,y,-,q,-⟩ := s; exact ⟨y,q⟩
  lt := fun _ s => by obtain ⟨-,x,y,p,q,l⟩ := s; rwa [rkT_eq p,rkT_eq q]
  co := by
    have key : ∀ {P : Pat} {x : O}, HasRankRaw P x → ∀ z < x, ∃ Q y, Reaches P Q ∧ HasRankRaw Q y ∧ z ≤ y ∧ y < x := by
      intro P x r
      induction r with
      | zero _ => exact fun z l => absurd l (not_lt.mpr zero_le)
      | @del p _ c d ih => intro z l; obtain ⟨Q,y,w,h⟩ := ih z l; exact ⟨Q,y,(Reaches.call ⟨0,by simp [rawStep,c]⟩).trans w,h⟩
      | @succ p a c d ih => exact fun z l => ⟨_,a,.call ⟨0,by simp [rawStep,c]⟩,d,Order.lt_add_one_iff.mp l,Order.lt_add_one_iff.mpr le_rfl⟩
      | @lim p f q c m s ih =>
        intro z l
        obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
        have w : Reaches p (q n) := .call ⟨n,by simp only [rawStep,c]; exact m n⟩
        rcases (Ordinal.le_iSup f n).lt_or_eq with g|g
        · exact ⟨_,_,w,s n,h.le,g⟩
        · obtain ⟨Q,y,v,a,b,d⟩ := ih n z h
          exact ⟨Q,y,w.trans v,a,b,g ▸ d⟩
      | @trans p q _ c m d ih => intro z l; obtain ⟨Q,y,w,h⟩ := ih z l; exact ⟨Q,y,(Reaches.call ⟨0,by simp [rawStep,c,m]⟩).trans w,h⟩
    intro P z h l
    obtain ⟨x,r⟩ := h
    rw [rkT_eq r] at l
    obtain ⟨Q,y,w,q,a,b⟩ := key r z l
    exact ⟨Q,⟨w,x,y,r,q,b⟩,by rwa [rkT_eq q]⟩

/-- **Two tapes, all rules, every `n`.** Rules 2 and 5 count as steps here, so the rank of one tape by these steps is `accR`, not `HasRankRaw`. -/
theorem pair_all (p : Ranked P) (q : Ranked Q) :
    ∃ h : Acc (PairR (StepR rawStep) (StepR rawStep)) (P,Q), h.rank = hsum (accR (StepR rawStep) P) (accR (StepR rawStep) Q) := by
  obtain ⟨x,p⟩ := p; obtain ⟨y,q⟩ := q
  exact ((isRk_acc _).pair (isRk_acc _)).rank (P,Q) ⟨raw_calls_accessible p,raw_calls_accessible q⟩

/-- **Two tapes in cones of roots, calls that lower the rank: the rank of the pair is the natural sum of the ranks.** -/
theorem pair_call (p : Root P) (q : Root Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) : ∃ h : Acc (PairR CallS CallS) (P,Q), h.rank = hsum x y := by
  obtain ⟨h,e⟩ := (call_rk.pair call_rk).rank (P,Q) ⟨p,q⟩
  exact ⟨h,by rw [e]; simp only [rkT_eq r,rkT_eq s]⟩

/-- **Any two ranked tapes, walks that lower the rank.** -/
theorem pair_drop (r : HasRankRaw P x) (s : HasRankRaw Q y) : ∃ h : Acc (PairR DropS DropS) (P,Q), h.rank = hsum x y := by
  obtain ⟨h,e⟩ := (drop_rk.pair drop_rk).rank (P,Q) ⟨⟨x,r⟩,⟨y,s⟩⟩
  exact ⟨h,by rw [e]; simp only [rkT_eq r,rkT_eq s]⟩

/-- **Finite lists of tapes in cones of roots.** -/
theorem list_call (l : List Pat) (h : ∀ P ∈ l, Root P) : ∃ a : Acc (ListR CallS) l, a.rank = fsum rkT l := call_rk.list.rank l h
theorem list_drop (l : List Pat) (h : ∀ P ∈ l, Ranked P) : ∃ a : Acc (ListR DropS) l, a.rank = fsum rkT l := drop_rk.list.rank l h
/-- All rules as steps. -/
theorem list_all (l : List Pat) (h : ∀ P ∈ l, Ranked P) : ∃ a : Acc (ListR (StepR rawStep)) l, a.rank = fsum (accR (StepR rawStep)) l :=
  (isRk_acc _).list.rank l fun P m => by obtain ⟨x,r⟩ := h P m; exact raw_calls_accessible r

/-- **Multisets of tapes in cones of roots**: a tape is replaced by finitely many of its calls. The rank is the natural sum of the `ω^rank`. -/
theorem cut_call (m : Multiset Pat) (h : ∀ P ∈ m, Root P) : ∃ a : Acc (CutR CallS) m, a.rank = psum rkT m := call_rk.cut.rank m h
theorem cut_drop (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutR DropS) m, a.rank = psum rkT m := drop_rk.cut.rank m h
theorem cut_all (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutR (StepR rawStep)) m, a.rank = psum (accR (StepR rawStep)) m :=
  (isRk_acc _).cut.rank m fun P m => by obtain ⟨x,r⟩ := h P m; exact raw_calls_accessible r
/-- One tape. -/
theorem cut_one (h : Root P) (r : HasRankRaw P x) : ∃ a : Acc (CutR CallS) {P}, a.rank = ω^x := by
  obtain ⟨a,e⟩ := cut_call {P} fun Q m => by rw [Multiset.mem_singleton.mp m]; exact h
  exact ⟨a,by rw [e,psum,Multiset.map_singleton,msum_one,rkT_eq r]⟩

/-- **All rules count more**: the rank is at most the rank by all steps. -/
theorem rk_le_all (r : HasRankRaw P x) : x ≤ accR (StepR rawStep) P := by
  induction r with
  | zero _ => exact zero_le
  | del c r ih => exact ih.trans (accR_lt (raw_calls_accessible (.del c r)) ⟨0,by simp [rawStep,c]⟩).le
  | succ c r ih => exact Order.add_one_le_iff.mpr (ih.trans_lt (accR_lt (raw_calls_accessible (.succ c r)) ⟨0,by simp [rawStep,c]⟩))
  | lim f q c m s ih => exact Ordinal.iSup_le fun n => (ih n).trans (accR_lt (raw_calls_accessible (.lim f q c m s)) ⟨n,by simp only [rawStep,c]; exact m n⟩).le
  | trans c m r ih => exact ih.trans (accR_lt (raw_calls_accessible (.trans c m r)) ⟨0,by simp [rawStep,c,m]⟩).le

/-! ## Names -/

namespace CNam
/-- The natural sum of a list of names. -/
def nsumL (l : List CNam) : CNam := l.foldr nsum 0
theorem ord_nsumL (l : List CNam) : (nsumL l).ord = fsum ord l := by
  induction l with
  | nil => exact ord_zero
  | cons a l ih => rw [nsumL,List.foldr_cons,ord_nsum,← nsumL,ih,fsum_cons]
end CNam
open CNam

/-- **Two tapes of the chain cones: the rank of the pair is the name `nsum`**, and `tapeC` of it is one tape with this rank. -/
theorem pair_name {a b : CNam} (p : Reaches (family epsStep i) P) (q : Reaches (family epsStep j) Q) (r : HasRankRaw P a.ord) (s : HasRankRaw Q b.ord) :
    ∃ h : Acc (PairR CallS CallS) (P,Q), h.rank = (nsum a b).ord ∧ HasRankRaw (tapeC (nsum a b)) h.rank := by
  obtain ⟨h,e⟩ := pair_call ((rootAt epsilon_jump i).1.reached p) ((rootAt epsilon_jump j).1.reached q) r s
  rw [← ord_nsum] at e
  exact ⟨h,e,by rw [e]; exact tapeC_rank _⟩

/-- **Multisets of tapes with ranks below the height**: the rank of the multiset is the rank of one tape of `OrdK`. The name exists; no program is given for it. -/
theorem cut_name (m : Multiset Pat) (h : ∀ P ∈ m, Root P ∧ rkT P < height εF) :
    ∃ (a : Acc (CutR CallS) m) (u : CNam), a.rank = u.ord ∧ HasRankRaw (tapeC u) a.rank := by
  obtain ⟨a,e⟩ := cut_call m fun P i => (h P i).1
  have l : psum rkT m < height εF := by
    rw [← height_pow]
    refine msum_lt_pow _ _ fun x i => ?_
    obtain ⟨P,w,rfl⟩ := Multiset.mem_map.mp i
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (h P w).2
  obtain ⟨u,hu⟩ := ord_onto l
  exact ⟨a,u,by rw [e,hu],by rw [e,← hu]; exact tapeC_rank u⟩

/-- **With finite ranks it is computed**: a tape of rank `k` counts `ω^k`. -/
theorem cut_powW (l : List (Pat × ℕ)) (h : ∀ p ∈ l, Root p.1 ∧ HasRankRaw p.1 (p.2 : O)) :
    ∃ a : Acc (CutR CallS) ((l.map Prod.fst : List Pat) : Multiset Pat), a.rank = (nsumL (l.map fun p => powW p.2)).ord := by
  obtain ⟨a,e⟩ := cut_call ((l.map Prod.fst : List Pat) : Multiset Pat) fun P m => by
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp m); exact (h p i).1
  refine ⟨a,e.trans ?_⟩
  rw [ord_nsumL,psum,fsum,Multiset.map_coe,Multiset.map_coe,List.map_map,List.map_map]
  congr 2
  refine List.map_congr_left fun p i => ?_
  simp only [Function.comp,rkT_eq (h p i).2,ord_powW,opow_natCast]


end
section
variable {u v w a b c p q r x y s : CNam} {i j k m n : ℕ} {l l' : List CNam}
namespace CNam

/-! ## Splitting a name at a part -/

/-- The sum of the parts that are at least `r`. -/
def hiP (r c : CNam) : CNam := (c.parts.filter fun q => decide (r ≤ q)).sum
/-- The sum of the parts below `r`. -/
def loP (r c : CNam) : CNam := (c.parts.filter fun q => decide (q < r)).sum
theorem hiP_parts (r c : CNam) : (hiP r c).parts = c.parts.filter fun q => decide (r ≤ q) := parts_of_sum ((parts_is c).filter' _)
theorem loP_parts (r c : CNam) : (loP r c).parts = c.parts.filter fun q => decide (q < r) := parts_of_sum ((parts_is c).filter' _)
theorem split_list : ∀ {l : List CNam}, IsParts l → (l.filter fun q => decide (r ≤ q))++(l.filter fun q => decide (q < r)) = l := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih =>
    intro h
    by_cases g : r ≤ p
    · rw [List.filter_cons_of_pos (by simpa using g),List.filter_cons_of_neg (by simpa using g),List.cons_append,ih h.tail]
    · have g := not_le.mp g
      have all : ∀ q ∈ p::l, q < r := fun q m => (h.below q m).trans_lt g
      rw [List.filter_eq_nil_iff.mpr fun q m => by simpa using all q m,List.nil_append,List.filter_eq_self.mpr fun q m => by simpa using all q m]
theorem hi_lo (r c : CNam) : hiP r c+loP r c = c := by rw [hiP,loP,← List.sum_append,split_list (parts_is c),parts_sum]
theorem loP_lt (h : Indec r) (c : CNam) : loP r c < r := sum_lt h fun q m => by simpa using (List.mem_filter.mp m).2
theorem hiP_ge (r c : CNam) : ∀ q ∈ (hiP r c).parts, r ≤ q := fun q m => by rw [hiP_parts] at m; simpa using (List.mem_filter.mp m).2
theorem cnt_hi (r c q : CNam) : (hiP r c).multP q = if r ≤ q then c.multP q else 0 := by
  rw [multP,hiP_parts]
  split_ifs with h
  · exact List.count_filter (by simpa using h)
  · exact List.count_eq_zero.mpr fun m => h (by simpa using (List.mem_filter.mp m).2)
theorem cnt_lo (r c q : CNam) : (loP r c).multP q = if q < r then c.multP q else 0 := by
  rw [multP,loP_parts]
  split_ifs with h
  · exact List.count_filter (by simpa using h)
  · exact List.count_eq_zero.mpr fun m => h (by simpa using (List.mem_filter.mp m).2)
theorem lo_nsum (r a b : CNam) : loP r (nsum a b) = nsum (loP r a) (loP r b) := cnt_ext fun q => by
  rw [cnt_nsum,cnt_lo,cnt_lo,cnt_lo,cnt_nsum]; split_ifs <;> rfl

/-- A sum in which the parts of `v` lie below `r` and those of `u` do not. -/
theorem is_append (hu : ∀ q ∈ u.parts, r ≤ q) (hv : ∀ q ∈ v.parts, q ≤ r) : IsParts (u.parts++v.parts) := by
  refine ⟨List.pairwise_append.mpr ⟨(parts_is u).1,(parts_is v).1,fun x m y k => (hv y k).trans (hu x m)⟩,fun q m => ?_⟩
  rcases List.mem_append.mp m with m|m
  exacts [(parts_is u).2 q m,(parts_is v).2 q m]
theorem parts_add (hu : ∀ q ∈ u.parts, r ≤ q) (hv : ∀ q ∈ v.parts, q ≤ r) : (u+v).parts = u.parts++v.parts := by
  have := parts_of_sum (is_append hu hv)
  rwa [List.sum_append,parts_sum,parts_sum] at this
theorem cnt_add (hu : ∀ q ∈ u.parts, r ≤ q) (hv : ∀ q ∈ v.parts, q ≤ r) (x : CNam) : (u+v).multP x = u.multP x+v.multP x := by
  rw [multP,parts_add hu hv,List.count_append]; rfl
theorem part_le (m : q ∈ a.parts) : q ≤ a := (le_head m).trans (headP_le a)
theorem part_lt (h : a < r) : ∀ q ∈ a.parts, q ≤ r := fun _ m => (part_le m).trans h.le
theorem nsum_lt (h : Indec p) (ha : a < p) (hb : b < p) : nsum a b < p := by
  refine sum_lt h fun q m => ?_
  rcases List.mem_append.mp ((merge_perm _ _).mem_iff.mp m) with m|m
  exacts [(part_le m).trans_lt ha,(part_le m).trans_lt hb]
theorem lead_of_ge (h : ∀ q ∈ u.parts, r ≤ q) (l : v ≤ r) : ∀ q ∈ u.parts, v.leadP ≤ q := fun q m => (headP_le v).trans (l.trans (h q m))

/-! ## The sequence at powers of ω -/

theorem rowsC_three (h : u ≠ 0) : 3 ≤ rowsC u := by
  by_contra g
  have e : rowsC u ≤ 2 := by omega
  obtain ⟨t,ht⟩ := stem_in 0
  have b2 : base.length = 2 := rfl
  have two : 2 ≤ (family epsStep 0).length := by rw [← ht,List.length_append,show stem = base++Above.leaf from rfl,List.length_append]; omega
  have r0 : HasRankRaw ((family epsStep 0).take 2) (0:CNam).ord := by
    rw [← ht,show stem = base++Above.leaf from rfl,List.append_assoc,← b2,List.take_left,ord_zero]
    exact .zero rfl
  exact h (le_antisymm ((rowsC_top le_rfl two r0).2 e) (zero_le' _))

theorem indec_gap (hq : Indec q) (hr : Indec r) (h : q < r) : q.mulW ≤ r := by
  obtain ⟨e,he⟩ := indec_pow.mp hq
  obtain ⟨f,hf⟩ := indec_pow.mp hr
  rw [lt_ord,he,hf] at h
  have := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mp h
  rw [le_ord,ord_mulW,he,hf,← opow_succ]
  exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt this)

theorem fs_ne (h : u.kindC = .limit) (n : ℕ) : fs u n ≠ 0 := by
  intro e
  have := fs_low h n
  rw [e,rowsC_zero] at this
  have : 0 < 2^(n+1) := by positivity
  omega

/-- **The entries of the sequence of a power `r` of ω are powers of ω**, unless `r = q·ω` with a power `q`. -/
theorem fs_indec (hr : Indec r) (c : r.kindC = .limit) (h : ∀ q, Indec q → r ≠ q.mulW) (n : ℕ) : Indec (fs r n) := by
  have ne := fs_ne c n
  have hq := headP_indec ne
  by_contra g
  have w0 : fs r n-(fs r n).leadP ≠ 0 := by
    intro z
    refine g ⟨ne,?_⟩
    rw [← parts_length,parts_cons ne,z,parts_zero] at g
    exact absurd rfl g
  have lt : (fs r n).leadP < r := (headP_le _).trans_lt (fs_lt (limit_iff.mp c).1 n)
  have gap : (fs r n).leadP.mulW < r := (indec_gap hq hr lt).lt_of_ne fun e => h _ hq e.symm
  have rows : rowsC (fs r n).leadP.mulW ≤ rowsC (fs r n) := by
    rw [rowsC_mulW hq.1,hq.2]
    have a := rowsC_parts (fs r n)
    rw [parts_cons ne,List.map_cons,List.sum_cons] at a
    have b := rowsC_parts (fs r n-(fs r n).leadP)
    have := rowsC_three w0
    have := rowsC_two (fs r n).leadP
    omega
  exact absurd ((rowsC_max c n).2 ⟨gap,rows⟩) (not_le.mpr (lt_lead_mulW _ ne))

theorem cnt_nsmul (hq : Indec q) (k : ℕ) (x : CNam) : (k • q).multP x = if x = q then k else 0 := by
  have i : IsParts (List.replicate k q) := ⟨List.pairwise_replicate.mpr (.inr le_rfl),fun x m => by rwa [List.eq_of_mem_replicate m]⟩
  have := parts_of_sum i
  rw [List.sum_replicate] at this
  rw [multP,this,List.count_replicate]
  by_cases h : x = q
  · simp [h]
  · have : ¬ q = x := fun e => h e.symm
    simp [h,this]

/-- **Two copies of an entry are at most the next entry**, at a power of ω. -/
theorem fs_twice (hr : Indec r) (c : r.kindC = .limit) (n : ℕ) : nsum (fs r n) (fs r n) ≤ fs r (n+1) := by
  by_cases h : ∃ q, Indec q ∧ r = q.mulW
  · obtain ⟨q,hq,rfl⟩ := h
    refine le_of_eq (cnt_ext fun x => ?_)
    rw [cnt_nsum,fs_mulW_indec hq,fs_mulW_indec hq,cnt_nsmul hq,cnt_nsmul hq]
    split_ifs
    · rw [pow_succ 2 (n+1)]; omega
    · rfl
  · push Not at h
    have l := fs_strict c (Nat.lt_succ_self n)
    exact (nsum_lt (fs_indec hr c h (n+1)) l l).le

/-! ## The descent and the natural sum -/

/-- The descent with index `k` jumps over nothing that it passes. -/
theorem Down.above (d : Down k u v) (l : v < w) (h : w ≤ u) : v ≤ fs w k := by
  induction d using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (l.trans_le h) (lt_irrefl _)
  | head s t ih =>
    rename_i a c
    obtain ⟨ne,rfl⟩ := s
    by_cases g : w ≤ fs a k
    · exact ih g
    have g := not_le.mp g
    rcases h.eq_or_lt with rfl|h
    · exact Down.le t
    · exact (Down.le t).trans (bachmann g h k)

/-- **Two names that the descent from a power `p` of ω passes with index `j`: with index `j+1` it passes their natural sum.** -/
theorem down_nsum (hp : Indec p) (ha : a < p) (hb : b < p) (da : Down j p a) (db : Down j p b) : Down (j+1) p (nsum a b) := by
  refine down_of (fun y l ly => ?_) (nsum_lt hp ha hb).le
  cases c : y.kindC with
  | zero => rw [zero_iff.mp c] at l; exact absurd l (zero_le' _).not_gt
  | succ => obtain ⟨z,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp l
  | limit =>
    by_contra g
    have g := not_le.mp g
    have ny : y ≠ 0 := (limit_iff.mp c).1
    obtain ⟨m,r,e⟩ : ∃ m r, y.parts = m++[r] := by
      rcases List.eq_nil_or_concat y.parts with e|⟨m,r,e⟩
      · exact absurd (parts_inj.mp (e.trans parts_zero.symm)) ny
      · exact ⟨m,r,by simpa using e⟩
    have ip : IsParts (m++[r]) := e ▸ parts_is y
    have hr : Indec r := ip.2 r (by simp)
    have im : IsParts m := ⟨(List.pairwise_append.mp ip.1).1,fun q h => ip.2 q (List.mem_append_left _ h)⟩
    have gm : ∀ q ∈ m.sum.parts, r ≤ q := fun q h => by
      rw [parts_of_sum im] at h
      exact (List.pairwise_append.mp ip.1).2.2 q h r (by simp)
    have ey : y = m.sum+r := by rw [← parts_sum y,e,List.sum_append,List.sum_singleton]
    have cr : r.kindC = .limit := by rw [ey,kind_add _ hr.1] at c; exact c
    have fy : ∀ n, fs y n = m.sum+fs r n := fun n => by rw [ey]; have := fs_last ip cr n; rwa [List.sum_append,List.sum_singleton] at this
    -- the last piece of the natural sum
    obtain ⟨t,ht⟩ : ∃ t, nsum a b = m.sum+t := ⟨nsum a b-m.sum,(add_sub_of_le ((le_add_right' _ _).trans ((fy (j+1)).symm.le.trans g.le))).symm⟩
    rw [ht,fy,add_lt_iff] at g
    rw [ht,ey,add_lt_iff] at l
    have tt : loP r (nsum a b) = t := cnt_ext fun q => by
      rw [cnt_lo,ht,cnt_add gm (part_lt l)]
      split_ifs with h
      · rw [show m.sum.multP q = 0 from List.count_eq_zero.mpr fun i => absurd h (not_lt.mpr (gm q i)),zero_add]
      · exact (List.count_eq_zero.mpr fun i => h ((part_le i).trans_lt l)).symm
    rw [lo_nsum] at tt
    have big : ∀ {a}, a < p → Down j p a → loP r a ≤ fs r j := by
      intro a ha da
      by_contra g
      have g := not_le.mp g
      have e := hi_lo r a
      have la := loP_lt hr a
      have l1 : a < hiP r a+r := by nth_rw 1 [← e]; exact add_lt_iff.mpr la
      have rp : r ≤ p := (by rw [ey]; exact le_add_left' _ _ : r ≤ y).trans ly
      have l2 : hiP r a+r ≤ p := by
        rcases rp.eq_or_lt with rfl|rp
        · rw [(indec_iff.mp hr).2 _ ((by nth_rw 2 [← e]; exact le_add_right' _ _ : hiP r a ≤ a).trans_lt ha)]
        · exact (hp.add_lt ((by nth_rw 2 [← e]; exact le_add_right' _ _ : hiP r a ≤ a).trans_lt ha) rp).le
      have := da.above l1 l2
      rw [fs_add cr (lead_of_ge (hiP_ge r a) le_rfl)] at this
      nth_rw 1 [← e] at this
      exact absurd (add_lt_iff.mpr g) (not_lt.mpr this)
    have := nsum_mono (big ha da) (big hb db)
    rw [tt] at this
    exact absurd (this.trans (fs_twice hr cr j)) (not_le.mpr g)

/-! ## One step and the Hardy function -/

/-- **The value of a Hardy function is at least the number of rows**: `rowsC u + n ≤ H_u(n) + 2`. -/
theorem rows_hardy (u : CNam) (n : ℕ) : rowsC u+n ≤ hardy u n+2 := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,hardy_zero,rowsC_zero]; omega
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; have := ih w (lt_succ.mpr le_rfl) (n+1); rw [hardy_succ,rowsC_succ]; omega
    | limit => have := ih _ (fs_lt (limit_iff.mp c).1 n) n; have := fs_ge c n; rw [hardy_limit c]; omega

/-- **The descent from `p` with index `H_v(k) - 1` passes `v`**, for all `v ≤ p` and all `k`. -/
theorem down_hardy (l : v ≤ p) (k : ℕ) : Down (hardy v k-1) p v := by
  refine down_norm l ?_
  have a := rows_hardy v k
  have : hardy v k-1+1 < 2^(hardy v k-1+1) := Nat.lt_two_pow_self
  omega

theorem one_part (hp : Indec p) (hv : v < p) (nz : v ≠ 0) (k : ℕ) :
    hardy (nsum (fs p k) v) k < hardy p (hardy v k) := by
  have a := rows_hardy v k
  have b := rowsC_three nz
  have d1 : Down (hardy v k-1) p (fs p k) := step_up hp.1 (by omega)
  have d := down_nsum hp (fs_lt hp.1 k) hv d1 (down_hardy hv.le k)
  rw [show hardy v k-1+1 = hardy v k by omega] at d
  exact (hardy_strict _ (by omega)).trans_le (hardy_down d)

theorem last_part (c : a.kindC = .limit) : ∃ u p, Indec p ∧ p.kindC = .limit ∧ (∀ q ∈ u.parts, p ≤ q) ∧ a = u+p ∧ a.parts = u.parts++[p] ∧ ∀ n, fs a n = u+fs p n := by
  obtain ⟨m,r,e⟩ : ∃ m r, a.parts = m++[r] := by
    rcases List.eq_nil_or_concat a.parts with e|⟨m,r,e⟩
    · exact absurd (parts_inj.mp (e.trans parts_zero.symm)) (limit_iff.mp c).1
    · exact ⟨m,r,by simpa using e⟩
  have ip : IsParts (m++[r]) := e ▸ parts_is a
  have im : IsParts m := ⟨(List.pairwise_append.mp ip.1).1,fun q h => ip.2 q (List.mem_append_left _ h)⟩
  have ey : a = m.sum+r := by rw [← parts_sum a,e,List.sum_append,List.sum_singleton]
  have hr : Indec r := ip.2 r (by simp)
  have cr : r.kindC = .limit := by rw [ey,kind_add _ hr.1] at c; exact c
  refine ⟨m.sum,r,hr,cr,fun q h => ?_,ey,by rw [e,parts_of_sum im],fun n => ?_⟩
  · rw [parts_of_sum im] at h; exact (List.pairwise_append.mp ip.1).2.2 q h r (by simp)
  · nth_rw 1 [ey]; have := fs_last ip cr n; rwa [List.sum_append,List.sum_singleton] at this

/-- **A limit step in one summand never raises the Hardy value of the natural sum**; it keeps it exactly if the last part of `a` is at most every part of `b`. -/
theorem step_hardy (c : a.kindC = .limit) (b : CNam) (k : ℕ) :
    hardy (nsum (fs a k) b) k ≤ hardy (nsum a b) k ∧
    (hardy (nsum (fs a k) b) k = hardy (nsum a b) k ↔ ∀ p ∈ a.parts, (∀ q ∈ a.parts, p ≤ q) → ∀ q ∈ b.parts, p ≤ q) := by
  obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part c
  have g0 : ∀ q ∈ (nsum u (hiP p b)).parts, p ≤ q := fun q m => by
    rcases List.mem_append.mp ((parts_nsum _ _ ▸ merge_perm _ _).mem_iff.mp m) with m|m
    exacts [gu q m,hiP_ge p b q m]
  have hv := loP_lt hp b
  have hs := nsum_lt hp (fs_lt hp.1 k) hv
  have e1 : nsum a b = nsum u (hiP p b)+(p+loP p b) := cnt_ext fun q => by
    have x1 : ∀ q ∈ (p+loP p b).parts, q ≤ p := fun q m => by
      rw [parts_add (r:=p) (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.symm.le) (part_lt hv)] at m
      rcases List.mem_append.mp m with m|m
      · rw [parts_indec hp,List.mem_singleton] at m; exact m.le
      · exact part_lt hv q m
    rw [cnt_add g0 x1,cnt_add (r:=p) (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.symm.le) (part_lt hv),cnt_nsum,cnt_nsum,ea,
      cnt_add gu (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.le),cnt_hi,cnt_lo]
    rcases le_or_gt p q with h|h
    · rw [if_pos h,if_neg (not_lt.mpr h)]; omega
    · rw [if_neg (not_le.mpr h),if_pos h]; omega
  have e2 : nsum (fs a k) b = nsum u (hiP p b)+nsum (fs p k) (loP p b) := cnt_ext fun q => by
    rw [cnt_add g0 (part_lt hs),cnt_nsum,cnt_nsum,cnt_nsum,fa,cnt_add gu (part_lt (fs_lt hp.1 k)),cnt_hi,cnt_lo]
    rcases le_or_gt p q with h|h
    · rw [if_pos h,if_neg (not_lt.mpr h)]; omega
    · rw [if_neg (not_le.mpr h),if_pos h]; omega
  have h1 : hardy (nsum a b) k = hardy (nsum u (hiP p b)) (hardy p (hardy (loP p b) k)) := by
    rw [e1,hardy_add,hardy_add]
    · intro q m; rw [parts_indec hp,List.mem_singleton] at m; rw [m]; exact (headP_le _).trans hv.le
    · intro q m
      have : (p+loP p b).leadP ≤ p := by
        by_cases z : loP p b = 0
        · rw [z,add_zero]; exact headP_le p
        · have ne : p+loP p b ≠ 0 := fun e => hp.1 (le_antisymm (e ▸ le_add_right' _ _) (zero_le' _))
          have := parts_cons ne
          rw [parts_add (r:=p) (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.symm.le) (part_lt hv),parts_indec hp,List.singleton_append] at this
          exact (List.cons.inj this).1.symm.le
      exact this.trans (g0 q m)
  have h2 : hardy (nsum (fs a k) b) k = hardy (nsum u (hiP p b)) (hardy (nsum (fs p k) (loP p b)) k) := by
    rw [e2,hardy_add (lead_of_ge g0 hs.le)]
  have cond : (∀ p ∈ a.parts, (∀ q ∈ a.parts, p ≤ q) → ∀ q ∈ b.parts, p ≤ q) ↔ loP p b = 0 := by
    have pm : p ∈ a.parts := by rw [pa]; simp
    constructor
    · intro h
      have := h p pm fun q m => by
        rw [pa] at m
        rcases List.mem_append.mp m with m|m
        · exact gu q m
        · rw [List.mem_singleton.mp m]
      refine parts_inj.mp ?_
      rw [parts_zero,loP_parts,List.filter_eq_nil_iff]
      exact fun q m => by simpa using this q m
    · intro z p' m' small q m
      refine (small p pm).trans ?_
      by_contra g
      have : q ∈ (loP p b).parts := by rw [loP_parts]; exact List.mem_filter.mpr ⟨m,by simpa using not_le.mp g⟩
      rw [z,parts_zero] at this; cases this
  rw [h1,h2,cond]
  by_cases z : loP p b = 0
  · rw [z,nsum_zero,hardy_zero,hardy_limit cp]; exact ⟨le_rfl,by simp⟩
  · have := hardy_strict (nsum u (hiP p b)) (one_part hp hv z k)
    exact ⟨this.le,by simp [z,this.ne]⟩

theorem nsum_one (a : CNam) : nsum a 1 = a+1 := by
  refine cnt_ext fun q => ?_
  have h1 : ∀ q ∈ a.parts, (1:CNam) ≤ q := fun q m => by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is a).2 q m))
  rw [cnt_nsum,cnt_add h1 fun q m => by rw [parts_indec indec_one,List.mem_singleton] at m; exact m.le]
theorem nsum_succ (a b : CNam) : nsum (a+1) b = nsum a b+1 := by rw [← nsum_one,← nsum_one,nsum_assoc,nsum_assoc,nsum_comm 1 b]
end CNam

variable {P Q : Pat} {us : List CNam} {t d : ℕ}
open CNam

namespace CNam
/-! ## Left first, on names -/

theorem parts_succ (a : CNam) : (a+1).parts = a.parts++[1] := by
  have := parts_add (r:=1) (u:=a) (v:=1) (fun q m => by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is a).2 q m)))
    fun q m => by rw [parts_indec indec_one,List.mem_singleton] at m; exact m.le
  rwa [parts_indec indec_one] at this

/-- **`H_b ∘ H_a` is at most the Hardy function of the natural sum**, at every argument. -/
theorem left_le (a b : CNam) (k : ℕ) : hardy b (hardy a k) ≤ hardy (nsum a b) k := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    cases c : a.kindC with
    | zero => rw [zero_iff.mp c,hardy_zero,zero_nsum]
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [hardy_succ,nsum_succ,hardy_succ]; exact ih w (lt_succ.mpr le_rfl) _
    | limit => rw [hardy_limit c]; exact (ih _ (fs_lt (limit_iff.mp c).1 k) k).trans (step_hardy c b k).1

/-- Strictly smaller, if some part of `b` is below some part of `a`. -/
theorem left_lt (r : CNam) (hr : r ∈ a.parts) (hq : q ∈ b.parts) (l : q < r) (k : ℕ) : hardy b (hardy a k) < hardy (nsum a b) k := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    cases c : a.kindC with
    | zero => rw [zero_iff.mp c,parts_zero] at hr; cases hr
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hardy_succ,nsum_succ,hardy_succ]
      rw [parts_succ] at hr
      rcases List.mem_append.mp hr with h|h
      · exact ih w (lt_succ.mpr le_rfl) h _
      · rw [List.mem_singleton.mp h] at l
        have : (1:CNam) ≤ q := by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is b).2 q hq))
        exact absurd l (not_lt.mpr this)
    | limit =>
      rw [hardy_limit c]
      obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part c
      have s := step_hardy c b k
      by_cases h : hardy (nsum (fs a k) b) k = hardy (nsum a b) k
      · have pm : p ∈ a.parts := by rw [pa]; simp
        have small : ∀ q ∈ a.parts, p ≤ q := fun q m => by
          rw [pa] at m
          rcases List.mem_append.mp m with m|m
          · exact gu q m
          · rw [List.mem_singleton.mp m]
        have := s.2.mp h p pm small q hq
        rw [← h]
        refine ih _ (fs_lt (limit_iff.mp c).1 k) ?_ k
        rw [fa,parts_add gu (part_lt (fs_lt hp.1 k))]
        rw [pa] at hr
        rcases List.mem_append.mp hr with m|m
        · exact List.mem_append_left _ m
        · rw [List.mem_singleton.mp m] at l; exact absurd l (not_lt.mpr this)
      · exact (left_le (fs a k) b k).trans_lt (s.1.lt_of_ne h)

/-- **Three functions**: the run of the ordinal sum `b+a`, first `a` and then `b`, and the natural sum.
If no part of `b` is below the first part of `a`, all three agree at every argument; otherwise both inequalities are strict at every argument. -/
theorem left_first (a b : CNam) (k : ℕ) :
    ((∀ p ∈ b.parts, a.leadP ≤ p) → hardy (b+a) k = hardy b (hardy a k) ∧ hardy b (hardy a k) = hardy (nsum a b) k) ∧
    (¬ (∀ p ∈ b.parts, a.leadP ≤ p) → hardy (b+a) k < hardy b (hardy a k) ∧ hardy b (hardy a k) < hardy (nsum a b) k) := by
  constructor
  · intro h
    have e := hardy_add h k
    have le := add_le_nsum b a
    refine ⟨e,e.symm.trans ?_⟩
    congr 1
    refine cnt_ext fun q => ?_
    rw [cnt_nsum,cnt_add h fun q m => le_head m]; omega
  · intro h
    push Not at h
    obtain ⟨q,m,l⟩ := h
    have a0 : a ≠ 0 := by rintro rfl; rw [headP_zero] at l; exact absurd l (zero_le' _).not_gt
    refine ⟨?_,left_lt a.leadP (by rw [parts_cons a0]; exact List.mem_cons_self) m l k⟩
    rw [hardy_add_all]
    have e : keepC b a = hiP a.leadP b := rfl
    have z : loP a.leadP b ≠ 0 := fun z => by
      have : q ∈ (loP a.leadP b).parts := by rw [loP_parts]; exact List.mem_filter.mpr ⟨m,by simpa using l⟩
      rw [z,parts_zero] at this; cases this
    nth_rw 2 [← hi_lo a.leadP b]
    rw [e,hardy_add (lead_of_ge (hiP_ge _ b) (loP_lt (headP_indec a0) b).le)]
    refine hardy_strict _ ?_
    have := rows_hardy (loP a.leadP b) (hardy a k)
    have := rowsC_three z
    omega
end CNam

/-! ## Plays on tapes -/

/-- **A play** on finitely many tapes with one counter: at each step any tape that is not at its end makes one step `rstep t d` of a run with the common counter.
`PlayT t d l k n`: some play from the tapes `l` and the counter `k` ends with the counter `n`, all tapes at rule 1. -/
inductive PlayT (t d : ℕ) : List Pat → ℕ → ℕ → Prop
  | done {l : List Pat} (k : ℕ) : (∀ P ∈ l, Raw.case P = .zero) → PlayT t d l k k
  | step (l : List Pat) {P : Pat} (l' : List Pat) {k n : ℕ} : Raw.case P ≠ .zero →
      PlayT t d (l++(rstep t d (P,k)).1::l') (rstep t d (P,k)).2 n → PlayT t d (l++P::l') k n

/-- `P` is a tape of a chain cone and `u` the name of its rank. -/
def Cn (P : Pat) (u : CNam) : Prop := (∃ m, Reaches (family epsStep m) P) ∧ HasRankRaw P u.ord

/-- One step of a run, in names: the name stays and the counter too, or the name is `v+1`, or a limit. -/
theorem cn_step (h : Cn P u) (c : Raw.case P ≠ .zero) (k : ℕ) :
    ∃ v, Cn (rstep 0 0 (P,k)).1 v ∧ ((v = u ∧ (rstep 0 0 (P,k)).2 = k ∧ (Raw.case P = .M ∨ Raw.case P = .del)) ∨
      (u = v+1 ∧ (rstep 0 0 (P,k)).2 = k+1 ∧ Raw.case P = .successor) ∨
      (u.kindC = .limit ∧ v = fs u k ∧ (rstep 0 0 (P,k)).2 = k ∧ Raw.case P = .limit)) := by
  obtain ⟨⟨m,w⟩,r⟩ := h
  have go : ∀ {i Q}, rawStep P i = some Q → ∃ m, Reaches (family epsStep m) Q := fun e => ⟨m,w.trans (.call ⟨_,e⟩)⟩
  cases c' : Raw.case P with
  | zero => exact absurd c' c
  | del =>
    obtain ⟨x,hx⟩ : ∃ x, x = u.ord := ⟨_,rfl⟩
    rw [← hx] at r
    cases r with
    | del _ r => rw [rstep_del c']; exact ⟨u,⟨go (i:=0) (by simp [rawStep,c']),hx ▸ r⟩,.inl ⟨rfl,rfl,.inr rfl⟩⟩
    | zero h | succ h _ | trans h _ _ | lim _ _ h _ _ => rw [c'] at h; cases h
  | M =>
    obtain ⟨x,hx⟩ : ∃ x, x = u.ord := ⟨_,rfl⟩
    rw [← hx] at r
    cases r with
    | trans _ e r => rw [rstep_M c' e]; exact ⟨u,⟨go (i:=0) (by simp [rawStep,c',e]),hx ▸ r⟩,.inl ⟨rfl,rfl,.inl rfl⟩⟩
    | zero h | succ h _ | del h _ | lim _ _ h _ _ => rw [c'] at h; cases h
  | successor =>
    obtain ⟨x,hx⟩ : ∃ x, x = u.ord := ⟨_,rfl⟩
    rw [← hx] at r
    cases r with
    | @succ _ a _ r =>
      have w' : ∃ m, Reaches (family epsStep m) P.dropLast := go (i:=0) (by simp [rawStep,c'])
      obtain ⟨m',w'⟩ := w'
      obtain ⟨v,hv⟩ := name_of w' r
      rw [rstep_succ c']
      exact ⟨v,⟨⟨m',w'⟩,hv ▸ r⟩,.inr (.inl ⟨ord_inj (by rw [← hx,ord_add,ord_one,hv]),rfl,rfl⟩)⟩
    | zero h | del h _ | trans h _ _ | lim _ _ h _ _ => rw [c'] at h; cases h
  | limit =>
    obtain ⟨Q,e⟩ := lim_call c' r k
    have lim := limit_rank ((rootAt epsilon_jump m).1.reached w) c' r
    have ku : u.kindC = .limit := (kindC_spec _ _).mpr lim
    rw [rstep_lim c' e]
    exact ⟨fs u k,⟨go e,fs_any ⟨m,w⟩ c' r e⟩,.inr (.inr ⟨ku,rfl,rfl,rfl⟩)⟩

theorem nsumL_mid (l : List CNam) (u : CNam) (l' : List CNam) : nsumL (l++u::l') = nsum u (nsumL (l++l')) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,List.cons_append,nsumL,List.foldr_cons,← nsumL,ih,← nsum_assoc,nsum_comm a u,nsum_assoc]; rfl

theorem forall_mid {l l' : List Pat} (h : List.Forall₂ Cn (l++P::l') us) :
    ∃ vs u vs', us = vs++u::vs' ∧ List.Forall₂ Cn l vs ∧ Cn P u ∧ List.Forall₂ Cn l' vs' := by
  induction l generalizing us with
  | nil => cases h with | cons a b => exact ⟨[],_,_,rfl,.nil,a,b⟩
  | cons A l ih =>
    cases h with
    | cons a b =>
      obtain ⟨vs,u,vs',rfl,x,y,z⟩ := ih b
      exact ⟨_::vs,u,vs',rfl,.cons a x,y,z⟩
theorem forall_mid' {l : List Pat} {vs vs' : List CNam} (h : List.Forall₂ Cn l (vs++u::vs')) :
    ∃ x P y, l = x++P::y ∧ List.Forall₂ Cn x vs ∧ Cn P u ∧ List.Forall₂ Cn y vs' := by
  induction vs generalizing l with
  | nil => cases h with | cons a b => exact ⟨[],_,_,rfl,.nil,a,b⟩
  | cons A vs ih =>
    cases h with
    | cons a b =>
      obtain ⟨x,P,y,rfl,i,j,k⟩ := ih b
      exact ⟨_::x,P,y,rfl,.cons a i,j,k⟩
theorem forall_put {l l' : List Pat} {vs vs' : List CNam} (a : List.Forall₂ Cn l vs) (b : Cn P u) (c : List.Forall₂ Cn l' vs') : List.Forall₂ Cn (l++P::l') (vs++u::vs') := by
  induction a with
  | nil => exact .cons b c
  | cons x _ ih => exact .cons x ih

theorem cn_zero (h : Cn P u) (c : Raw.case P = .zero) : u = 0 := by
  have r := h.2
  exact ord_inj (by rw [hasRankRaw_unique r (.zero c),ord_zero])

/-- **A bound for every strategy.** Finitely many tapes of the chain cones, one counter, rule 3 raises it: every play from `k` ends at most at `H_s(k)`, `s` the natural sum of the ranks. For every `k`. -/
theorem play_le {l : List Pat} (h : List.Forall₂ Cn l us) (p : PlayT 0 0 l k n) : n ≤ hardy (nsumL us) k := by
  induction p generalizing us with
  | done k _ => exact le_hardy _ _
  | @step l P l' k n c p ih =>
    obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
    obtain ⟨v,cv,g⟩ := cn_step y c k
    have := ih (forall_put x cv z)
    rw [nsumL_mid] at this ⊢
    rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,e,f,-⟩
    · rwa [f,e] at this
    · rw [f] at this; rwa [e,nsum_succ,hardy_succ]
    · rw [f,e] at this; exact this.trans (step_hardy ku _ k).1

/-- **From below**: no play ends before the run of any one of its tapes alone. -/
theorem play_ge {l : List Pat} (h : List.Forall₂ Cn l us) (p : PlayT 0 0 l k n) : k ≤ n ∧ ∀ u ∈ us, hardy u k ≤ n := by
  induction p generalizing us with
  | @done l k z =>
    refine ⟨le_rfl,fun u m => ?_⟩
    obtain ⟨P,m',c⟩ : ∃ P ∈ l, Cn P u := by
      clear z
      induction h with
      | nil => cases m
      | cons a _ ih =>
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,List.mem_cons_self,a⟩
        · obtain ⟨P,i,c⟩ := ih m; exact ⟨P,List.mem_cons_of_mem _ i,c⟩
    rw [cn_zero c (z P m'),hardy_zero]
  | @step l P l' k n c p ih =>
    obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
    obtain ⟨v,cv,g⟩ := cn_step y c k
    obtain ⟨a,b⟩ := ih (forall_put x cv z)
    have le : k ≤ (rstep 0 0 (P,k)).2 := by rcases g with ⟨-,f,-⟩|⟨-,f,-⟩|⟨-,-,f,-⟩ <;> omega
    refine ⟨le.trans a,fun w m => ?_⟩
    have old : w ∈ vs ∨ w ∈ vs' → hardy w k ≤ n := fun m => ((hardy_strict w).monotone le).trans (b w (by
      rcases m with m|m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)))
    rcases List.mem_append.mp m with m|m
    · exact old (.inl m)
    rcases List.mem_cons.mp m with rfl|m
    · have := b v (by simp)
      rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,e,f,-⟩
      · rwa [f,e] at this
      · rw [f] at this; rwa [e,hardy_succ]
      · rw [f,e] at this; rwa [hardy_limit ku]
    · exact old (.inr m)

/-- A tape that is not at its end takes a call. -/
theorem rstep_call (r : Ranked P) (c : Raw.case P ≠ .zero) (k : ℕ) : StepR rawStep (rstep t d (P,k)).1 P := by
  obtain ⟨x,r⟩ := r
  cases r with
  | zero h => exact absurd h c
  | del h _ => rw [rstep_del h]; exact ⟨0,by simp [rawStep,h]⟩
  | succ h _ => rw [rstep_succ h]; exact ⟨0,by simp [rawStep,h]⟩
  | trans h e _ => rw [rstep_M h e]; exact ⟨0,by simp [rawStep,h,e]⟩
  | lim f q h e _ => have e' : rawStep P k = some (q k) := by simp only [rawStep,h]; exact e k
                     rw [rstep_lim h e']; exact ⟨k,e'⟩

theorem mem_nsumL : ∀ {l : List CNam}, q ∈ (nsumL l).parts ↔ ∃ w ∈ l, q ∈ w.parts := by
  intro l
  induction l with
  | nil => rw [show nsumL [] = 0 from rfl,parts_zero]; simp
  | cons a l ih =>
    rw [nsumL,List.foldr_cons,← nsumL,parts_nsum,(merge_perm _ _).mem_iff,List.mem_append,ih]; simp

/-- **The bound is attained**, for every list of tapes of the chain cones and every `k`: by the plays that always move a tape whose last part is least. -/
theorem play_max {l : List Pat} (h : List.Forall₂ Cn l us) (k : ℕ) : PlayT 0 0 l k (hardy (nsumL us) k) := by
  have rk : ∀ {l : List Pat} {us}, List.Forall₂ Cn l us → ∀ P ∈ l, Ranked P := by
    intro l us h P m
    obtain ⟨x,y,rfl⟩ := List.append_of_mem m
    obtain ⟨-,u,-,-,-,c,-⟩ := forall_mid h
    exact ⟨_,c.2⟩
  obtain ⟨acc,-⟩ := list_all l (rk h)
  induction acc generalizing us k with
  | intro l _ ih =>
    by_cases H : ∃ P ∈ l, Raw.case P ≠ .zero ∧ Raw.case P ≠ .limit
    · obtain ⟨P,m,c,c'⟩ := H
      obtain ⟨x,y,rfl⟩ := List.append_of_mem m
      obtain ⟨vs,u,vs',rfl,hx,hP,hy⟩ := forall_mid h
      obtain ⟨v,cv,g⟩ := cn_step hP c k
      have := ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) (rstep 0 0 (P,k)).2
      refine .step x y c ?_
      convert this using 1
      rw [nsumL_mid,nsumL_mid]
      rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨-,-,-,e⟩
      · rw [f,e]
      · rw [f,e,nsum_succ,hardy_succ]
      · exact absurd e c'
    push Not at H
    by_cases Z : ∀ P ∈ l, Raw.case P = .zero
    · have : nsumL us = 0 := by
        rw [← parts_inj,parts_zero,List.eq_nil_iff_forall_not_mem]
        intro q m
        obtain ⟨w,m,n⟩ := mem_nsumL.mp m
        obtain ⟨vs,vs',rfl⟩ := List.append_of_mem m
        obtain ⟨x,P,y,rfl,-,hP,-⟩ := forall_mid' h
        rw [cn_zero hP (Z P (by simp)),parts_zero] at n; cases n
      rw [this,hardy_zero]; exact .done k Z
    push Not at Z
    obtain ⟨P0,m0,c0⟩ := Z
    have ne : ∃ p, ∃ w ∈ us, p ∈ w.parts := by
      obtain ⟨x,y,rfl⟩ := List.append_of_mem m0
      obtain ⟨vs,u,vs',rfl,hx,hP,hy⟩ := forall_mid h
      obtain ⟨m,w⟩ := hP.1
      have lim := limit_rank ((rootAt epsilon_jump m).1.reached w) (H P0 m0 c0) hP.2
      have u0 : u ≠ 0 := by rintro rfl; rw [ord_zero] at lim; exact lim.ne_bot rfl
      exact ⟨u.leadP,u,by simp,by rw [parts_cons u0]; exact List.mem_cons_self⟩
    obtain ⟨p,⟨u,mu,mp⟩,least⟩ : ∃ p, (∃ w ∈ us, p ∈ w.parts) ∧ ∀ q, (∃ w ∈ us, q ∈ w.parts) → p ≤ q := by
      have wf : WellFounded ((· < ·) : CNam → CNam → Prop) := wellFounded_lt
      exact ⟨wf.min _ ne,wf.min_mem _ ne,fun q hq => not_lt.mp (wf.not_lt_min _ hq)⟩
    obtain ⟨vs,vs',rfl⟩ := List.append_of_mem mu
    obtain ⟨x,P,y,rfl,hx,hP,hy⟩ := forall_mid' h
    have c : Raw.case P ≠ .zero := fun c => by rw [cn_zero hP c,parts_zero] at mp; cases mp
    obtain ⟨v,cv,g⟩ := cn_step hP c k
    have := ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) (rstep 0 0 (P,k)).2
    refine .step x y c ?_
    convert this using 1
    rw [nsumL_mid,nsumL_mid]
    have cl := H P (by simp) c
    rcases g with ⟨-,-,e|e⟩|⟨-,-,e⟩|⟨ku,e,f,-⟩
    · rw [cl] at e; cases e
    · rw [cl] at e; cases e
    · rw [cl] at e; cases e
    · rw [f,e]
      refine ((step_hardy ku _ k).2.mpr fun p' m' sm q mq => (sm p mp).trans (least q ?_)).symm
      obtain ⟨w,mw,mq⟩ := mem_nsumL.mp mq
      exact ⟨w,by rcases List.mem_append.mp mw with m|m <;> simp [m],mq⟩

/-- **The longest play**: the greatest final counter over all strategies is `H_s(k)`, `s` the natural sum of the ranks. -/
theorem play_greatest {l : List Pat} (h : List.Forall₂ Cn l us) (k : ℕ) : IsGreatest {n | PlayT 0 0 l k n} (hardy (nsumL us) k) :=
  ⟨play_max h k,fun _ p => play_le h p⟩

/-! ## Strategies for two tapes -/

/-- Two tapes and the counter. -/
abbrev Duo := Pat × Pat × ℕ
/-- One step number `i` for the strategy `σ`: `true` is the left tape. If the chosen tape is at its end, the other one moves; at the end of both nothing moves. -/
def turn (t d : ℕ) (σ : ℕ → Duo → Bool) (i : ℕ) (s : Duo) : Duo :=
  if Raw.case s.1 ≠ .zero ∧ (σ i s = true ∨ Raw.case s.2.1 = .zero) then ((rstep t d (s.1,s.2.2)).1,s.2.1,(rstep t d (s.1,s.2.2)).2)
  else ((s.1,(rstep t d (s.2.1,s.2.2)).1,(rstep t d (s.2.1,s.2.2)).2))
/-- `n` steps from step number `i` on. -/
def duo (t d : ℕ) (σ : ℕ → Duo → Bool) : ℕ → ℕ → Duo → Duo
  | _,0,s => s
  | i,n+1,s => duo t d σ (i+1) n (turn t d σ i s)
/-- Both tapes are at their end. -/
def BothEnd (s : Duo) : Prop := Raw.case s.1 = .zero ∧ Raw.case s.2.1 = .zero
instance (s : Duo) : Decidable (BothEnd s) := inferInstanceAs (Decidable (_ ∧ _))

theorem turn_over (σ : ℕ → Duo → Bool) (i : ℕ) {s : Duo} (h : BothEnd s) : turn t d σ i s = s := by
  obtain ⟨P,Q,k⟩ := s
  have e : rstep t d (Q,k) = (Q,k) := by simp only [rstep,h.2]
  rw [turn,if_neg fun g => g.1 h.1]; simp only [e]
theorem duo_over (σ : ℕ → Duo → Bool) {s : Duo} (h : BothEnd s) : ∀ n i, duo t d σ i n s = s := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro i; rw [duo,turn_over σ i h,ih]

/-- **Every strategy ends, and is a play.** For any two ranked tapes and any way of counting. -/
theorem duo_ends (σ : ℕ → Duo → Bool) (p : Ranked P) (q : Ranked Q) (i k : ℕ) :
    ∃ N, BothEnd (duo t d σ i N (P,Q,k)) ∧ PlayT t d [P,Q] k (duo t d σ i N (P,Q,k)).2.2 := by
  obtain ⟨acc,-⟩ := pair_all p q
  obtain ⟨s,hs⟩ : ∃ s, s = (P,Q) := ⟨_,rfl⟩
  rw [← hs] at acc
  induction acc generalizing P Q i k with
  | intro s _ ih =>
    subst hs
    by_cases o : BothEnd (P,Q,k)
    · exact ⟨0,o,.done k fun R m => by
        rcases List.mem_cons.mp m with rfl|m
        · exact o.1
        · rw [List.mem_singleton.mp m]; exact o.2⟩
    by_cases g : Raw.case P ≠ .zero ∧ (σ i (P,Q,k) = true ∨ Raw.case Q = .zero)
    · have e : turn t d σ i (P,Q,k) = ((rstep t d (P,k)).1,Q,(rstep t d (P,k)).2) := if_pos g
      have c := rstep_call (t:=t) (d:=d) p g.1 k
      obtain ⟨N,a,b⟩ := ih _ (.left Q c) (ranked_on_call c p) q (i+1) (rstep t d (P,k)).2 rfl
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e]; exact .step [] [Q] g.1 b⟩
    · have e : turn t d σ i (P,Q,k) = (P,(rstep t d (Q,k)).1,(rstep t d (Q,k)).2) := if_neg g
      have cq : Raw.case Q ≠ .zero := fun cq => by
        by_cases cp : Raw.case P = .zero
        · exact o ⟨cp,cq⟩
        · exact g ⟨cp,.inr cq⟩
      have c := rstep_call (t:=t) (d:=d) q cq k
      obtain ⟨N,a,b⟩ := ih _ (.right P c) p (ranked_on_call c q) (i+1) (rstep t d (Q,k)).2 rfl
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e]; exact .step [P] [] cq b⟩

/-- **The final counter of a strategy.** -/
def duoK (t d : ℕ) (σ : ℕ → Duo → Bool) (P Q : Pat) (p : Ranked P) (q : Ranked Q) (k : ℕ) : ℕ :=
  (duo t d σ 0 (Nat.find (p:=fun N => BothEnd (duo t d σ 0 N (P,Q,k))) (by obtain ⟨N,h,-⟩ := duo_ends (t:=t) (d:=d) σ p q 0 k; exact ⟨N,h⟩)) (P,Q,k)).2.2

theorem duo_add (σ : ℕ → Duo → Bool) : ∀ n m i (s : Duo), duo t d σ i (n+m) s = duo t d σ (i+n) m (duo t d σ i n s) := by
  intro n
  induction n with
  | zero => intro m i s; rw [Nat.zero_add]; rfl
  | succ n ih => intro m i s; rw [Nat.succ_add,duo,ih,duo,Nat.add_right_comm]; rfl
/-- Any number of steps after which both tapes are at their end gives the final counter. -/
theorem duoK_eq (σ : ℕ → Duo → Bool) (p : Ranked P) (q : Ranked Q) (h : BothEnd (duo t d σ 0 n (P,Q,k))) : duoK t d σ P Q p q k = (duo t d σ 0 n (P,Q,k)).2.2 := by
  have ex : ∃ N, BothEnd (duo t d σ 0 N (P,Q,k)) := ⟨n,h⟩
  have key : ∀ m, Nat.find ex ≤ m → duo t d σ 0 m (P,Q,k) = duo t d σ 0 (Nat.find ex) (P,Q,k) := by
    intro m l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [duo_add,duo_over σ (Nat.find_spec ex)]
  rw [key n (Nat.find_min' ex h)]; rfl
theorem duoK_play (σ : ℕ → Duo → Bool) (p : Ranked P) (q : Ranked Q) (k : ℕ) : PlayT t d [P,Q] k (duoK t d σ P Q p q k) := by
  obtain ⟨N,a,b⟩ := duo_ends (t:=t) (d:=d) σ p q 0 k
  rw [duoK_eq σ p q a]; exact b

/-- **Two tapes of the chain cones: a bound for every strategy**, at every `k`; from below the run of each tape alone. -/
theorem duo_le {a b : CNam} (σ : ℕ → Duo → Bool) (p : Cn P a) (q : Cn Q b) (k : ℕ) :
    hardy a k ≤ duoK 0 0 σ P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ∧ hardy b k ≤ duoK 0 0 σ P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ∧ duoK 0 0 σ P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ≤ hardy (nsum a b) k := by
  have h : List.Forall₂ Cn [P,Q] [a,b] := .cons p (.cons q .nil)
  have g := duoK_play (t:=0) (d:=0) σ ⟨_,p.2⟩ ⟨_,q.2⟩ k
  have e : nsumL [a,b] = nsum a b := by rw [nsumL,List.foldr_cons,List.foldr_cons,List.foldr_nil,nsum_zero]
  exact ⟨(play_ge h g).2 a (by simp),(play_ge h g).2 b (by simp),e ▸ play_le h g⟩

/-- Left first. -/
def leftS : ℕ → Duo → Bool := fun _ _ => true
/-- Alternating, the left tape at steps 0, 2, 4, …; a tape at its end is passed over. -/
def altS : ℕ → Duo → Bool := fun i _ => i%2 == 0

/-- **Left first is the run of `P` and then the run of `Q`**, for all ranked tapes and every way of counting. -/
theorem duo_left (p : Ranked P) (q : Ranked Q) (k : ℕ) : duoK t d leftS P Q p q k = runK t d Q q (runK t d P p k) := by
  have right : ∀ {Q} (q : Ranked Q) i k, ∀ {P}, Raw.case P = .zero → ∃ N, BothEnd (duo t d leftS i N (P,Q,k)) ∧ (duo t d leftS i N (P,Q,k)).2.2 = runK t d Q q k := by
    intro Q ⟨y,q⟩ i k
    have acc := raw_calls_accessible q
    induction acc generalizing y i k with
    | intro Q _ ih =>
      intro P z
      by_cases c : Raw.case Q = .zero
      · exact ⟨0,⟨z,c⟩,by rw [(run_zero _ c k).2]; rfl⟩
      have s := rstep_call (t:=t) (d:=d) ⟨y,q⟩ c k
      obtain ⟨y',q'⟩ := ranked_on_call s ⟨y,q⟩
      have e : turn t d leftS i (P,Q,k) = (P,(rstep t d (Q,k)).1,(rstep t d (Q,k)).2) := if_neg fun g => g.1 z
      obtain ⟨N,a,b⟩ := ih _ s y' q' (i+1) (rstep t d (Q,k)).2 z
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e,b]; exact (run_next ⟨y,q⟩ ⟨y',q'⟩ c rfl).2.symm⟩
  have left : ∀ {P} (p : Ranked P) i k, ∃ N, BothEnd (duo t d leftS i N (P,Q,k)) ∧ (duo t d leftS i N (P,Q,k)).2.2 = runK t d Q q (runK t d P p k) := by
    intro P ⟨x,p⟩ i k
    have acc := raw_calls_accessible p
    induction acc generalizing x i k with
    | intro P _ ih =>
      by_cases c : Raw.case P = .zero
      · rw [(run_zero _ c k).2]; exact right q i k c
      have s := rstep_call (t:=t) (d:=d) ⟨x,p⟩ c k
      obtain ⟨x',p'⟩ := ranked_on_call s ⟨x,p⟩
      have e : turn t d leftS i (P,Q,k) = ((rstep t d (P,k)).1,Q,(rstep t d (P,k)).2) := if_pos ⟨c,.inl rfl⟩
      obtain ⟨N,a,b⟩ := ih _ s x' p' (i+1) (rstep t d (P,k)).2
      exact ⟨N+1,by rw [duo,e]; exact a,by rw [duo,e]; exact b.trans (congrArg _ (run_next ⟨x,p⟩ ⟨x',p'⟩ c rfl).2.symm)⟩
  obtain ⟨N,a,b⟩ := left p 0 k
  rw [duoK_eq leftS p q a,b]

/-- **In Hardy functions**: left first ends at `H_b(H_a(k))`. -/
theorem duo_left_hardy {a b : CNam} (p : Cn P a) (q : Cn Q b) (k : ℕ) : duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k = hardy b (hardy a k) := by
  rw [duo_left,run_name p.1 p.2,run_name q.1 q.2]

/-- **Left first and the literal sum.** The tape `inflate U D` (rank of `U` plus rank of `D`, `rank_inflate`) has the same run as "first `base++D`, then `U`". No condition on absorption. -/
theorem duo_left_sum {U D : Pat} (u : Valid U) (s : Stable U) (ru : Ranked U) (v : Valid (base++D)) (iso : Isolated D) (rd : Ranked (base++D))
    (r : Ranked (inflate U D)) (k : ℕ) : duoK t d leftS (base++D) U rd ru k = runK t d (inflate U D) r k := by
  rw [duo_left,run_sum u s ru v iso rd r k]

/-- **When left first is the longest play, and when it is the run of the ordinal sum.** `R` is a tape of a chain cone whose rank is `b+a`.
The run of `R` is never longer than left first, and left first is never longer than the longest play. At every `k`: each of the two is an equality exactly if no part of `b` is below the first part of `a`. -/
theorem duo_left_iff {a b : CNam} {R : Pat} (p : Cn P a) (q : Cn Q b) (r : Cn R (b+a)) (k : ℕ) :
    runK 0 0 R ⟨_,r.2⟩ k ≤ duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ∧ duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ≤ hardy (nsum a b) k ∧
    (runK 0 0 R ⟨_,r.2⟩ k = duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k ↔ ∀ x ∈ b.parts, a.leadP ≤ x) ∧
    (duoK 0 0 leftS P Q ⟨_,p.2⟩ ⟨_,q.2⟩ k = hardy (nsum a b) k ↔ ∀ x ∈ b.parts, a.leadP ≤ x) := by
  rw [duo_left_hardy p q,run_name r.1 r.2]
  obtain ⟨h1,h2⟩ := left_first a b k
  by_cases c : ∀ x ∈ b.parts, a.leadP ≤ x
  · obtain ⟨e,f⟩ := h1 c
    exact ⟨e.le,f.le,⟨fun _ => c,fun _ => e⟩,⟨fun _ => c,fun _ => f⟩⟩
  · obtain ⟨e,f⟩ := h2 c
    exact ⟨e.le,f.le,⟨fun g => absurd g e.ne,fun g => absurd g c⟩,⟨fun g => absurd g f.ne,fun g => absurd g c⟩⟩

/-! ## Examples -/

/-- **With finite ranks the strategy does not matter.** -/
theorem play_fin {l : List Pat} (h : List.Forall₂ Cn l us) (fin : ∀ u ∈ us, u.ord < ω) (p : PlayT 0 0 l k n) : n = hardy (nsumL us) k := by
  induction p generalizing us with
  | @done l k z =>
    have : nsumL us = 0 := by
      rw [← parts_inj,parts_zero,List.eq_nil_iff_forall_not_mem]
      intro q m
      obtain ⟨w,m,n⟩ := mem_nsumL.mp m
      obtain ⟨vs,vs',rfl⟩ := List.append_of_mem m
      obtain ⟨x,P,y,rfl,-,hP,-⟩ := forall_mid' h
      rw [cn_zero hP (z P (by simp)),parts_zero] at n; cases n
    rw [this,hardy_zero]
  | @step l P l' k n c p ih =>
    obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
    obtain ⟨v,cv,g⟩ := cn_step y c k
    have lv : v ≤ u := by
      rcases g with ⟨e,-⟩|⟨e,-⟩|⟨ku,e,-⟩
      · exact e.le
      · rw [e]; exact le_add_right' _ _
      · rw [e]; exact (fs_lt (limit_iff.mp ku).1 k).le
    have := ih (forall_put x cv z) fun w m => by
      rcases List.mem_append.mp m with m|m
      · exact fin w (List.mem_append_left _ m)
      rcases List.mem_cons.mp m with rfl|m
      · exact (le_ord.mp lv).trans_lt (fin u (by simp))
      · exact fin w (List.mem_append_right _ (List.mem_cons_of_mem _ m))
    rw [this,nsumL_mid,nsumL_mid]
    rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,-⟩
    · rw [f,e]
    · rw [f,e,nsum_succ,hardy_succ]
    · exact absurd (fin u (by simp)) (not_lt.mpr (omega0_le_of_isSuccLimit ((kindC_spec _ _).mp ku)))

theorem cn_tapW : Cn tapW (1:CNam).mulW := by
  refine ⟨⟨0,?_⟩,by rw [ord_mulW,ord_one,one_mul]; exact small_ranks.2.2.1⟩
  have a : rawStep wwT 0 = some ((rawStep wwT 0).getD []) := by decide
  have b : rawStep ((rawStep wwT 0).getD []) 0 = some ((rawStep ((rawStep wwT 0).getD []) 0).getD []) := by decide
  have w := ((wwT_reach 0).trans (.call ⟨0,a⟩)).trans (.call ⟨0,b⟩)
  exact w.trans (reach_pre ((rootAt epsilon_jump 0).1.reached w) (by decide) (by decide))

/-- **Alternating on two tapes of rank ω ends at `k + 2^(k+2)`**, for every `k`; left first ends at `k+2^(k+1)+2^(k+2^(k+1)+1)`, which is the bound `H_(ω·2)(k)`. -/
theorem alt_ww (r : Ranked tapW) (k : ℕ) : duoK 0 0 altS tapW tapW r r k = k+2^(k+2) ∧ duoK 0 0 leftS tapW tapW r r k = k+2^(k+1)+2^(k+2^(k+1)+1) ∧
    hardy (nsum (1:CNam).mulW (1:CNam).mulW) k = k+2^(k+1)+2^(k+2^(k+1)+1) := by
  have c : Raw.case tapW = .limit := by decide
  have c0 : Raw.case tapW ≠ .zero := by rw [c]; decide
  obtain ⟨A,e⟩ := lim_call c r.choose_spec k
  have st : rstep 0 0 (tapW,k) = (A,k) := rstep_lim c e
  obtain ⟨v,cv,g⟩ := cn_step cn_tapW c0 k
  rw [st] at cv g
  have ev : v = 2^(k+1) • 1 := by
    rcases g with ⟨-,-,g|g⟩|⟨-,-,g⟩|⟨-,g,-⟩
    · rw [c] at g; cases g
    · rw [c] at g; cases g
    · rw [c] at g; cases g
    · rw [g]; exact fs_omega k
  have fin : v.ord < ω := by rw [ev,ord_nsmul,ord_one,one_mul]; exact Ordinal.natCast_lt_omega0 _
  have hA : List.Forall₂ Cn [A,A] [v,v] := .cons cv (.cons cv .nil)
  have t0 : duo 0 0 altS 0 2 (tapW,tapW,k) = (A,A,k) := by
    have a : turn 0 0 altS 0 (tapW,tapW,k) = (A,tapW,k) := by rw [turn,if_pos ⟨c0,.inl rfl⟩]; simp only [st]
    have b : turn 0 0 altS 1 (A,tapW,k) = (A,A,k) := by
      rw [turn,if_neg]
      · simp only [st]
      · rintro ⟨-,h|h⟩
        · cases h
        · exact c0 h
    rw [duo,a,duo,b]; rfl
  obtain ⟨N,x,y⟩ := duo_ends (t:=0) (d:=0) altS ⟨_,cv.2⟩ ⟨_,cv.2⟩ 2 k
  have z := play_fin hA (by simp [fin]) y
  have full : duo 0 0 altS 0 (2+N) (tapW,tapW,k) = duo 0 0 altS 2 N (A,A,k) := by rw [duo_add,t0]
  refine ⟨?_,?_,?_⟩
  · rw [duoK_eq altS r r (n:=2+N) (by rw [full]; exact x),full,z,ev]
    have : nsumL [2^(k+1) • (1:CNam),2^(k+1) • 1] = 2^(k+2) • 1 := cnt_ext fun q => by
      rw [nsumL,List.foldr_cons,List.foldr_cons,List.foldr_nil,nsum_zero,cnt_nsum,cnt_nsmul indec_one,cnt_nsmul indec_one]
      split_ifs
      · rw [pow_succ 2 (k+1)]; omega
      · rfl
    rw [this,hardy_nat]
  · rw [duo_left,run_tapW,run_tapW]; simp
  · rw [← ((left_first (1:CNam).mulW (1:CNam).mulW k).1 fun p m => by rw [parts_indec indec_one.mulW,List.mem_singleton] at m; rw [m]; exact headP_le _).2,hardy_omega,hardy_omega]

/-- **Neither of the two strategies is always the longer one**: two tapes of rank ω at `k = 0` (4 and 10); ranks ω² and 2 (134 and 12). -/
theorem alt_or_left : ((BothEnd (duo 0 0 altS 0 400 (tapW2,tTwo,0)) ∧ (duo 0 0 altS 0 400 (tapW2,tTwo,0)).2.2 = 134) ∧
    (BothEnd (duo 0 0 leftS 0 40 (tapW2,tTwo,0)) ∧ (duo 0 0 leftS 0 40 (tapW2,tTwo,0)).2.2 = 12)) ∧
    (BothEnd (duo 0 0 altS 0 6 (tapW,tapW,0)) ∧ (duo 0 0 altS 0 6 (tapW,tapW,0)).2.2 = 4) ∧
    (BothEnd (duo 0 0 leftS 0 12 (tapW,tapW,0)) ∧ (duo 0 0 leftS 0 12 (tapW,tapW,0)).2.2 = 10) := by decide +kernel

/-- **The order matters**: ranks ω and 2 at `k = 0`. Left first (ω, then 2) ends at 4, the run of the natural sum ω+2 at 10. -/
theorem left_two : (BothEnd (duo 0 0 leftS 0 5 (tapW,tTwo,0)) ∧ (duo 0 0 leftS 0 5 (tapW,tTwo,0)).2.2 = 4) ∧
    (BothEnd (duo 0 0 leftS 0 11 (tTwo,tapW,0)) ∧ (duo 0 0 leftS 0 11 (tTwo,tapW,0)).2.2 = 10) := by decide

/-- **By all rules the rank of a tape is not determined by `HasRankRaw`**: `preW` and `wwT` both have rank `ω^ω`; counted by all steps `preW` has one more. -/
theorem all_not_rank : HasRankRaw preW ((ω:O)^(ω:O)) ∧ HasRankRaw wwT ((ω:O)^(ω:O)) ∧ accR (StepR rawStep) preW = accR (StepR rawStep) wwT+1 := by
  obtain ⟨-,-,r,s,-⟩ := full_not_rank
  refine ⟨r,s,le_antisymm ?_ (Order.add_one_le_iff.mpr (accR_lt (raw_calls_accessible r) ⟨0,by decide⟩))⟩
  refine le_of_forall_lt fun z l => ?_
  obtain ⟨Q,⟨i,e⟩,l⟩ := accR_co (raw_calls_accessible r) l
  have c : Raw.case preW = .M := by decide
  have m : M preW = some wwT := by decide
  have : Q = wwT := by
    by_cases i0 : i = 0
    · simpa [rawStep,c,m,i0] using e.symm
    · simp [rawStep,c,i0] at e
  rw [← this]; exact Order.lt_add_one_iff.mpr l

/-- Two tapes of rank ω: the rank of the pair is `ω·2`. -/
theorem pair_ww : ∃ h : Acc (PairR CallS CallS) (tapW,tapW), h.rank = ω*2 := by
  obtain ⟨⟨m,w⟩,r⟩ := cn_tapW
  obtain ⟨h,e,-⟩ := pair_name w w r r
  refine ⟨h,e.trans ?_⟩
  rw [nsum_part indec_one.mulW fun q m => by rw [parts_indec indec_one.mulW,List.mem_singleton] at m; exact m.le,ord_add,ord_mulW,ord_one,one_mul]; exact (Ordinal.mul_two _).symm

/-- **Two tapes, ranks 1 and ω, with replacement by finitely many calls: rank `ω^ω + ω`.** -/
theorem cut_ex : ∃ a : Acc (CutR CallS) {stem,tapW}, a.rank = ω^(ω:O)+ω := by
  obtain ⟨⟨m,w⟩,-⟩ := cn_tapW
  have rw := (rootAt epsilon_jump m).1.reached w
  have rs : Root stem := rw.reached (reach_pre rw (by decide) (by decide))
  obtain ⟨a,e⟩ := cut_call {stem,tapW} fun P i => by
    rcases Multiset.mem_cons.mp i with rfl|i
    · exact rs
    · rw [Multiset.mem_singleton.mp i]; exact rw
  refine ⟨a,e.trans ?_⟩
  have h : hsum (ω:O) (ω^(ω:O)) = ω^(ω:O)+ω := by
    have o : (1:CNam).mulW.ord = ω := by rw [ord_mulW,ord_one,one_mul]
    rw [← ord_omW,← o,← ord_nsum,nsum_comm,nsum_part (indec_pow.mpr ⟨ω,ord_omW⟩),ord_add]
    intro q m
    rw [parts_indec indec_one.mulW,List.mem_singleton] at m
    rw [m,le_ord,o,ord_omW]; exact Ordinal.left_le_opow _ omega0_pos
  rw [Multiset.insert_eq_cons,psum_cons,psum,Multiset.map_singleton,msum_one,rkT_eq small_ranks.1,rkT_eq small_ranks.2.2.1,opow_one,h]

end
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

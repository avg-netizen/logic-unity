import LogicUnity.CrossRepo.RoadCrossRootBasesArith
import LogicUnity.CrossRepo.RoadCrossRootBasesNext
/-!
# ω^x, x·y and x^y as programs on names

A table `A : ℕ → Pat` of blocks whose ranks are epsilon numbers and whose advances lie in the cone of `T`
(`AtomsOk`). `opR` reads two names as terms over finitely many tables entries, by search and comparison, and
names the value of the operation. It is right whenever it answers, and it answers exactly on the closure
`Cl A` of 0 and the ranks of the table under addition and ω^x.
-/
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {A : ℕ → Pat} {B U : Pat} {b x y : O} {i j k : CutAddr} {f n m : ℕ}

/-! ## The digits and the name of a term -/

namespace Te
variable {ι : Type} [LinearOrder ι] {κ : ι → O} {π : ι → Pat} [hm : Fact (StrictMono κ)]

def digs (π : ι → Pat) : Te ι → Digits
  | z => []
  | pw e r => Tm.push (pTape π e) (digs π r)
  | ep f r => Tm.push (pTape π (ep f z)) (digs π r)

theorem push_fitsB (hB : Block B b) {X : Pat} {e : O} {ds : Digits} (f : Fits B ds y)
    (p : NonemptyDigits ds) (b : Block X (ω^e)) (d : InPlace B (Calc.initial X))
    (l : y < ω^(e+1)) : Fits B (Tm.push X ds) (ω^e+y) ∧ NonemptyDigits (Tm.push X ds) := by
  have one : ∀ {r : Digits} {y : O}, Fits X r y → NonemptyDigits r →
      Fits B ((X,1)::r) (ω^e+y) ∧ NonemptyDigits ((X,1)::r) := by
    intro r y g q
    have := Fits.cons (k:=1) b d g
    rw [Nat.cast_one,mul_one] at this
    exact ⟨this,by
      intro u h
      rcases List.mem_cons.mp h with rfl|h
      exacts [Nat.one_pos,q u h]⟩
  cases f with
  | nil => exact one (.nil _) p
  | @cons _ Y y₁ y₂ k r v t g =>
    have kp : 0 < k := p (Y,k) List.mem_cons_self
    have pr : NonemptyDigits r := fun u h => p u (List.mem_cons_of_mem _ h)
    simp only [Tm.push]
    split_ifs with eq
    · subst eq
      obtain rfl := hasRankRaw_unique b.rank v.rank
      have w := Fits.cons (k:=k+1) b d g
      have e1 : ((k+1:ℕ):O) = 1+(k:O) := by exact_mod_cast Nat.add_comm k 1
      rw [e1,mul_add,mul_one,add_assoc] at w
      exact ⟨w,by
        intro u h
        rcases List.mem_cons.mp h with rfl|h
        exacts [Nat.succ_pos _,pr u h]⟩
    · obtain ⟨c,rfl⟩ := (RankLinked.ofBlock v).power
      have le : (ω:O)^c ≤ ω^c*(k:O)+y₂ :=
        (Ordinal.le_mul_left _ (by exact_mod_cast kp)).trans le_self_add
      have ce := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le.trans_lt l))
      rcases ce.lt_or_eq with lt|rfl
      · exact one (.cons v (initial_below hB b v d.forget t
          ((opow_lt_opow_iff_right one_lt_omega0).mpr lt)) g) p
      · exact absurd (initial_unique hB b v d t) eq

theorem digs_fits (ok : Good κ π) (hB : Block B b) (fB : InPlace B factorRows)
    (pl : ∀ f, InPlace B (Product.advance (π f))) : ∀ {t : Te ι}, Nf κ t →
    Fits B (digs π t) (val κ t) ∧ NonemptyDigits (digs π t)
  | z,_ => ⟨.nil _,by simp [digs,NonemptyDigits]⟩
  | pw e r,h => by
    obtain ⟨u,v⟩ := digs_fits ok hB fB pl h.2.1
    exact push_fitsB hB u v (pTape_block ok h.1) (pTape_place ok hB fB pl h.1) h.2.2.1
  | ep f r,h => by
    obtain ⟨u,v⟩ := digs_fits ok hB fB pl h.1
    have w := push_fitsB hB u v (pTape_block ok (nf_atom f)) (pTape_place ok hB fB pl (nf_atom f))
      (by rw [val_atom]; exact h.2)
    rw [val_atom,eps_fix] at w
    exact w

/-- The name of the value of a term. -/
def nameT (T : ℕ → Pat) (π : ι → Pat) (f : ℕ) (t : Te ι) : Option CutAddr :=
  endpointE T f (base++sumRows (digs π t))

/-- Every advance is in place under one root. -/
def Placed (T : ℕ → Pat) (π : ι → Pat) : Prop := ∃ n, ∀ f, InPlace (ceilingRows T n) (Product.advance (π f))

theorem root_factor (T : ℕ → Pat) (n : ℕ) : InPlace (ceilingRows T n) factorRows :=
  .pre (List.prefix_append ..) (.refl _)

theorem nameT_sound (g : Jumps T F) (ok : Good κ π) (pl : Placed T π) {t : Te ι} (h : Nf κ t)
    (e : nameT T π f t = some i) : denotesE T i (val κ t) := by
  obtain ⟨n,pl⟩ := pl
  exact endpointE_rank g e (digs_fits ok (ceiling_block (support g n)) (root_factor T n) pl h).1.body.rank

theorem nameT_settles (g : Jumps T F) (ok : Good κ π) (pl : Placed T π) {t : Te ι} (h : Nf κ t) :
    ∃ i, Settles (fun f => nameT T π f t) i ∧ denotesE T i (val κ t) := by
  obtain ⟨n,pl⟩ := pl
  have d := (digs_fits ok (ceiling_block (support g n)) (root_factor T n) pl h).1
  exact endpointE_settles g (Walk.Fits.tape_reach g d) d.body.rank

/-- A term over positions, read over `n` atoms and brought to normal form. -/
def norm (n : ℕ) : Te ℕ → Te (Fin n)
  | z => z
  | pw e r => place (norm n e) (norm n r)
  | ep k r => if h : k < n then place (ep ⟨k,h⟩ z) (norm n r) else norm n r

theorem norm_nf {κ : Fin n → O} [Fact (StrictMono κ)] : ∀ t : Te ℕ, Nf κ (norm n t)
  | z => trivial
  | pw e r => (place_spec (norm_nf e) (norm_nf r)).1
  | ep k r => by
    unfold norm
    split_ifs
    · exact (place_spec (nf_atom _) (norm_nf r)).1
    · exact norm_nf r

def up {n : ℕ} : Te (Fin n) → Te ℕ
  | z => z
  | pw e r => pw (up e) (up r)
  | ep k r => ep k.1 (up r)

theorem norm_up {κ : Fin n → O} [Fact (StrictMono κ)] : ∀ {t : Te (Fin n)}, Nf κ t → norm n (up t) = t
  | z,_ => rfl
  | pw e r,h => by
    refine val_inj (norm_nf (κ:=κ) _) h ?_
    rw [up,norm,norm_up h.1,norm_up h.2.1,(place_spec h.1 h.2.1).2,val]
  | ep k r,h => by
    refine val_inj (norm_nf (κ:=κ) _) h ?_
    rw [up,norm,dif_pos k.2,norm_up h.1,(place_spec (nf_atom _) h.1).2,val_atom,eps_fix,val]

end Te

/-! ## The enumeration -/

def lst : ℕ → ℕ → List ℕ
  | 0,_ => []
  | d+1,c => c.unpair.1 :: lst d c.unpair.2

theorem lst_onto : ∀ L : List ℕ, ∃ c, lst L.length c = L
  | [] => ⟨0,rfl⟩
  | a::L => by
    obtain ⟨c,h⟩ := lst_onto L
    exact ⟨Nat.pair a c,by simp [lst,h]⟩

def trm : ℕ → ℕ → Te ℕ
  | 0,_ => .z
  | d+1,c => match c.unpair.1 with
    | 0 => .z
    | 1 => .pw (trm d c.unpair.2.unpair.1) (trm d c.unpair.2.unpair.2)
    | k+2 => .ep k (trm d c.unpair.2)

theorem trm_onto : ∀ (t : Te ℕ) (d : ℕ), t.sz ≤ d → ∃ c, trm d c = t
  | .z,0,_ => ⟨0,rfl⟩
  | .z,d+1,_ => ⟨Nat.pair 0 0,by simp [trm]⟩
  | .pw e r,d,h => by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by simp only [Te.sz] at h; omega)
    simp only [Te.sz] at h
    obtain ⟨a,p⟩ := trm_onto e d (by omega)
    obtain ⟨b,q⟩ := trm_onto r d (by omega)
    exact ⟨Nat.pair 1 (Nat.pair a b),by simp [trm,p,q]⟩
  | .ep k r,d,h => by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by simp only [Te.sz] at h; omega)
    simp only [Te.sz] at h
    obtain ⟨b,q⟩ := trm_onto r d (by omega)
    exact ⟨Nat.pair (k+2) b,by simp [trm,q]⟩

abbrev Cand := List ℕ × Te ℕ × Te ℕ

/-- Candidates tried first: the first two table entries themselves. -/
def firstCands : List Cand :=
  [([0],.ep 0 .z,.ep 0 .z),([1],.ep 0 .z,.ep 0 .z),([0,1],.ep 0 .z,.ep 1 .z),([0,1],.ep 1 .z,.ep 0 .z),
    ([1,0],.ep 0 .z,.ep 1 .z),([1,0],.ep 1 .z,.ep 0 .z)]

def codeCand (c : ℕ) : Cand :=
  let l := c.unpair.1
  let s := c.unpair.2.unpair.1
  let t := c.unpair.2.unpair.2
  (lst l.unpair.1 l.unpair.2,trm s.unpair.1 s.unpair.2,trm t.unpair.1 t.unpair.2)

def cand (c : ℕ) : Cand := firstCands.getD c (codeCand (c-6))

theorem cand_onto (L : List ℕ) (s t : Te ℕ) : ∃ c, cand c = (L,s,t) := by
  obtain ⟨a,ha⟩ := lst_onto L
  obtain ⟨p,hp⟩ := trm_onto s _ le_rfl
  obtain ⟨q,hq⟩ := trm_onto t _ le_rfl
  refine ⟨Nat.pair (Nat.pair L.length a) (Nat.pair (Nat.pair s.sz p) (Nat.pair t.sz q))+6,?_⟩
  rw [cand,List.getD_eq_default _ _ (by simp [firstCands]),Nat.add_sub_cancel]
  simp [codeCand,ha,hp,hq]

/-! ## The operations -/

inductive Op | exp | mul | pow
  deriving DecidableEq

noncomputable def Op.ord : Op → O → O → O
  | .exp,x,_ => ω^x
  | .mul,x,y => x*y
  | .pow,x,y => x^y

def Op.on {ι : Type} [LinearOrder ι] : Op → Te ι → Te ι → Te ι
  | .exp,s,_ => .pow s
  | .mul,s,t => .mulT s t
  | .pow,s,t => .opowT s t

theorem Op.on_spec {ι : Type} [LinearOrder ι] {κ : ι → O} [Fact (StrictMono κ)] (o : Op) {s t : Te ι}
    (h : Te.Nf κ s) (k : Te.Nf κ t) :
    Te.Nf κ (o.on s t) ∧ Te.val κ (o.on s t) = o.ord (Te.val κ s) (Te.val κ t) := by
  cases o
  exacts [Te.pow_spec h,Te.mulT_spec h k,Te.opowT_spec h k]

/-- The table: blocks of epsilon rank whose advance lies in the cone of a chain root. -/
def AtomsOk (T : ℕ → Pat) (A : ℕ → Pat) : Prop :=
  ∀ k, ∃ e n, Block (A k) (ε_ e) ∧ Reaches (family T n) (stem++Product.advance (A k))

/-- The table entries at the positions in `L` have increasing ranks, by comparison of names. -/
def Rising (T : ℕ → Pat) (A : ℕ → Pat) (f : ℕ) (L : List ℕ) : Prop :=
  L.Pairwise fun a b => lessB T f (A a) (A b) = some true

instance (T A f L) : Decidable (Rising T A f L) := by unfold Rising; infer_instance

def atomsAt (A : ℕ → Pat) (L : List ℕ) (m : Fin L.length) : Pat := A (L.get m)

/-- One candidate: read the two names, then name the value of the operation. -/
def tryAt (T : ℕ → Pat) (A : ℕ → Pat) (o : Op) (f : ℕ) (i j : CutAddr) (c : Cand) : Option CutAddr :=
  if Rising T A f c.1 then
    let π := atomsAt A c.1
    let s := Te.norm c.1.length c.2.1
    let t := Te.norm c.1.length c.2.2
    (Te.nameT T π f s).bind fun a => (Te.nameT T π f t).bind fun b =>
      if cmpE T a i = .eq ∧ cmpE T b j = .eq then Te.nameT T π f (o.on s t) else none
  else none

/-- **The operation on names.** -/
def opR (T : ℕ → Pat) (A : ℕ → Pat) (o : Op) (f : ℕ) (i j : CutAddr) : Option CutAddr :=
  firstSome (fun c => tryAt T A o f i j (cand c)) f

/-- **ω^x on names.** -/
def expR (T : ℕ → Pat) (A : ℕ → Pat) (f : ℕ) (i : CutAddr) : Option CutAddr := opR T A .exp f i i

/-! ## The closure -/

/-- 0 and the ranks of the table, closed under addition and ω^x. -/
inductive Cl (A : ℕ → Pat) : O → Prop
  | zero : Cl A 0
  | atom {k : ℕ} {x : O} (h : Block (A k) x) : Cl A x
  | add {x y : O} (p : Cl A x) (q : Cl A y) : Cl A (x+y)
  | exp {x : O} (p : Cl A x) : Cl A (ω^x)

section
variable (ok : AtomsOk T A)

noncomputable def ind (ok : AtomsOk T A) (k : ℕ) : O := (ok k).choose

include ok

theorem ind_block (k : ℕ) : Block (A k) (ε_ (ind ok k)) := (ok k).choose_spec.choose_spec.1

omit ok in
theorem family_reach (g : Jumps T F) {P : Pat} (h : n ≤ m) (r : Reaches (family T n) P) :
    Reaches (family T m) P :=
  (reach_pre (rootAt g m).1 (ordered h) (rootAt g n).1.valid.base_len).trans r

theorem ind_place (g : Jumps T F) (k : ℕ) : ∃ n, ∀ m, n ≤ m →
    InPlace (ceilingRows T m) (Product.advance (A k)) := by
  obtain ⟨n,b,r⟩ := (ok k).choose_spec
  refine ⟨n,fun m l => ?_⟩
  have c := ceiling_block (support g m)
  exact inplace_complete _ (raw_calls_accessible c.rank) c (.refl _)
    (b.advance (omega0_lt_epsilon _).le).linked (family_reach g l r)

theorem ind_reach (g : Jumps T F) (k : ℕ) : ∃ n, ∀ m, n ≤ m → Reaches (family T m) (stem++A k) := by
  obtain ⟨n,h⟩ := ind_place ok g k
  refine ⟨n,fun m l => (stem_root T m).trans (InPlace.reaches ((h m l).trans (.pre ?_ (.refl _)))
    (ceiling_block (support g m)))⟩
  unfold Product.advance closeAt
  rw [List.append_assoc]
  exact List.prefix_append ..

theorem less_ev (g : Jumps T F) (a b : ℕ) : ∃ N, ∀ f, N ≤ f →
    (lessB T f (A a) (A b) = some true ↔ ind ok a < ind ok b) := by
  obtain ⟨n,h⟩ := ind_reach ok g a
  obtain ⟨m,k⟩ := ind_reach ok g b
  have p := ind_block ok a
  have q := ind_block ok b
  obtain ⟨o,N,s⟩ := lessB_settles g p q (h _ (le_max_left n m)) (k _ (le_max_right n m))
  refine ⟨N,fun f l => ?_⟩
  have w := lessB_sound g p q (s f l)
  rw [base_step.normal.strictMono.lt_iff_lt] at w
  have e := s f l
  dsimp only at e
  rw [e,←w]; simp

theorem rising_ev (g : Jumps T F) : ∀ L : List ℕ, ∃ N, ∀ f, N ≤ f →
    (Rising T A f L ↔ L.Pairwise fun a b => ind ok a < ind ok b)
  | [] => ⟨0,fun _ _ => by simp [Rising]⟩
  | a::L => by
    obtain ⟨N,h⟩ := rising_ev g L
    have : ∀ L : List ℕ, ∃ M, ∀ f, M ≤ f → ∀ b ∈ L,
        (lessB T f (A a) (A b) = some true ↔ ind ok a < ind ok b) := by
      intro L
      induction L with
      | nil => exact ⟨0,fun _ _ _ m => by cases m⟩
      | cons b L ih =>
        obtain ⟨M,k⟩ := ih
        obtain ⟨K,q⟩ := less_ev ok g a b
        refine ⟨max M K,fun f l c m => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        exacts [q f (by omega),k f (by omega) c m]
    obtain ⟨M,k⟩ := this L
    refine ⟨max N M,fun f l => ?_⟩
    have u := h f (by omega)
    unfold Rising at u ⊢
    rw [List.pairwise_cons,List.pairwise_cons,u]
    exact and_congr_left fun _ => forall₂_congr fun b m => k f (by omega) b m

theorem rising_true (g : Jumps T F) {L : List ℕ} (h : Rising T A f L) :
    L.Pairwise fun a b => ind ok a < ind ok b := by
  refine List.Pairwise.imp (fun {a b} e => ?_) h
  have w := (lessB_sound g (ind_block ok a) (ind_block ok b) e).mp rfl
  exact base_step.normal.strictMono.lt_iff_lt.mp w

noncomputable def indAt (L : List ℕ) (m : Fin L.length) : O := ind ok (L.get m)

theorem indAt_mono {L : List ℕ} (h : L.Pairwise fun a b => ind ok a < ind ok b) :
    StrictMono (indAt ok L) := fun a b l => List.pairwise_iff_get.mp h a b l

theorem atoms_good (L : List ℕ) : Te.Good (indAt ok L) (atomsAt A L) := fun m => ind_block ok (L.get m)

theorem atoms_placed (g : Jumps T F) (L : List ℕ) : Te.Placed T (atomsAt A L) := by
  have : ∀ L : List ℕ, ∃ n, ∀ k ∈ L, ∀ m, n ≤ m → InPlace (ceilingRows T m) (Product.advance (A k)) := by
    intro L
    induction L with
    | nil => exact ⟨0,fun _ m => by cases m⟩
    | cons a L ih =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨m,k⟩ := ind_place ok g a
      refine ⟨max n m,fun b q r l => ?_⟩
      rcases List.mem_cons.mp q with rfl|q
      exacts [k r (by omega),h b q r (by omega)]
  obtain ⟨n,h⟩ := this L
  exact ⟨n,fun m => h _ (L.get_mem m) n le_rfl⟩

/-- Values of terms lie in the closure. -/
theorem val_cl (L : List ℕ) : ∀ t : Te (Fin L.length), Cl A (Te.val (indAt ok L) t)
  | .z => .zero
  | .pw e r => .add (.exp (val_cl L e)) (val_cl L r)
  | .ep k r => .add (.atom (ind_block ok (L.get k))) (val_cl L r)

/-- Every finite set of table entries is represented by a rising list. -/
theorem list_exists (S : List ℕ) : ∃ L : List ℕ, (L.Pairwise fun a b => ind ok a < ind ok b) ∧
    ∀ k ∈ S, ∃ m : Fin L.length, indAt ok L m = ind ok k := by
  classical
  let Z : Finset O := (S.map (ind ok)).toFinset
  have back : ∀ o : O, ∃ k, o ∈ Z → ind ok k = o := fun o => by
    by_cases h : o ∈ Z
    · obtain ⟨k,_,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨k,fun _ => e⟩
    · exact ⟨0,fun q => absurd q h⟩
  choose r hr using back
  refine ⟨(Z.sort (· ≤ ·)).map r,?_,?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} p q l => ?_) (Finset.sortedLT_sort Z).pairwise
    rw [hr a ((Finset.mem_sort _).mp p),hr b ((Finset.mem_sort _).mp q)]
    exact l
  · intro k m
    have z : ind ok k ∈ Z := List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,m,rfl⟩)
    have : r (ind ok k) ∈ (Z.sort (· ≤ ·)).map r := List.mem_map.mpr ⟨_,(Finset.mem_sort _).mpr z,rfl⟩
    obtain ⟨n,e⟩ := List.mem_iff_get.mp this
    exact ⟨n,by rw [indAt,e,hr _ z]⟩

/-- An element of the closure uses finitely many entries. -/
theorem cl_finite (h : Cl A x) : ∃ S : List ℕ, ∀ (L : List ℕ) [Fact (StrictMono (indAt ok L))],
    (∀ k ∈ S, ∃ m : Fin L.length, indAt ok L m = ind ok k) →
    ∃ t, Te.Nf (indAt ok L) t ∧ Te.val (indAt ok L) t = x := by
  induction h with
  | zero => exact ⟨[],fun L _ _ => ⟨.z,trivial,rfl⟩⟩
  | @atom k x b =>
    refine ⟨[k],fun L _ h => ?_⟩
    obtain ⟨m,e⟩ := h k List.mem_cons_self
    refine ⟨.ep m .z,Te.nf_atom m,?_⟩
    rw [Te.val_atom,e]
    exact hasRankRaw_unique (ind_block ok k).rank b.rank
  | add _ _ p q =>
    obtain ⟨S,p⟩ := p
    obtain ⟨S',q⟩ := q
    refine ⟨S++S',fun L _ h => ?_⟩
    obtain ⟨s,a,u⟩ := p L fun k m => h k (List.mem_append_left _ m)
    obtain ⟨t,b,v⟩ := q L fun k m => h k (List.mem_append_right _ m)
    obtain ⟨c,w⟩ := Te.add_spec a b
    exact ⟨_,c,by rw [w,u,v]⟩
  | exp _ p =>
    obtain ⟨S,p⟩ := p
    refine ⟨S,fun L _ h => ?_⟩
    obtain ⟨s,a,u⟩ := p L h
    obtain ⟨c,w⟩ := Te.pow_spec a
    exact ⟨_,c,by rw [w,u]⟩

/-! ## The theorems -/

theorem tryAt_spec (g : Jumps T F) {o : Op} (d : denotesE T i x) (e : denotesE T j y) {c : Cand}
    (h : tryAt T A o f i j c = some k) : Cl A x ∧ Cl A y ∧ denotesE T k (o.ord x y) := by
  unfold tryAt at h
  split at h
  swap; · cases h
  next r =>
  haveI : Fact (StrictMono (indAt ok c.1)) := ⟨indAt_mono ok (rising_true ok g r)⟩
  have G := atoms_good ok c.1
  have Q := atoms_placed ok g c.1
  dsimp only at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap; · cases h
  next w =>
  have ns := Te.norm_nf (κ:=indAt ok c.1) c.2.1
  have nt := Te.norm_nf (κ:=indAt ok c.1) c.2.2
  have ex := (cmpE_spec g (Te.nameT_sound g G Q ns ha) d)
  have ey := (cmpE_spec g (Te.nameT_sound g G Q nt hb) e)
  rw [w.1] at ex
  rw [w.2] at ey
  have ex : _ = x := ex
  have ey : _ = y := ey
  obtain ⟨u,v⟩ := o.on_spec ns nt
  have z := Te.nameT_sound g G Q u h
  rw [v,ex,ey] at z
  exact ⟨ex ▸ val_cl ok _ _,ey ▸ val_cl ok _ _,z⟩

/-- **Soundness.** -/
theorem opR_sound (g : Jumps T F) {o : Op} (d : denotesE T i x) (e : denotesE T j y)
    (h : opR T A o f i j = some k) : denotesE T k (o.ord x y) :=
  (firstSome_some h).elim fun _ h => (tryAt_spec ok g d e h).2.2

/-- **An answer is given only on the closure.** -/
theorem opR_only (g : Jumps T F) {o : Op} (d : denotesE T i x) (e : denotesE T j y)
    (h : opR T A o f i j = some k) : Cl A x ∧ Cl A y :=
  (firstSome_some h).elim fun _ h => ⟨(tryAt_spec ok g d e h).1,(tryAt_spec ok g d e h).2.1⟩

theorem tryAt_ev (g : Jumps T F) (o : Op) (i j : CutAddr) (c : Cand) :
    Ev fun f => tryAt T A o f i j c := by
  obtain ⟨N,r⟩ := rising_ev ok g c.1
  by_cases h : c.1.Pairwise fun a b => ind ok a < ind ok b
  · haveI : Fact (StrictMono (indAt ok c.1)) := ⟨indAt_mono ok h⟩
    have G := atoms_good ok c.1
    have Q := atoms_placed ok g c.1
    have ns := Te.norm_nf (κ:=indAt ok c.1) c.2.1
    have nt := Te.norm_nf (κ:=indAt ok c.1) c.2.2
    have w : Ev fun f => (Te.nameT T (atomsAt A c.1) f (Te.norm c.1.length c.2.1)).bind fun a =>
        (Te.nameT T (atomsAt A c.1) f (Te.norm c.1.length c.2.2)).bind fun b =>
          if cmpE T a i = .eq ∧ cmpE T b j = .eq then
            Te.nameT T (atomsAt A c.1) f (o.on (Te.norm c.1.length c.2.1) (Te.norm c.1.length c.2.2))
          else none :=
      .bind (.of (Te.nameT_settles g G Q ns).choose_spec.1) fun _ a _ =>
        .bind (.of (Te.nameT_settles g G Q nt).choose_spec.1) fun _ b _ =>
          .cond (.of (Te.nameT_settles g G Q (o.on_spec ns nt).1).choose_spec.1)
    obtain ⟨M,s,w⟩ := w
    refine ⟨max N M,s,fun f l => ?_⟩
    exact (if_pos ((r f (by omega)).mpr h)).trans (w f (by omega))
  · refine ⟨N,none,fun f l => ?_⟩
    exact if_neg fun q => h ((r f l).mp q)

theorem tryAt_hits (g : Jumps T F) (o : Op) (d : denotesE T i x) (e : denotesE T j y)
    (hx : Cl A x) (hy : Cl A y) : ∃ c, Some' fun f => tryAt T A o f i j c := by
  obtain ⟨S,p⟩ := cl_finite ok hx
  obtain ⟨S',q⟩ := cl_finite ok hy
  obtain ⟨L,r,s⟩ := list_exists ok (S++S')
  haveI : Fact (StrictMono (indAt ok L)) := ⟨indAt_mono ok r⟩
  have G := atoms_good ok L
  have Q := atoms_placed ok g L
  obtain ⟨t,nt,vt⟩ := p L fun k m => s k (List.mem_append_left _ m)
  obtain ⟨u,nu,vu⟩ := q L fun k m => s k (List.mem_append_right _ m)
  obtain ⟨a,⟨N₁,sa⟩,da⟩ := Te.nameT_settles g G Q nt
  obtain ⟨b,⟨N₂,sb⟩,db⟩ := Te.nameT_settles g G Q nu
  obtain ⟨v,⟨N₃,sv⟩,_⟩ := Te.nameT_settles g G Q (o.on_spec nt nu).1
  obtain ⟨N₄,r'⟩ := rising_ev ok g L
  refine ⟨(L,t.up,u.up),max (max N₁ N₂) (max N₃ N₄),fun f l => ?_⟩
  have ca : cmpE T a i = .eq := (cmpE_spec g da d).eq_eq.mpr vt
  have cb : cmpE T b j = .eq := (cmpE_spec g db e).eq_eq.mpr vu
  unfold tryAt
  dsimp only
  rw [if_pos ((r' f (by omega)).mpr r),Te.norm_up nt,Te.norm_up nu]
  have sa := sa f (by omega)
  have sb := sb f (by omega)
  have sv := sv f (by omega)
  dsimp only at sa sb sv
  rw [sa,Option.bind_some,sb,Option.bind_some,if_pos ⟨ca,cb⟩,sv]
  rfl

/-- **Halting on the closure**: all large budgets give one and the same name. -/
theorem opR_settles (g : Jumps T F) (o : Op) (d : denotesE T i x) (e : denotesE T j y)
    (hx : Cl A x) (hy : Cl A y) :
    ∃ k, Settles (fun f => opR T A o f i j) k ∧ denotesE T k (o.ord x y) := by
  obtain ⟨c,N,h⟩ := tryAt_hits ok g o d e hx hy
  obtain ⟨n,q⟩ := cand_onto c.1 c.2.1 c.2.2
  obtain rfl : cand n = c := q
  obtain ⟨r,M,s⟩ := (Ev.first (fun c => tryAt_ev ok g o i j (cand c)) (n+1)).settle
    ⟨N,fun f l => firstSome_hits (h f l) (Nat.lt_succ_self n)⟩
  have t : ∀ f, max M (n+1) ≤ f → opR T A o f i j = some r := fun f l =>
    firstSome_stable (by omega) (s f (by omega))
  exact ⟨r,⟨_,t⟩,opR_sound ok g d e (t _ le_rfl)⟩

/-- **ω^x on names.** On a name of `x` the program settles exactly when `x` lies in the closure of the
table, and the answer then names ω^x. -/
theorem expR_iff (g : Jumps T F) (d : denotesE T i x) :
    (∃ k, Settles (fun f => expR T A f i) k ∧ denotesE T k (ω^x)) ↔ Cl A x := by
  constructor
  · rintro ⟨k,⟨N,h⟩,_⟩
    exact (opR_only ok g d d (h N le_rfl)).1
  · intro h
    exact opR_settles ok g .exp d d h h

end

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR_only
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.expR_iff

import LogicUnity.CrossRepo.RoadCrossRootWqoWtm
/-!
# CROSS-ROOT: sums, powers and the largest epsilon number of the terms of the wider class
* `Tm.eps_form`: a normal term whose value is an epsilon number is an atom.
* `add_spec`, `pow_spec`, `mulPow_spec`: sum, `ω^a`, `a·ω^b`.
* `tp_spec`: the largest epsilon number up to the value.
-/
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
namespace Wide
variable {x y a b s r : O}

theorem vz : Tm.z.val = 0 := by rw [Tm.val]
theorem vat (a : At) : (Tm.at a .z).val = a.val := by rw [Tm.val,vz,add_zero]
theorem nz_z : Tm.z.Nf := by rw [Tm.Nf]; trivial

def cons (e r : Tm) : Tm := match e with
  | .at a .z => .at a r
  | _ => .pw e r

def split : Tm → Option (Tm × Tm)
  | .z => none
  | .pw e r => some (e,r)
  | .at a r => some (.at a .z,r)

theorem val_cons (e r : Tm) : (cons e r).val = (ω:O)^e.val + r.val := by
  unfold cons
  split
  · rw [Tm.val,vat,At.val_eps]
  · rw [Tm.val]

/-- **An epsilon number in normal form is an atom.** -/
theorem Tm.eps_form {e : Tm} (h : e.Nf) (x : (ω:O)^e.val = e.val) : ∃ a, e = .at a .z := by
  have key : ∀ {a s : O}, e.val = ω^a+s → s < ω^(a+1) → e.val = a ∧ s = 0 := by
    intro a s q l
    exact head_inj (x:=e.val) (s:=0) (opow_pos _ omega0_pos) l (by rw [add_zero,x,q]) |>.imp id Eq.symm
  cases e with
  | z => rw [vz,opow_zero] at x; exact absurd x one_ne_zero
  | pw e r =>
    obtain ⟨a,_⟩ := key (a:=e.val) (s:=r.val) (by rw [Tm.val]) h.2.2.1
    exact absurd (by rw [a] at x; exact x) h.2.2.2
  | «at» f r =>
    obtain ⟨_,b⟩ := key (a:=f.val) (s:=r.val) (by rw [Tm.val,f.val_eps]) h.2.2
    exact ⟨f,by rw [Tm.val_eq_zero b]⟩

theorem nf_atom {a : At} (h : a.Nf) : (Tm.at a .z).Nf := ⟨h,nz_z,by rw [vz]; exact opow_pos _ omega0_pos⟩

theorem nf_cons {e r : Tm} (h : e.Nf) (k : r.Nf) (l : r.val < ω^(e.val+1)) : (cons e r).Nf := by
  by_cases x : (ω:O)^e.val = e.val
  · obtain ⟨f,rfl⟩ := Tm.eps_form h x
    exact ⟨h.1,k,by rwa [vat] at l⟩
  · have c : cons e r = .pw e r := by
      unfold cons
      split
      next a => exact absurd (by rw [vat,At.val_eps]) x
      · rfl
    rw [c]; exact ⟨h,k,l,x⟩

theorem nf_split {t e r : Tm} (h : t.Nf) (s : split t = some (e,r)) :
    t = cons e r ∧ e.Nf ∧ r.Nf ∧ r.val < ω^(e.val+1) := by
  cases t with
  | z => cases s
  | pw a b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj s)
    refine ⟨?_,h.1,h.2.1,h.2.2.1⟩
    unfold cons
    split
    next a => exact absurd (by rw [vat,At.val_eps]) h.2.2.2
    · rfl
  | «at» f b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj s)
    exact ⟨rfl,nf_atom h.1,h.2.1,by rw [vat]; exact h.2.2⟩

theorem split_none {t : Tm} (s : split t = none) : t = .z := by cases t <;> simp_all [split]

theorem head_le {e : Tm} (r : Tm) : ω^e.val ≤ (cons e r).val := by rw [val_cons]; exact le_self_add

theorem head_lt {e r : Tm} (l : r.val < ω^(e.val+1)) : (cons e r).val < ω^(e.val+1) := by
  rw [val_cons]
  exact isPrincipal_add_omega0_opow _
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l

/-- ω^e + s in normal form. -/
def place (e s : Tm) : Tm :=
  match split s with
  | none => cons e .z
  | some (e',_) => if cmpT e e' = .lt then s else cons e s

theorem place_spec {e s : Tm} (h : e.Nf) (k : s.Nf) : (place e s).Nf ∧ (place e s).val = ω^e.val + s.val := by
  unfold place
  cases q : split s with
  | none =>
    obtain rfl := split_none q
    exact ⟨nf_cons h nz_z (by rw [vz]; exact opow_pos _ omega0_pos),val_cons _ _⟩
  | some p =>
    obtain ⟨e',r⟩ := p
    obtain ⟨eq,he,_,lr⟩ := nf_split k q
    dsimp only
    split_ifs with c
    · have lt := (cmpT_lt h he).mp c
      refine ⟨k,(Ordinal.add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr lt) ?_).symm⟩
      rw [eq]; exact head_le r
    · have le : e'.val ≤ e.val := not_lt.mp fun l => c ((cmpT_lt h he).mpr l)
      refine ⟨nf_cons h k ?_,val_cons _ _⟩
      rw [eq]
      exact (head_lt lr).trans_le (opow_le_opow_right omega0_pos (add_le_add_left le 1))

def add : Tm → Tm → Tm
  | .z,b => b
  | .pw e r,b => place e (add r b)
  | .at f r,b => place (.at f .z) (add r b)

theorem add_spec : ∀ {a b : Tm}, a.Nf → b.Nf → (add a b).Nf ∧ (add a b).val = a.val + b.val
  | .z,b,_,k => ⟨k,by rw [vz,zero_add]; rfl⟩
  | .pw e r,b,h,k => by
    obtain ⟨p,q⟩ := add_spec h.2.1 k
    obtain ⟨u,v⟩ := place_spec h.1 p
    exact ⟨u,by rw [add,v,q,Tm.val,add_assoc]⟩
  | .at f r,b,h,k => by
    obtain ⟨p,q⟩ := add_spec h.2.1 k
    obtain ⟨u,v⟩ := place_spec (nf_atom h.1) p
    exact ⟨u,by rw [add,v,q,vat,f.val_eps,Tm.val,add_assoc]⟩

/-- ω^e. -/
def pow (e : Tm) : Tm := cons e .z
theorem pow_spec {e : Tm} (h : e.Nf) : (pow e).Nf ∧ (pow e).val = ω^e.val :=
  ⟨nf_cons h nz_z (by rw [vz]; exact opow_pos _ omega0_pos),by rw [pow,val_cons,vz,add_zero]⟩

/-- The leading exponent. -/
def lead (t : Tm) : Tm := match split t with | none => .z | some (e,_) => e

theorem lead_spec {t : Tm} (h : t.Nf) (p : 0 < t.val) :
    (lead t).Nf ∧ ω^(lead t).val ≤ t.val ∧ t.val < ω^((lead t).val+1) := by
  unfold lead
  cases q : split t with
  | none => obtain rfl := split_none q; rw [vz] at p; exact absurd p (lt_irrefl _)
  | some w =>
    obtain ⟨e,r⟩ := w
    obtain ⟨eq,a,_,c⟩ := nf_split h q
    exact ⟨a,by rw [eq]; exact head_le r,by rw [eq]; exact head_lt c⟩

/-- a·ω^b for a positive a. -/
def mulPow (a b : Tm) : Tm := if b = .z then a else pow (add (lead a) b)

theorem mulPow_spec {a b : Tm} (h : a.Nf) (k : b.Nf) (p : 0 < a.val) :
    (mulPow a b).Nf ∧ (mulPow a b).val = a.val * ω^b.val := by
  unfold mulPow
  split_ifs with c
  · subst c; exact ⟨h,by rw [vz,opow_zero,mul_one]⟩
  · obtain ⟨u,v,w⟩ := lead_spec h p
    obtain ⟨m,n⟩ := add_spec u k
    obtain ⟨i,j⟩ := pow_spec m
    refine ⟨i,?_⟩
    have pos := Tm.pos_of c
    have g : Ordinal.log ω a.val = (lead a).val := by
      refine le_antisymm (Order.lt_add_one_iff.mp ?_) ?_
      · exact (lt_opow_iff_log_lt one_lt_omega0 p.ne').mp w
      · exact (opow_le_iff_le_log one_lt_omega0 p.ne').mp v
    have e := first_power p
    rw [g] at e
    rw [j,n,mul_power_of_first e pos]

/-! ## The largest epsilon number up to a value -/

def tp : Tm → Option At
  | .z => none
  | .pw e _ => tp e
  | .at a _ => some a

theorem tp_spec : ∀ {c : Tm}, c.Nf → (ω:O)^s = s → (s ≤ c.val ↔ ∃ a, tp c = some a ∧ s ≤ a.val)
  | .z,_,es => by
    rw [vz]
    refine ⟨fun h => ?_,fun ⟨a,h,_⟩ => by cases h⟩
    rw [nonpos_iff_eq_zero.mp h,opow_zero] at es
    exact absurd es one_ne_zero
  | .pw e r,h,es => by
    rw [tp,← tp_spec h.1 es,Tm.val]
    constructor
    · intro l
      refine not_lt.mp fun q => absurd l (not_le.mpr ?_)
      have w := lt_by_head (t:=0) q h.2.2.1
      rwa [es,add_zero] at w
    · exact fun l => (l.trans (right_le_opow _ one_lt_omega0)).trans le_self_add
  | .at a r,h,es => by
    rw [tp,Tm.val]
    constructor
    · intro l
      refine ⟨a,rfl,not_lt.mp fun q => absurd l (not_le.mpr ?_)⟩
      have w := lt_by_head (t:=0) q h.2.2
      rwa [es,add_zero,a.val_eps] at w
    · rintro ⟨b,q,l⟩
      obtain rfl := Option.some.inj q
      exact l.trans le_self_add

theorem tp_nf : ∀ {c : Tm} {a : At}, c.Nf → tp c = some a → a.Nf ∧ a.val ≤ c.val
  | .z,_,_,e => by cases e
  | .pw e r,a,h,q => by
    obtain ⟨u,v⟩ := tp_nf (c:=e) h.1 q
    exact ⟨u,by rw [Tm.val]; exact (v.trans (right_le_opow _ one_lt_omega0)).trans le_self_add⟩
  | .at b r,a,h,q => by
    obtain rfl := Option.some.inj q
    exact ⟨h.1,by rw [Tm.val]; exact le_self_add⟩

/-! ## Numbers and old terms -/

/-- Small terms, below `ε₀`. -/
def small (t : Tm) : Bool := cmpTA t (.ix .z) == .lt
/-- Terms from the seed on. -/
def large (t : Tm) : Bool := cmpTA t .sd != .lt
theorem ix0_nf : (At.ix .z).Nf := ⟨nz_z,by rw [vz]; exact (epsilon_pos _).ne'⟩
theorem sd_nf : At.sd.Nf := trivial
theorem small_iff {t : Tm} (h : t.Nf) : small t = true ↔ t.val < ε₀ := by
  rw [small,beq_iff_eq,cmpTA_lt h ix0_nf,At.ix_fix,vz]
theorem large_iff {t : Tm} (h : t.Nf) : large t = true ↔ coreBound ≤ t.val := by
  rw [large,bne_iff_ne,ne_eq,cmpTA_lt h sd_nf,not_lt,At.val]

/-- ω^x + … for a number. -/
def ofNat : ℕ → Tm
  | 0 => .z
  | n+1 => .pw .z (ofNat n)

def ofTe {ι : Type} (f : ι → At) : Te ι → Tm
  | .z => .z
  | .pw e r => .pw (ofTe f e) (ofTe f r)
  | .ep i r => .at (f i) (ofTe f r)

theorem ofTe_spec {ι : Type} {κ : ι → O} {f : ι → At} (nf : ∀ i, (f i).Nf) (hv : ∀ i, (f i).val = ε_ (κ i)) :
    ∀ {t : Te ι}, Te.Nf κ t → (ofTe f t).Nf ∧ (ofTe f t).val = Te.val κ t
  | .z,_ => ⟨nz_z,vz⟩
  | .pw e r,h => by
    obtain ⟨u,v⟩ := ofTe_spec nf hv h.1
    obtain ⟨u',v'⟩ := ofTe_spec nf hv h.2.1
    exact ⟨⟨u,u',by rw [v,v']; exact h.2.2.1,by rw [v]; exact h.2.2.2⟩,by rw [ofTe,Tm.val,v,v']; rfl⟩
  | .ep i r,h => by
    obtain ⟨u,v⟩ := ofTe_spec nf hv h.1
    exact ⟨⟨nf i,u,by rw [v,hv]; exact h.2⟩,by rw [ofTe,Tm.val,v,hv]; rfl⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

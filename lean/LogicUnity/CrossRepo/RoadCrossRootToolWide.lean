import LogicUnity.CrossRepo.RoadCrossRootWqoYall

/-!
# CROSS-ROOT: the classes `OrdW` and `OrdA`, and the terms of `OrdW`, for the tape tool

* `inW`, `inA`: the searches for the two classes, with yes, no, or no answer yet. `inW_yes`, `inW_no`, `inW_halts`; `inA_yes`, `inA_no`, `inA_halts`.
* `WT`: a normal term of `OrdW` with its proof; sum, product, power, comparison. `MadeW`: what is said of its tape. **`WT.made`**: the tape is `tapeT`, or no tape of `OrdW` has this rank.
* `ReadW P s`: `s` was read from `P`. **`canonW_made`**, **`opW_made`**, `orderW_spec`.
* `mkO`: the first point of a step, in normal form (`mkO_spec`); with `mkI` and `mkM` this gives every epsilon number that can be typed.
* **`Ty`**: what can be typed. `Ty.nt`: its normal term; **`Ty.nt_val`**: it has the value of what was typed. By its definition it is missing only if a
  point occurs whose first two arguments are not epsilon numbers from the seed on (no theorem says this).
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
namespace Wide
namespace Ask
variable {P Q : Pat} {x y : O} {i k f : ℕ} {p q : At} {c : Tm}

/-! ## The first point of a step -/

/-- The point number 0. -/
def mkO (i : ℕ) (p q : At) : At := match q with
  | .mv j p' q' d => let a := At.mv j p' q' d
    if cmpA p a = .lt ∧ (i < j ∨ (i = j ∧ cmpA p p' = .lt)) then a else .mv i p q .z
  | _ => .mv i p q .z

theorem mkO_spec (k : KNf p q) : (mkO i p q).Nf ∧ (mkO i p q).val = sectionAfter (stage εF i) p.val q.val 0 := by
  have jj := support epsilon_jump i
  have go : sectionAfter (stage εF i) p.val q.val 0 ≠ q.val → (At.mv i p q .z).Nf ∧ (At.mv i p q .z).val =
      sectionAfter (stage εF i) p.val q.val 0 := fun ne => by
    have lq : q.val < sectionAfter (stage εF i) p.val q.val 0 := lt_of_le_of_ne (reach_coeff jj.normal jj.eps (sec_mem i p q 0).2) ne.symm
    exact ⟨⟨k.pos,k.coef,nz_z,k.lp,by rw [Tm.val]; exact lq,by rw [Tm.val]; exact zero_le.trans_lt lq⟩,by rw [At.val,Tm.val]⟩
  have bad : sectionAfter (stage εF i) p.val q.val 0 = q.val → ∃ j p' q' d, q = .mv j p' q' d ∧
      p.val < q.val ∧ (i < j ∨ (i = j ∧ p.val < p'.val)) := by
    intro e
    obtain ⟨g,m⟩ := sec_mem i p q 0
    rw [e] at g m
    have es := mem_eps m
    have fx := point_fix q.val_pos (one_lt_eps es) m
    have nq := k.coef
    have ps := q.val_pos
    cases q with
    | sd => rw [At.val] at g; exact absurd k.lp (not_le.mpr g)
    | ix d => exact absurd rfl (ix_ne nq fx)
    | mv j p' q' d =>
      refine ⟨j,p',q',d,rfl,g,?_⟩
      obtain ⟨np',nq',nc,_,lq',lc⟩ := id nq
      rw [← At.val] at lq' lc
      by_cases same : i = j ∧ p = p' ∧ At.mv j p' q' d = q'
      · exact absurd (congrArg At.val same.2.2) lq'.ne'
      · rcases kle_total k.pos nq np' nq' same with (h|h|h)|lt
        · exact .inl h
        · exact .inr h
        · exact absurd lq' (not_lt.mpr h.2.2.le)
        · have j' := support epsilon_jump j
          have f' := lower_fixed epsilon_jump ps m lt (At.mv_gt j p' q' d) lq'
          have w := (point_le_head j'.normal j'.eps f' (At.mv_gt j p' q' d) es d.val).mp (by rw [At.val])
          exact absurd w (not_le.mpr lc)
  unfold mkO
  split
  next j p' q' d =>
    have nq := k.coef
    dsimp only
    split_ifs with t
    · refine ⟨nq,?_⟩
      have a := (cmpA_lt k.pos nq).mp t.1
      have dg : Diag p.val (stage εF i) (At.mv j p' q' d).val = (At.mv j p' q' d).val := by
        rcases t.2 with h|⟨rfl,h⟩
        · exact dia_stage h p' q' d a
        · exact dia_pos p' q' d ((cmpA_lt k.pos nq.1).mp h)
      exact (((sectionAfter_cmp_of_diag jj.normal jj.eps a dg (b:=(At.mv j p' q' d).val) (c:=0)).2.1 rfl).1 rfl).symm
    · refine go fun e => t ?_
      obtain ⟨j1,p1,q1,d1,eq,a,b⟩ := bad e
      injection eq with e1 e2 e3 e4
      subst e1 e2 e3 e4
      exact ⟨(cmpA_lt k.pos nq).mpr a,b.imp id fun h => ⟨h.1,(cmpA_lt k.pos nq.1).mpr h.2⟩⟩
  next n =>
    refine go fun e => ?_
    obtain ⟨j1,p1,q1,d1,eq,_⟩ := bad e
    exact n _ _ _ _ eq

/-! ## Terms -/

/-- A normal term over the normal epsilon numbers. -/
structure WT where
  t : Te NA
  nf : Nw t

noncomputable def WT.val (s : WT) : O := vw s.t
/-- The normal term, as a term `Tm`. -/
def WT.tm (s : WT) : Tm := back s.t
def WT.add (s u : WT) : WT := ⟨Te.add s.t u.t,(Te.add_spec s.nf u.nf).1⟩
def WT.mul (s u : WT) : WT := ⟨Te.mulT s.t u.t,(Te.mulT_spec s.nf u.nf).1⟩
def WT.pow (s u : WT) : WT := ⟨Te.opowT s.t u.t,(Te.opowT_spec s.nf u.nf).1⟩
def WT.cmp (s u : WT) : Ordering := Te.cmp s.t u.t
theorem WT.add_val (s u : WT) : (s.add u).val = s.val + u.val := (Te.add_spec s.nf u.nf).2
theorem WT.mul_val (s u : WT) : (s.mul u).val = s.val * u.val := (Te.mulT_spec s.nf u.nf).2
theorem WT.pow_val (s u : WT) : (s.pow u).val = s.val ^ u.val := (Te.opowT_spec s.nf u.nf).2
theorem WT.cmp_spec (s u : WT) : (s.cmp u).Compares s.val u.val := Te.cmp_spec s.nf u.nf
theorem WT.tm_spec (s : WT) : s.tm.Nf ∧ s.tm.val = s.val := back_spec s.nf

def WT.ofTm (t : Tm) (h : t.Nf) : WT := ⟨toW t h,(toW_spec t h).1⟩
theorem WT.ofTm_val {t : Tm} (h : t.Nf) : (WT.ofTm t h).val = t.val := (toW_spec t h).2

/-- The tape of the term, if its value is a rank of `OrdW`. -/
def WT.tape (s : WT) : Option Pat := if attT s.tm = true then some (tapeT s.t) else none

/-- What is said of the tape of a term `s` with the value `x`. A tape: it is valid, in `OrdW`, has the rank `x`, and is the canonical tape of every tape of `OrdW` with this rank.
No tape: no tape of `OrdW` has this rank. -/
def MadeW (s : WT) (q : Option Pat) (x : O) : Prop := s.val = x ∧ (q = none → ¬ RankW x) ∧
  ∀ C, q = some C → Valid C ∧ HasRankRaw C x ∧ OrdW C ∧ ∀ P (p : OrdW P), HasRankRaw P x → canonW P p = C

theorem WT.made (s : WT) : MadeW s s.tape s.val := by
  obtain ⟨n,v⟩ := s.tm_spec
  have w := att_iff n
  rw [v] at w
  unfold WT.tape
  split_ifs with h
  · have a : AllW s.t := att_back.mp h
    refine ⟨rfl,nofun,fun C e => ?_⟩
    obtain rfl := Option.some.inj e
    obtain ⟨x,y⟩ := tapeT_rank s.nf a
    refine ⟨x,y,tapeT_in s.nf a,fun P p r => ?_⟩
    rw [canonW,(termW_spec p).unique ⟨p.valid,s.nf,r⟩]
  · exact ⟨rfl,fun _ r => h (w.mpr r),nofun⟩

/-! ## The searches -/

/-- The search for `OrdW`, to depth `k`: a term for the rank, or no. -/
def inW (k : ℕ) (P : Pat) : Option (Option WT) := match h : valWF k P with
  | some t => some (some ⟨t,(valW_sound k (by rw [← valWF_eq]; exact h)).nf⟩)
  | none => match askB leafWBF k P with
    | some false => some none
    | _ => none

/-- **"in `OrdW`", and the term is the rank.** -/
theorem inW_yes {s : WT} (h : inW k P = some (some s)) : OrdW P ∧ Valid P ∧ HasRankRaw P s.val := by
  unfold inW at h
  split at h
  next t e =>
    cases h
    rw [valWF_eq] at e
    have r := valW_sound k e
    exact ⟨valW_in k e,r.valid,r.rank⟩
  next => split at h <;> cases h

/-- **"not in `OrdW`".** -/
theorem inW_no (h : inW k P = some none) : ¬ OrdW P := by
  unfold inW at h
  split at h
  · cases h
  split at h
  next a => rw [leafWBF_eq] at a; exact fun c => askB_cls (clsW_iff.mpr c) k a
  next => cases h

/-- On a valid tape with a rank every large depth is enough. -/
theorem inW_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inW k P).isSome = true := by
  by_cases c : OrdW P
  · obtain ⟨N,h⟩ := c.found
    refine ⟨N,fun k l => ?_⟩
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (h k l)
    unfold inW
    split
    next => rfl
    next n => rw [valWF_eq,e] at n; cases n
  · obtain ⟨N,h⟩ := (askB_halts (lf:=leafWB) v r).up
    refine ⟨N,fun k l => ?_⟩
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (h k l)
    cases b with
    | true => exact absurd (clsW_iff.mp (askB_in _ e)) c
    | false =>
      unfold inW
      split
      next => rfl
      next =>
        split
        next => rfl
        next n => exact absurd (by rw [leafWBF_eq]; exact e) n

/-- The search for `OrdA`, to depth `k`. -/
def inA (k : ℕ) (P : Pat) : Option Bool := askB leafA k P
theorem inA_yes (h : inA k P = some true) : OrdA P := clsA_iff.mp (askB_in _ h)
theorem inA_no (h : inA k P = some false) : ¬ OrdA P := fun c => askB_cls (clsA_iff.mpr c) k h
theorem inA_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inA k P).isSome = true := (askB_halts (lf:=leafA) v r).up

/-! ## Terms that were read from tapes -/

/-- `s` was read from `P`. -/
def ReadW (P : Pat) (s : WT) : Prop := ∃ k, inW k P = some (some s)
theorem ReadW.rank {s : WT} (h : ReadW P s) : HasRankRaw P s.val := h.elim fun _ h => (inW_yes h).2.2
theorem ReadW.ordW {s : WT} (h : ReadW P s) : OrdW P := h.elim fun _ h => (inW_yes h).1

/-- A term that was read has a tape. -/
theorem ReadW.all {s : WT} (h : ReadW P s) : AllW s.t := by
  have p := h.ordW
  have := termW_all p
  rwa [(termW_spec p).unique ⟨p.valid,s.nf,h.rank⟩] at this

theorem tape_of {s : WT} (h : AllW s.t) : s.tape = some (tapeT s.t) := if_pos (att_back.mpr h)

/-- **The canonical tape.** -/
theorem canonW_made {s : WT} (h : ReadW P s) : ∃ C, s.tape = some C ∧ MadeW s (some C) s.val ∧ ∀ p : OrdW P, canonW P p = C := by
  have e := tape_of h.all
  have m := s.made
  rw [e] at m
  exact ⟨_,e,m,fun p => (m.2.2 _ rfl).2.2.2 P p h.rank⟩

theorem orderW_spec {s t : WT} (h : ReadW P s) (h' : ReadW Q t) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (s.cmp t).Compares x y := ⟨_,_,h.rank,h'.rank,s.cmp_spec t⟩

def runO : Tool.Op → WT → WT → WT
  | .sum => WT.add
  | .product => WT.mul
  | .power => WT.pow

theorem runO_val (o : Tool.Op) (s u : WT) : (runO o s u).val = o.val s.val u.val := by
  cases o
  · exact s.add_val u
  · exact s.mul_val u
  · exact s.pow_val u

/-- **Sum, product, power of two tapes of `OrdW`.** There is always a tape. -/
theorem opW_made (o : Tool.Op) {s t : WT} (h : ReadW P s) (h' : ReadW Q t) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ ∃ C, (runO o s t).tape = some C ∧ MadeW (runO o s t) (some C) (o.val x y) := by
  refine ⟨_,_,h.rank,h'.rank,_,tape_of ?_,?_⟩
  · cases o
    · exact allq_add h.all h'.all
    · exact allq_mulT h.all h'.all
    · exact allq_opowT h.all h'.all
  · rw [← runO_val]
    have a : AllW (runO o s t).t := by
      cases o
      · exact allq_add h.all h'.all
      · exact allq_mulT h.all h'.all
      · exact allq_opowT h.all h'.all
    have m := (runO o s t).made
    rwa [tape_of a] at m

/-! ## What can be typed -/

inductive Ty
  | num (n : ℕ)
  | om
  | sd
  | eps (a : Ty)
  | pt (i : ℕ) (p q c : Ty)
  | add (a b : Ty)
  | mul (a b : Ty)
  | pow (a b : Ty)

noncomputable def Ty.val : Ty → O
  | .num n => n
  | .om => ω
  | .sd => coreBound
  | .eps a => ε_ a.val
  | .pt i p q c => sectionAfter (stage εF i) p.val q.val c.val
  | .add a b => a.val + b.val
  | .mul a b => a.val * b.val
  | .pow a b => a.val ^ b.val

/-- The term is a single epsilon number from the seed on. -/
def bigA (s : WT) : Option {a : At // a.Nf ∧ coreBound ≤ a.val ∧ a.val = s.val} := match e : s.t with
  | .ep a .z => if h : large (.at a.1 .z) = true then
      some ⟨a.1,a.2,by have := (large_iff (nf_atom a.2)).mp h; rwa [vat] at this,by rw [WT.val,e,vw_atom]⟩ else none
  | _ => none

/-- The point number `c`. -/
def ptW (i : ℕ) (p q c : WT) : Option WT := match bigA p,bigA q with
  | some a,some b =>
    have k : KNf a.1 b.1 := ⟨a.2.1,b.2.1,a.2.2.1,b.2.2.1⟩
    if h : c.tm = .z then some (.ofTm (.at (mkO i a.1 b.1) .z) (nf_atom (mkO_spec k).1))
    else some (.ofTm (.at (mkM i a.1 b.1 c.tm) .z) (nf_atom (mkM_spec k c.tm_spec.1 (Tm.pos_of h)).1))
  | _,_ => none

theorem ptW_val {p q c s : WT} (h : ptW i p q c = some s) : s.val = sectionAfter (stage εF i) p.val q.val c.val := by
  unfold ptW at h
  split at h
  swap
  · cases h
  next a b _ _ =>
  have k : KNf a.1 b.1 := ⟨a.2.1,b.2.1,a.2.2.1,b.2.2.1⟩
  dsimp only at h
  split_ifs at h with z
  · obtain rfl := Option.some.inj h
    have cz : c.val = 0 := by rw [← c.tm_spec.2,z,Tm.val]
    rw [WT.ofTm_val,vat,(mkO_spec k).2,a.2.2.2,b.2.2.2,cz]
  · obtain rfl := Option.some.inj h
    rw [WT.ofTm_val,vat,(mkM_spec k c.tm_spec.1 (Tm.pos_of z)).2,a.2.2.2,b.2.2.2,c.tm_spec.2]

def Ty.nt : Ty → Option WT
  | .num n => some (.ofTm (natT n) (natT_spec n).1)
  | .om => some (.ofTm omT om_spec.1)
  | .sd => some (.ofTm (.at .sd .z) (nf_atom sd_nf))
  | .eps a => a.nt.map fun s => .ofTm (.at (mkI s.tm) .z) (nf_atom (mkI_spec s.tm_spec.1).1)
  | .pt i p q c => p.nt.bind fun p => q.nt.bind fun q => c.nt.bind fun c => ptW i p q c
  | .add a b => a.nt.bind fun s => b.nt.map fun t => s.add t
  | .mul a b => a.nt.bind fun s => b.nt.map fun t => s.mul t
  | .pow a b => a.nt.bind fun s => b.nt.map fun t => s.pow t

/-- **The normal term has the value of what was typed.** -/
theorem Ty.nt_val : ∀ (e : Ty) {s : WT}, e.nt = some s → s.val = e.val
  | .num n, s, h => by cases h; rw [WT.ofTm_val,(natT_spec n).2]; rfl
  | .om, s, h => by cases h; rw [WT.ofTm_val,om_spec.2]; rfl
  | .sd, s, h => by cases h; rw [WT.ofTm_val,vat,At.val]; rfl
  | .eps a, s, h => by
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [WT.ofTm_val,vat,(mkI_spec t.tm_spec.1).2,t.tm_spec.2,nt_val a ht]; rfl
  | .pt i p q c, s, h => by
    obtain ⟨p',hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q',hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [ptW_val h,nt_val p hp,nt_val q hq,nt_val c hc]; rfl
  | .add a b, s, h => by
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [WT.add_val,nt_val a hu,nt_val b hv]; rfl
  | .mul a b, s, h => by
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [WT.mul_val,nt_val a hu,nt_val b hv]; rfl
  | .pow a b, s, h => by
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [WT.pow_val,nt_val a hu,nt_val b hv]; rfl

end Ask
end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

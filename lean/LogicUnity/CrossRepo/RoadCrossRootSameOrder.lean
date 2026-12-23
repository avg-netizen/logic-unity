import LogicUnity.CrossRepo.RoadCrossRootSameNorm

/-!
# CROSS-ROOT: the order of rows to cuts over one word

`mix_amount`: any mixture of closings and rows to one cut that ends with a row has the amount given by the depth
and the number of rows. `mk_lt_iff`, `row_lt_iff`: over one word, two cuts with their rows are ordered by the
depth first, then by the number of rows; the same for the ranks of the tapes.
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
theorem twr_add (n : ℕ) : ∀ (r : ℕ) (y : O), twr (n+r) y = twr n (twr r y)
  | 0, _ => rfl
  | r+1, y => by rw [← Nat.add_assoc,twr,twr_add n r,twr]

theorem twr_ge : ∀ (r : ℕ) (x : O), x ≤ twr r x
  | 0, _ => le_rfl
  | r+1, x => (right_le_opow x one_lt_omega0).trans (twr_ge r _)

/-- One more enclosing start beats any number of rows. -/
theorem rpN_depth {n n' : ℕ} (h : n < n') (u v : ℕ) : (rpN n u).repr < (rpN n' v).repr := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [rpN_repr,rpN_repr,Nat.add_assoc,twr_add n (r+1),twr]
  refine twr_mono n (lt_of_lt_of_le ?_ (twr_ge r _))
  refine (opow_lt_opow_iff_right one_lt_omega0).mpr ((natCast_lt_omega0 _).trans_le ?_)
  have p := opow_le_opow_right omega0_pos (show (1:O) ≤ ((v+1 : ℕ):O) by exact_mod_cast Nat.le_add_left 1 v)
  rwa [opow_one] at p

theorem rpN_lt_iff (n n' u v : ℕ) : (rpN n u).repr < (rpN n' v).repr ↔ n < n' ∨ n = n' ∧ u < v := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy n n' with l|rfl|l
    · exact .inl l
    · refine .inr ⟨rfl,?_⟩
      rcases Nat.lt_trichotomy u v with l|rfl|l
      · exact l
      · exact absurd h (lt_irrefl _)
      · exact absurd (h.trans (rpN_lt n l)) (lt_irrefl _)
    · exact absurd (h.trans (rpN_depth l v u)) (lt_irrefl _)
  · rintro (l|⟨rfl,l⟩)
    · exact rpN_depth l u v
    · exact rpN_lt n l

/-! ## Mixtures of closings and rows to one cut -/

/-- `none` is a closing of the whole, `some v` are `v+1` rows to the cut. -/
def mixS (s : Sp) : List (Option ℕ) → Wd → List Dir → Wd × List Dir
  | [], w, p => (w,p)
  | none::l, w, p => mixS s l (.cap s w) (.c::p)
  | some v::l, w, p => mixS s l (.mk s w p v) [.s]
/-- The number of rows to the cut. -/
def mixN : List (Option ℕ) → ℕ
  | [] => 0
  | none::l => mixN l
  | some v::l => v+1+mixN l

section
variable {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {k : SKey} {c c' : Cnf} {d z : ℕ}

theorem mix_state (hk : s.key = some k) (gc : Good c) (x0 : 0 < cnfVal εF c) :
    ∀ (l : List (Option ℕ)) {w : Wd} {p : List Dir} {z : ℕ} {c' : Cnf} {e : O}, w.dS p = some (d,z) →
      w.inc D k = some c' → Good c' → cnfVal εF c' = cnfVal εF c*(ω:O)^e →
      (∀ v, e < (rpN d (z+v)).repr) → ∃ c'' e', (mixS s l w p).1.dS (mixS s l w p).2 = some (d,z+mixN l) ∧
        (mixS s l w p).1.inc D k = some c'' ∧ Good c'' ∧ cnfVal εF c'' = cnfVal εF c*(ω:O)^e' ∧
          ∀ v, e' < (rpN d (z+mixN l+v)).repr
  | [], w, p, z, c', e, hd, hi, g, hv, he => ⟨c',e,hd,hi,g,hv,he⟩
  | none::l, w, p, z, c', e, hd, hi, g, hv, he => by
    have q := (s.jumps hk).1
    have p0 : 0 < cnfVal εF c' := by rw [hv]; exact mul_pos x0 (opow_pos _ omega0_pos)
    have ne : c'.isEmpty ≠ true := fun e => by
      rw [List.isEmpty_iff.mp e] at p0; exact absurd p0 (lt_irrefl (0:O))
    refine mix_state hk gc x0 l (e:=e+1) (Wd.dS_cap.mpr (.inr hd)) (c':=cnfMulPow c' nOne) (by
      rw [Wd.inc,hk,Option.bind_some,hi,Option.bind_some,if_neg ne,absorbS_same q]) (g.mul _) ?_ fun v => ?_
    · rw [(cnfMulPow_spec g.sorted _).2,hv,nOne_repr,mul_assoc,← opow_add]
    · obtain ⟨a,a0,ha⟩ := rpN_form d (z+v)
      have t := he v
      rw [ha] at t ⊢
      exact (isSuccLimit_opow_left isSuccLimit_omega0 a0.ne').succ_lt t
  | some v::l, w, p, z, c', e, hd, hi, g, hv, he => by
    have p0 : 0 < cnfVal εF c' := by rw [hv]; exact mul_pos x0 (opow_pos _ omega0_pos)
    have ne : c'.isEmpty ≠ true := fun e => by
      rw [List.isEmpty_iff.mp e] at p0; exact absurd p0 (lt_irrefl (0:O))
    have r := mix_state hk gc x0 l (w:=.mk s w p v) (p:=[.s]) (z:=z+v+1) (e:=(rpN d (z+v)).repr) (by
      rw [Wd.dS,hd]; rfl) (mk_inc_same hd hk hi ne) (g.mul _) (by
        rw [(cnfMulPow_spec g.sorted _).2,hv,mul_assoc,← opow_add]
        obtain ⟨a,_,ha⟩ := rpN_form d (z+v)
        have t := he v
        rw [ha] at t ⊢
        rw [add_of_omega0_opow_le t le_rfl]) fun v' => rpN_lt d (by omega)
    rw [mixS,mixN,show z+(v+1+mixN l) = z+v+1+mixN l by omega]
    exact r

/-- **Any mixture**: only the depth and the number of rows matter. -/
theorem mix_amount (ok : D.Ok) (hd : w.dS p = some (d,z)) (hk : s.key = some k) (hc : w.inc D k = some c)
    (ne : c.isEmpty ≠ true) (l : List (Option ℕ)) (v : ℕ) :
    (Wd.mk s (mixS s l w p).1 (mixS s l w p).2 v).inc D k = (Wd.mk s w p (mixN l+v)).inc D k := by
  obtain ⟨g,j⟩ := s.jumps hk
  have gc := (Wd.spec w ok g j le_rfl D.rank_eps hc).good
  have x0 := val_pos_ne ne
  obtain ⟨c',e,h1,h2,g',hv,he⟩ := mix_state hk gc x0 l (e:=0) hd hc gc (by rw [opow_zero,mul_one]) fun v => by
    obtain ⟨a,_,ha⟩ := rpN_form d (z+v)
    rw [ha]; exact opow_pos _ omega0_pos
  have p0 : 0 < cnfVal εF c' := by rw [hv]; exact mul_pos x0 (opow_pos _ omega0_pos)
  have ne' : c'.isEmpty ≠ true := fun e => by
    rw [List.isEmpty_iff.mp e] at p0; exact absurd p0 (lt_irrefl (0:O))
  rw [mk_inc_same h1 hk h2 ne',mk_inc_same hd hk hc ne,show z+(mixN l+v) = z+mixN l+v by omega]
  refine congrArg some (good_unique (g'.mul _) (gc.mul _) ?_)
  rw [(cnfMulPow_spec g'.sorted _).2,(cnfMulPow_spec gc.sorted _).2,hv,mul_assoc,← opow_add]
  obtain ⟨a,_,ha⟩ := rpN_form d (z+mixN l+v)
  have t := he v
  dsimp only
  rw [ha] at t ⊢
  rw [add_of_omega0_opow_le t le_rfl]

/-! ## The order -/

variable {q : List Dir} {m m' : ℕ × ℕ} {u v : ℕ} {a b : Cnf}

theorem mk_val (ok : D.Ok) (hm : w.dS p = some m) (hk : s.key = some k) (hc : w.inc D k = some c)
    (ha : (Wd.mk s w p u).inc D k = some a) :
    Good a ∧ 0 < cnfVal εF c ∧ cnfVal εF a = cnfVal εF c*(ω:O)^(rpN m.1 (m.2+u)).repr := by
  obtain ⟨g,j⟩ := s.jumps hk
  have gc := (Wd.spec w ok g j le_rfl D.rank_eps hc).good
  have ne : c.isEmpty ≠ true := fun e => by
    rw [mk_none hk fun c' h => by rw [hc] at h; exact Option.some.inj h ▸ e] at ha
    cases ha
  rw [mk_inc_same hm hk hc ne] at ha
  obtain rfl := Option.some.inj ha
  exact ⟨gc.mul _,val_pos_ne ne,(cnfMulPow_spec gc.sorted _).2⟩

/-- **The order of the amounts** over one word: first the depth, then all rows to the cut. -/
theorem mk_lt_iff (ok : D.Ok) (hm : w.dS p = some m) (hm' : w.dS q = some m') (hk : s.key = some k)
    (hc : w.inc D k = some c) (ha : (Wd.mk s w p u).inc D k = some a) (hb : (Wd.mk s w q v).inc D k = some b) :
    cnfVal εF a < cnfVal εF b ↔ m.1 < m'.1 ∨ m.1 = m'.1 ∧ m.2+u < m'.2+v := by
  obtain ⟨_,x0,ea⟩ := mk_val ok hm hk hc ha
  obtain ⟨_,_,eb⟩ := mk_val ok hm' hk hc hb
  rw [ea,eb,← rpN_lt_iff,mul_lt_mul_iff_right₀ x0,opow_lt_opow_iff_right one_lt_omega0]
end

/-- The rank of a tape that ends with a described word. -/
theorem row_rank {B : Tr} {s : Sp} {w : Wd} {D E : Desc} {k : SKey} {c : Cnf} (hB : B.desc = some D)
    (hk : s.key = some k) (hc : w.inc D k = some c) (h : (Tr.row .opn B s w).desc = some E) :
    E.rank = fnS k (offset (fnS k) D.rank + cnfVal εF c) := by
  have R := (Tr.reads _ h).block
  rw [Tr.desc,hB,Option.bind_some,hk,Option.bind_some,hc,Option.bind_some] at h
  split at h
  · cases h
  next no =>
  have r := Tr.reads B hB
  obtain ⟨g,jl⟩ := Sp.jumps s hk
  have ww := Wd.spec w r.ok g jl le_rfl D.rank_eps hc
  have ne : c.isEmpty ≠ true := fun e => by unfold finS at h; rw [if_pos e] at h; cases h
  have hd : opAmt .opn c = some c := by
    unfold finS at h
    rw [if_neg ne] at h
    rw [opAmt]
    split
    · rfl
    next no' =>
      exfalso
      have e : opAmt .opn c = none := by rw [opAmt,if_neg no']
      cases k with
      | none => rw [e] at h; cases h
      | some k => dsimp only at h; rw [finish,e] at h; cases h
  have b := word_row jl ww r.block r.len (fun ho => by
    cases f : w.fin k with
    | true => rfl
    | false => exact absurd ⟨rfl,f⟩ no) ne hd
  rw [Tr.rows] at R
  exact hasRankRaw_unique R.rank b.rank

/-- **The order of the tapes**: same base, same word, two cuts. -/
theorem row_lt_iff {B : Tr} {s : Sp} {w : Wd} {p q : List Dir} {m m' : ℕ × ℕ} {u v : ℕ} {E F : Desc}
    (hm : w.dS p = some m) (hm' : w.dS q = some m') (hE : (Tr.row .opn B s (.mk s w p u)).desc = some E)
    (hF : (Tr.row .opn B s (.mk s w q v)).desc = some F) :
    E.rank < F.rank ↔ m.1 < m'.1 ∨ m.1 = m'.1 ∧ m.2+u < m'.2+v := by
  have hE' := hE
  have hF' := hF
  rw [Tr.desc] at hE' hF'
  obtain ⟨D,hB,hE'⟩ := Option.bind_eq_some_iff.mp hE'
  obtain ⟨k,hk,hE'⟩ := Option.bind_eq_some_iff.mp hE'
  obtain ⟨a,ha,_⟩ := Option.bind_eq_some_iff.mp hE'
  rw [hB,Option.bind_some,hk,Option.bind_some] at hF'
  obtain ⟨b,hb,_⟩ := Option.bind_eq_some_iff.mp hF'
  have ok := (Tr.reads B hB).ok
  have hc : ∃ c, w.inc D k = some c := by
    by_contra n
    rw [mk_none hk fun c h => absurd ⟨c,h⟩ n] at ha
    cases ha
  obtain ⟨c,hc⟩ := hc
  rw [row_rank hB hk ha hE,row_rank hB hk hb hF,← mk_lt_iff ok hm hm' hk hc ha hb]
  have mono := (Sp.jumps s hk).2.normal.strictMono
  rw [mono.lt_iff_lt,add_lt_add_iff_left]

/-- **Any mixture over any base** has the description of rows alone. -/
theorem mix_row {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {o : Op} (h : (w.dS p).isSome = true)
    (l : List (Option ℕ)) (v : ℕ) {E : Desc} (hE : (Tr.row o B s (.mk s w p (mixN l+v))).desc = some E) :
    (Tr.row o B s (.mk s (mixS s l w p).1 (mixS s l w p).2 v)).desc = some E := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  rw [← hE]
  refine drop_row fun D k hB hk => ?_
  have hE' := hE
  rw [Tr.desc,hB,Option.bind_some,hk,Option.bind_some] at hE'
  obtain ⟨a,ha,_⟩ := Option.bind_eq_some_iff.mp hE'
  have q : ∃ c, w.inc D k = some c ∧ c.isEmpty ≠ true := by
    by_contra n
    rw [mk_none hk fun c h => by by_contra e; exact n ⟨c,h,e⟩] at ha
    cases ha
  obtain ⟨c,hc,ne⟩ := q
  exact mix_amount (Tr.reads B hB).ok hm hk hc ne l v

/-- Closing, row, closing, closing, two rows. -/
def mixL : List (Option ℕ) := [none,some 0,none,none]
def mixE : Tr := .row .opn sd ins1 (.mk ins1 (mixS ins1 mixL (.cap ins1 (.cat w1 w0)) [.c]).1
  (mixS ins1 mixL (.cap ins1 (.cat w1 w0)) [.c]).2 1)
theorem mixE_desc : ((repT 2).desc.bind fun D => mixE.desc.map (cmpG D)) = some .eq := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

import LogicUnity.CrossRepo.RoadCrossRootUniqTree

/-!
# CROSS-ROOT: which descriptions the class attains, and canonical tapes inside the class

`attained_iff`: a description is the description of a tree exactly if it is well formed and `Att`.
`canonW`: a canonical tape for every tape of the class, itself in the class. Two tapes have equal rank
exactly if these tapes agree, and the canonical tape of a canonical tape is itself.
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
variable {T : ℕ → Pat} {G : O → O} {U V X P : Pat} {a x y : O} {c d : Cnf} {u v w : Expr} {D E : Desc} {i j n : ℕ}
variable {o : Op} {k k' : SKey}
open Compose.Tm (Ex Sound pathLeaf pathLeaf_sound)
open PointerCover.Stack.Mixed.Normal (form_printable)

/-! ## Leaves -/

/-- The answers are below `ε_{ω^ω}`. -/
def Small (L : Pat → Option Compose.Tm) : Prop := ∀ {U A}, L U = some A → A.val < powerLimit

theorem limit_pow : (ω:O)^(0:O) < (ω:O)^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr omega0_pos

theorem eps_small {f : NONote} (h : f.repr < (ω:O)^(ω:O)) : (Compose.Tm.ep f .z).val < powerLimit := by
  rw [Compose.Tm.val_atom]; exact base_step.normal.strictMono h

theorem index_add {a b : O} (h : a < (ω:O)^(ω:O)) (k : b < (ω:O)^(ω:O)) : a+b < (ω:O)^(ω:O) :=
  isPrincipal_add_omega0_opow ω h k

theorem next_low {A : Compose.Tm} (nf : A.Nf) (h : A.val < powerLimit) :
    (Compose.Tm.nextTm A).val < powerLimit := by
  have z := Compose.Tm.top_spec nf
  unfold Compose.Tm.nextTm
  cases q : Compose.Tm.top A with
  | none => exact eps_small (by rw [zero_repr]; exact opow_pos _ omega0_pos)
  | some f =>
    rw [q] at z
    refine eps_small ?_
    rw [NONote.repr_add]
    refine index_add (index_inside z.1 h) ?_
    rw [show (NONote.ofNat 1).repr = ((1:ℕ):O) from ONote.repr_ofNat 1]
    exact (natCast_lt_omega0 1).trans_le (by
      conv_lhs => rw [← opow_one ω]
      exact opow_le_opow_right omega0_pos one_lt_omega0.le)

theorem expo_small {L : Pat → Option Compose.Tm} (s : Sound L) (h : Small L) :
    ∀ m, Small (Compose.Tm.expo L m)
  | 0, _, _, e => by cases e
  | m+1, U, A, e => by
    have ih := @expo_small L s h m
    have rd : Sound (Compose.Tm.expo L m) := fun e => Compose.Tm.expo_reads s m e
    unfold Compose.Tm.expo at e
    split at e
    · obtain rfl := Option.some.inj e
      exact (epsilon_pos _ : (0:O) < powerLimit)
    split at e
    · obtain rfl := Option.some.inj e
      exact eps_small (by rw [zero_repr]; exact opow_pos _ omega0_pos)
    rcases Compose.Tm.orElse_cases e with e|e
    swap
    · exact h e
    rcases Compose.Tm.orElse_cases e with e|e
    · rcases Compose.Tm.orElse_cases e with e|e
      · rcases Compose.Tm.orElse_cases e with e|e
        · unfold Compose.Tm.pureAlt Compose.Tm.scoreTm at e
          split at e
          swap
          · cases e
          generalize PointerCover.Stack.score (stem++U) = t at e
          obtain ⟨t,nf⟩ := t
          cases t with
          | zero => cases e
          | oadd g m a =>
            obtain rfl := Option.some.inj e
            rw [(Compose.Tm.ofNote_spec nf.fst).2]
            exact (note_small g).trans (base_step.normal.strictMono (opow_pos _ omega0_pos))
        · unfold Compose.Tm.selfAlt at e
          split at e
          swap
          · cases e
          next q =>
          obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp e
          have r := rd p
          rw [(Compose.Tm.mulPow_spec r.1 r.1 (r.pos q.1)).2]
          exact powerLimit_mul (ih p) (powerLimit_omega (ih p))
      · unfold Compose.Tm.nextAlt at e
        split at e
        swap
        · cases e
        obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp e
        exact next_low (rd p).1 (ih p)
    · obtain ⟨i,e⟩ := firstSome_some e
      unfold Compose.Tm.cutAt at e
      dsimp only at e
      split at e
      swap
      · cases e
      next lt =>
      have ne : U.take i ≠ [] := by
        intro e
        have := congrArg List.length e
        rw [List.length_take,List.length_nil] at this
        omega
      rcases Compose.Tm.orElse_cases e with e|e
      · rcases Compose.Tm.orElse_cases e with e|e
        · split at e
          swap
          · cases e
          obtain ⟨A,p,e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨B,q,rfl⟩ := Option.map_eq_some_iff.mp e
          rw [(Compose.Tm.add_spec (rd p).1 (rd q).1).2]
          exact powerLimit_add (ih p) (ih q)
        · split at e
          swap
          · cases e
          obtain ⟨A,p,e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨B,q,rfl⟩ := Option.map_eq_some_iff.mp e
          rw [(Compose.Tm.mulPow_spec (rd p).1 (rd q).1 ((rd p).pos ne)).2]
          exact powerLimit_mul (ih p) (powerLimit_omega (ih q))
      · split at e
        swap
        · cases e
        obtain ⟨A,p,e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨B,q,e⟩ := Option.bind_eq_some_iff.mp e
        unfold Compose.Tm.indexTm at e
        split at e
        next f m hm hB =>
          obtain rfl := Option.some.inj e
          refine eps_small ?_
          have lo := ih p
          rw [Compose.Tm.val_atom] at lo
          rw [NONote.repr_add,PointerCover.Stack.repr_pow,
            show (NONote.ofNat m).repr = ((m:ℕ):O) from ONote.repr_ofNat m]
          exact index_add (index_inside le_rfl lo)
            ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _))
        next => cases e

theorem pathLeaf_small (n : ℕ) : Small (pathLeaf epsStep n) := by
  intro U A h
  unfold Compose.Tm.pathLeaf at h
  split at h
  swap
  · cases h
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · exact expo_small Compose.Tm.none_sound (fun e => by cases e) _ h

theorem leafG_att (h : leafG n U = some D) : Att D := by
  unfold leafG at h
  cases e : describe (epsStep 5) (stem ++ U) with
  | some w =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact ⟨held_of_printable w (described_printable epsilon_jump e),trivial⟩
  | none =>
    rw [e] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Compose.Tm.expo
      (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
    have r := expo_small (pathLeaf_sound epsilon_jump n) (pathLeaf_small n) _ hA
    split at h
    next f =>
      obtain rfl := Option.some.inj h
      rw [Compose.Tm.val_atom] at r
      exact .inl (index_inside le_rfl r)
    next => cases h

/-! ## Rows -/

theorem heldS_iff : ∀ c : Cnf, HeldS c ↔ Digs Held c
  | [] => ⟨fun _ _ _ m => absurd m List.not_mem_nil,fun _ => trivial⟩
  | (none,e)::t => by
    refine (heldS_iff t).trans ⟨fun h o f m w q => ?_,fun h o f m => h o f (List.mem_cons_of_mem _ m)⟩
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj m; cases q
    · exact h o f m w q
  | (some w,e)::t => by
    constructor
    · rintro ⟨a,b⟩ o f m w' q
      rcases List.mem_cons.mp m with m|m
      · obtain ⟨rfl,_⟩ := Prod.mk.inj m
        obtain rfl := Option.some.inj q
        exact a
      · exact (heldS_iff t).mp b o f m w' q
    · intro h
      exact ⟨h _ _ List.mem_cons_self w rfl,
        (heldS_iff t).mpr fun o f m => h o f (List.mem_cons_of_mem _ m)⟩

theorem digs_pow {Q : Expr → Prop} (h : Digs Q c) (f : NONote) : Digs Q (cnfMulPow c f) := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact h
  · change Digs Q (if (0:NONote) < f then [(o,e+f)] else (o,e)::t)
    split
    · intro o' e' m w q
      obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact h _ e List.mem_cons_self w q
    · exact h

theorem digs_nil {Q : Expr → Prop} : Digs Q [] := fun _ _ m => absurd m List.not_mem_nil

theorem digs_one {Q : Expr → Prop} (f : NONote) : Digs Q [(none,f)] := by
  intro o e m w q
  obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m); cases q

theorem digs_single {Q : Expr → Prop} (h : Q w) (f : NONote) : Digs Q [(some w,f)] := by
  intro o e m w' q
  obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  obtain rfl := Option.some.inj q
  exact h

/-- A property of expressions that passes to the parts of a move, and to a move with a nonempty sum. -/
structure Her (H : Expr → Prop) : Prop where
  parts : ∀ {i u v s}, H (.move i u v s) → H u ∧ H v ∧ Digs H s
  move : ∀ {i u v s}, H u → H v → Digs H s → s ≠ [] → H (.move i u v s)

theorem her_held : Her Held :=
  ⟨fun h => ⟨h.1.1,h.1.2.1,(heldS_iff _).mp h.1.2.2⟩,
    fun hu hv hs ne => ⟨⟨hu,hv,(heldS_iff _).mpr hs⟩,fun q => absurd q ne⟩⟩

section Hereditary
variable {H : Expr → Prop}

theorem digs_absorb (h : absorbS D k k' c = some d) (g : Digs H c) : Digs H d := by
  cases k <;> cases k'
  · obtain rfl := Option.some.inj h; exact g
  · cases h
  · change (if _ then some [] else none) = some d at h
    split at h
    · obtain rfl := Option.some.inj h; exact digs_nil
    · cases h
  · change absorb D _ _ c = some d at h
    unfold absorb at h
    split at h
    · obtain rfl := Option.some.inj h; exact g
    · split at h
      · obtain rfl := Option.some.inj h; exact digs_nil
      · cases h

theorem held_max (hu : H u) (hv : H v) : H (maxE u v) := by
  rcases maxE_cases u v with e|e <;> rw [e] <;> assumption

theorem held_top (hu : H u) (hv : H v) (hc : Digs H c) : H (topE u v c) := by
  rcases c with _|⟨⟨_|w,e⟩,t⟩
  · exact held_max hu hv
  · exact held_max hu hv
  · exact held_max (held_max hu hv) (hc _ _ List.mem_cons_self w rfl)

theorem held_idx (her : Her H) (k : ℕ) (p q : Expr) : ∀ (n : ℕ) (w : Expr), H w → Digs H (idxS k p q n w)
  | 0, _, _ => digs_nil
  | _+1, .seed, _ => digs_nil
  | n+1, .move i u v s, h => by
    obtain ⟨hu,hv,hs⟩ := her.parts h
    unfold idxS
    split
    · split
      · split
        · exact digs_single h 0
        · exact digs_nil
      · split
        · exact hs
        · split
          · exact digs_single h 0
          · exact held_idx her k p q n _ (held_top hu hv hs)
    · exact digs_nil

theorem held_idxDS (her : Her H) (h : ∀ c, D = .idx c → Digs H c) : Digs H (idxDS i u v D) := by
  unfold idxDS
  split
  · exact held_idx her _ _ _ _ _ (h _ rfl _ _ List.mem_cons_self _ rfl)
  · exact digs_nil

theorem add_ne (h : d ≠ []) : cnfAdd c d ≠ [] := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl h
  change cnfAddOnto o e ((o,e)::t) c ≠ []
  cases c with
  | nil => exact h
  | cons a c =>
    rw [cnfAddOnto]
    split
    · exact h
    · exact List.cons_ne_nil _ _

theorem held_head (her : Her H) (hu : H u) (hv : H v) (hc : Digs H c) (ne : c ≠ []) : H (headS i u v c) := by
  rcases headS_or i u v c with e|⟨w,rfl,_,e⟩
  · rw [e]
    exact her.move hu hv hc ne
  · rw [e]; exact hc _ _ List.mem_cons_self w rfl

theorem amt_digs (h : opAmt o c = some d) (g : Digs H c) : Digs H d := by
  cases o with
  | opn =>
    change (if _ then some c else none) = some d at h
    split at h
    · obtain rfl := Option.some.inj h; exact g
    · cases h
  | cls => obtain rfl := Option.some.inj h; exact digs_pow g _
  | inn => obtain rfl := Option.some.inj h; exact digs_pow g _

end Hereditary

theorem noteOf_limit : ∀ d : Cnf, d ≠ [] → AllNone d → Pos d → Order.IsSuccLimit (noteOf d).repr
  | [], h, _, _ => absurd rfl h
  | (o,e)::t, _, n, p => by
    obtain rfl := n o e List.mem_cons_self
    have l : Order.IsSuccLimit (powN e).repr := by
      rw [powN_repr]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (p e List.mem_cons_self).ne'
    rw [noteOf,NONote.repr_add]
    rcases eq_or_ne t [] with rfl|h
    · change Order.IsSuccLimit (_ + (0:NONote).repr)
      rw [zero_repr,add_zero]; exact l
    · exact isSuccLimit_add _ (noteOf_limit t h n.tail fun f m => p f (List.mem_cons_of_mem _ m))

theorem add_att (h : Att D) (g : Good d) (p : Pos d) (ne : d ≠ []) (hd : Digs Held d) : Att (D.add d) := by
  cases D with
  | idx c => exact (heldS_iff _).mpr (((heldS_iff c).mp h).add hd)
  | low f =>
    rcases d with _|⟨⟨_|w,e⟩,t⟩
    · exact absurd rfl ne
    · refine .inr ?_
      rw [NONote.repr_add]
      exact isSuccLimit_add _ (noteOf_limit _ ne (allNone_of_lt (none_small g.sorted)) p)
    · exact (heldS_iff _).mpr hd

def KHeld : SKey → Prop
  | none => True
  | some k => Held k.2.1 ∧ Held k.2.2

theorem fin_att (h : finS o k D c = some E) (hD : Att D) (hk : KHeld k) (gc : Good c) (hc : Digs Held c) :
    Att E := by
  unfold finS at h
  split at h
  · cases h
  next ne =>
  have pc := val_pos_ne ne
  cases k with
  | none =>
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨gd,pd,nd,_⟩ := opAmt_spec hd gc pc
    exact add_att hD gd pd nd (amt_digs hd hc)
  | some k =>
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,nd,_⟩ := opAmt_spec hd gc pc
    split at h
    swap
    · cases h
    obtain rfl := Option.some.inj h
    exact ⟨held_head her_held hk.1 hk.2 ((held_idxDS her_held fun c e => by subst e; exact (heldS_iff c).mp hD).add (amt_digs hd hc)) (add_ne nd),trivial⟩

theorem att_expr (h : Att D) (e : asExpr D = some w) : Held w := by
  obtain rfl := asExpr_some e
  exact h.1

mutual
/-- **Every description of a tree is attained in the sense of `Att`.** -/
theorem Tr.att : ∀ (s : Tr) {D : Desc}, s.desc = some D → Att D
  | .leaf U n, D, h => by rw [Tr.desc] at h; exact leafG_att h
  | .src p, D, h => by
    rw [Tr.desc] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨held_of_printable _ (form_printable (Src.legal p)),trivial⟩
    · cases h
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    refine add_att (Tr.att U hE) (Good.one _) ?_ (List.cons_ne_nil _ _) (digs_one _)
    intro e m
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    rw [omegaNote_repr]; exact omega0_pos
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    exact fin_att h (Tr.att U hE) (Sp.held s hk)
      (Wd.spec w (U.reads hE).ok g jl le_rfl E.rank_eps hc).good (Wd.held w hc)
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    obtain ⟨Dx,hX,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have okx := pureD_ok ((X.reads hX).ok.expr hx).1
    exact fin_att h ⟨att_expr (Tr.att X hX) hx,trivial⟩ (Sp.held s hk)
      (Wd.spec w okx g jl le_rfl (pureD x).rank_eps hc).good (Wd.held w hc)
theorem Sp.held : ∀ (s : Sp) {k : SKey}, s.key = some k → KHeld k
  | .eps, k, h => by
    rw [Sp.key] at h
    obtain rfl := Option.some.inj h
    trivial
  | .ins i p q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    exact ⟨att_expr (Tr.att p hp) hu,att_expr (Tr.att q hq) hv⟩
theorem Wd.held : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c → Digs Held c
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    exact digs_absorb h (digs_one 0)
  | .put s X, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    exact digs_absorb h (digs_single (att_expr (Tr.att X hx) hw) 0)
  | .sm s X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact digs_absorb h (digs_one f)
  | .cat a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (Wd.held a hx).add (Wd.held b hy)
  | .cap s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow (Wd.held a hx) _)
  | .inn s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow (Wd.held a hx) _)
  | .ptr s a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow ((Wd.held a hx).add (Wd.held b hy)) _)
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow (Wd.held a hx) _)
  | .nst s a b e, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow (((Wd.held a hx).add (Wd.held b hy)).add (Wd.held e hz)) _)
  | .hi s w N, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow (Wd.held w hx) _)
  | .mk s w p v, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact digs_absorb h (digs_pow (Wd.held w hx) _)
end

/-! ## The theorem -/

/-- **The descriptions of trees are exactly the well-formed attained ones.** -/
theorem attained_iff (D : Desc) : (∃ s : Tr, s.desc = some D) ↔ D.Ok ∧ Att D :=
  ⟨fun ⟨s,h⟩ => ⟨(s.reads h).ok,s.att h⟩,fun ⟨ok,h⟩ => ⟨_,treeW_desc ok h⟩⟩

/-- **The canonical tree of a tree**: same description, and rows that depend on the description only. -/
theorem canonT (s : Tr) (h : s.desc = some D) :
    (treeW D).desc = some D ∧ (treeW D).rows = tapeW D ∧ TreeBase (tapeW D) := by
  have q := treeW_desc (s.reads h).ok (s.att h)
  exact ⟨q,treeW_rows D,treeW D,treeW_rows D,by rw [q]; rfl⟩

/-- The canonical tape of a tape of the class, plain form. -/
def canonW (n : ℕ) (P : Pat) : Option Pat :=
  if P = stem ++ P.drop 3 then (treeG n (P.drop 3)).map fun D => stem ++ tapeW D else none

theorem canonW_some {Q : Pat} (h : canonW n P = some Q) :
    ∃ D, P = stem ++ P.drop 3 ∧ Reads (P.drop 3) D ∧ (treeW D).desc = some D ∧ Q = stem ++ tapeW D := by
  unfold canonW at h
  split at h
  swap
  · cases h
  next c =>
  obtain ⟨D,hD,rfl⟩ := Option.map_eq_some_iff.mp h
  have t : ∃ s : Tr, s.desc = some D := by
    rcases orElse_split (show ((treeF n (P.drop 3)).orElse fun _ => treeD n (P.drop 3)) = some D from hD) with h|h
    · obtain ⟨s,_,h⟩ := treeF_tree h; exact ⟨s,h⟩
    · obtain ⟨s,_,_,h⟩ := (treeD_iff _ _ _).mp h; exact ⟨s,h⟩
  obtain ⟨s,hs⟩ := t
  exact ⟨D,c,treeG_sound hD,(canonT s hs).1,rfl⟩

/-- **The canonical tape is in the class and has the same rank.** -/
theorem canonW_sound {Q : Pat} (h : canonW n P = some Q) :
    TreeIn Q ∧ ∃ x, HasRankRaw P x ∧ HasRankRaw Q x ∧ Valid Q := by
  obtain ⟨D,c,r,t,rfl⟩ := canonW_some h
  have q := (treeW D).reads t
  rw [treeW_rows] at q
  exact ⟨⟨_,rfl,treeW D,treeW_rows D,by rw [t]; rfl⟩,D.rank,by rw [c]; exact r.block.rank,q.block.rank,
    q.block.root.valid⟩

/-- It exists for the whole class, with one value at every large enough budget. -/
theorem canonW_settles (h : TreeIn P) : ∃ Q N, TreeIn Q ∧ ∀ n, N ≤ n → canonW n P = some Q := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨D,_,N,f⟩ := h.found
  have e : ∀ n, N ≤ n → canonW n (stem ++ U) = some (stem ++ tapeW D) := by
    intro n hn
    have d : (stem ++ U).drop 3 = U := rfl
    rw [canonW,d,if_pos rfl,f n hn]
    rfl
  exact ⟨_,N,(canonW_sound (e N le_rfl)).1,e⟩

/-- **Two tapes of the class have the same rank exactly when their canonical tapes are equal.** -/
theorem canonW_iff {Q P' Q' : Pat} {m : ℕ} (h : canonW n P = some Q) (h' : canonW m P' = some Q')
    (hx : HasRankRaw P x) (hy : HasRankRaw P' y) : x = y ↔ Q = Q' := by
  obtain ⟨_,z,a,b,_⟩ := canonW_sound h
  obtain ⟨_,z',a',b',_⟩ := canonW_sound h'
  obtain rfl := hasRankRaw_unique hx a
  obtain rfl := hasRankRaw_unique hy a'
  constructor
  · rintro rfl
    obtain ⟨D,_,r,t,rfl⟩ := canonW_some h
    obtain ⟨E,_,r',t',rfl⟩ := canonW_some h'
    have p := (treeW D).reads t
    have q := (treeW E).reads t'
    rw [treeW_rows] at p q
    rw [Desc.unique p.ok q.ok ((hasRankRaw_unique p.block.rank b).trans
      (hasRankRaw_unique b' q.block.rank))]
  · rintro rfl; exact hasRankRaw_unique b b'

/-- **The canonical tape of a canonical tape is itself.** -/
theorem canonW_idem {Q Q' : Pat} {m : ℕ} (h : canonW n P = some Q) (h' : canonW m Q = some Q') : Q' = Q := by
  obtain ⟨_,x,a,b,_⟩ := canonW_sound h
  exact ((canonW_iff h h' a b).mp rfl).symm

/-- **The ranks of the class** are the ranks of the attained descriptions, each taken by its canonical tape. -/
theorem class_ranks : (∃ P, TreeIn P ∧ HasRankRaw P x) ↔ ∃ D : Desc, D.Ok ∧ Att D ∧ D.rank = x := by
  constructor
  · rintro ⟨_,⟨U,rfl,s,rfl,h⟩,r⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨D,(s.reads h).ok,s.att h,hasRankRaw_unique (s.reads h).block.rank r⟩
  · rintro ⟨D,ok,h,rfl⟩
    exact ⟨stem ++ tapeW D,⟨_,rfl,treeW D,treeW_rows D,by rw [treeW_desc ok h]; rfl⟩,(tapeW_reads ok).block.rank⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

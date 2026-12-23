import LogicUnity.CrossRepo.RoadCrossRootPureTop

/-!
# CROSS-ROOT: an amount is enough

`inc_mono`: the amount of a word stays the same over a larger base. `inc_low`: over a base that bounds the parts and
letters, a word with an amount satisfies the conditions of `low_top`; fineness is not needed. `amount_plain`: then
a plain word with the same rows has the same amount in the same step.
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
variable {D N : Desc} {c d : Cnf} {k k' : SKey} {a a' b b' e e' : Wd} {s : Sp} {L : ℕ → Pat} {j : ℕ} {w : Expr}

theorem inc_good (ok : D.Ok) (hk : s.key = some k) (h : e.inc D k = some c) : Good c :=
  (e.spec ok (s.jumps hk).1 (s.jumps hk).2 le_rfl D.rank_eps h).good

/-! ## A larger base -/

theorem leB_mono (ok : D.Ok) (okN : N.Ok) (le : D.rank ≤ N.rank) (g : GoodE w) (h : LeB D w) : LeB N w :=
  (leB_iff okN g).mpr (((leB_iff ok g).mp h).trans le)

theorem under_mono (ok : D.Ok) (okN : N.Ok) (le : D.rank ≤ N.rank) (g : GoodE w) {u v : Expr}
    (h : under D u v w = true) : under N u v w = true := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · exact under_of (leB_mono ok okN le g h)
    · rw [under,h]; simp
  · rw [under,h]; simp

theorem lowLead_mono (ok : D.Ok) (okN : N.Ok) (le : D.rank ≤ N.rank) (g : Good c) {u v : Expr}
    (h : lowLead D u v c = true) : lowLead N u v c = true := by
  rcases c with _|⟨⟨_|w,f⟩,t⟩
  · rfl
  · rfl
  · exact under_mono ok okN le ⟨g.sorted.1.1,g.clean.1,g.fine _ _ List.mem_cons_self w rfl⟩ h

theorem absorbS_mono (ok : D.Ok) (okN : N.Ok) (le : D.rank ≤ N.rank) (g' : KGoodS k') (gc : Good c)
    (h : absorbS D k k' c = some d) : absorbS N k k' c = some d := by
  cases k with
  | none => cases k' with
    | none => exact h
    | some k' => cases h
  | some k => cases k' with
    | none =>
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = some d at h
      change (if lowLead N k.2.1 k.2.2 c = true then some [] else none) = some d
      split at h
      next t => rw [if_pos (lowLead_mono ok okN le gc t)]; exact h
      next => cases h
    | some k' =>
      have g' : KGood k' := g'
      change absorb D k k' c = some d at h
      change absorb N k k' c = some d
      unfold absorb at h ⊢
      split at h
      next s => rw [if_pos s]; exact h
      next s =>
        rw [if_neg s]
        split at h
        next t =>
          obtain ⟨lex,t⟩ := Bool.and_eq_true_iff.mp t
          obtain ⟨hu,t⟩ := Bool.and_eq_true_iff.mp t
          obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp t
          rw [if_pos (by
            rw [lowOK,lex,under_mono ok okN le g'.pos hu,under_mono ok okN le g'.coef hv,
              lowLead_mono ok okN le gc hc]; rfl)]
          exact h
        next => cases h

theorem one_good : Good [(none,(0:NONote))] := Good.one 0

/-- **The amount does not change over a larger base.** -/
theorem inc_mono (ok : D.Ok) (okN : N.Ok) (le : D.rank ≤ N.rank) : ∀ (e : Wd) {k : SKey} {c : Cnf},
    e.inc D k = some c → e.inc N k = some c
  | .one s, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some]
    exact absorbS_mono ok okN le (s.jumps hk).1 one_good h
  | .put s X, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw'⟩ := Option.bind_eq_some_iff.mp hw
    rw [hk,Option.bind_some,hw,Option.bind_some]
    exact absorbS_mono ok okN le (s.jumps hk).1 (((X.reads hx).ok.expr hw').1.digit 0) h
  | .sm s X n, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,hf,Option.bind_some]
    exact absorbS_mono ok okN le (s.jumps hk).1 (Good.one f) h
  | .cat a b, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.map_eq_some_iff.mp h
    rw [inc_mono ok okN le a hx,Option.bind_some,inc_mono ok okN le b hy,Option.map_some,h]
  | .cap s a, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,inc_mono ok okN le a hc,Option.bind_some]
    split at h
    · cases h
    next ne => rw [if_neg ne]; exact absorbS_mono ok okN le (s.jumps hk).1 ((inc_good ok hk hc).mul _) h
  | .inn s a, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,inc_mono ok okN le a hc,Option.bind_some]
    split at h
    · cases h
    next ne => rw [if_neg ne]; exact absorbS_mono ok okN le (s.jumps hk).1 ((inc_good ok hk hc).mul _) h
  | .ptr s a b, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,inc_mono ok okN le a hx,Option.bind_some,inc_mono ok okN le b hy,Option.bind_some]
    split at h
    · cases h
    next ne =>
      rw [if_neg ne]
      exact absorbS_mono ok okN le (s.jumps hk).1 (((inc_good ok hk hx).add (inc_good ok hk hy)).mul _) h
  | .ovr s a X n, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,inc_mono ok okN le a hc,Option.bind_some,hf,Option.bind_some]
    split at h
    · cases h
    next ne => rw [if_neg ne]; exact absorbS_mono ok okN le (s.jumps hk).1 ((inc_good ok hk hc).mul _) h
  | .nst s a b d, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,inc_mono ok okN le a hx,Option.bind_some,inc_mono ok okN le b hy,Option.bind_some,
      inc_mono ok okN le d hz,Option.bind_some]
    split at h
    · cases h
    next ne =>
      rw [if_neg ne]
      exact absorbS_mono ok okN le (s.jumps hk).1
        ((((inc_good ok hk hx).add (inc_good ok hk hy)).add (inc_good ok hk hz)).mul _) h
  | .hi s w n, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hk,Option.bind_some,inc_mono ok okN le w hc,Option.bind_some]
    split at h
    · cases h
    next ne => rw [if_neg ne]; exact absorbS_mono ok okN le (s.jumps hk).1 ((inc_good ok hk hc).mul _) h
  | .mk s w p v, k, c, h => by
    rw [Wd.inc] at h ⊢
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [hm,Option.bind_some,hk,Option.bind_some,inc_mono ok okN le w hc,Option.bind_some]
    split at h
    · cases h
    next ne => rw [if_neg ne]; exact absorbS_mono ok okN le (s.jumps hk).1 ((inc_good ok hk hc).mul _) h

/-! ## What an amount gives over a base that bounds the parts -/

theorem lowS_of (b : Bounds D s.trees) (hk : s.key = some k) : LowS D k := by
  cases s with
  | eps => rw [Sp.key] at hk; obtain rfl := Option.some.inj hk; trivial
  | ins i P Q =>
    rw [Sp.key] at hk
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨b P List.mem_cons_self u hu,b Q (List.mem_cons_of_mem _ (List.mem_singleton_self _)) v hv⟩

theorem inc_low : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.inc D k = some c → Bounds D e.trees → e.San (lowA D)
  | .one s, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨k',hk,lowS_of b hk,trivial⟩
  | .put s X, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨w,hw,k',hk,lowS_of (fun Y m => b Y (List.mem_cons_of_mem _ m)) hk,b X List.mem_cons_self w hw⟩
  | .sm s X n, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨f,hf,k',hk,lowS_of b hk,trivial⟩
  | .cat x y, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.San]
    exact ⟨inc_low x hx fun X m => b X (List.mem_append_left _ m),
      inc_low y hy fun X m => b X (List.mem_append_right _ m)⟩
  | .cap s a, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact inc_low a hc b
  | .inn s a, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact inc_low a hc b
  | .ptr s x y, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]
    exact ⟨inc_low x hx fun X m => b X (List.mem_append_left _ m),
      inc_low y hy fun X m => b X (List.mem_append_right _ m)⟩
  | .ovr s a X n, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => rw [Wd.San]; exact ⟨⟨f,hf,(not_or.mp ne).2⟩,inc_low a hc b⟩
  | .nst s x y z, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]
    exact ⟨⟨inc_low x hx fun X m => b X (List.mem_append_left _ (List.mem_append_left _ m)),
      inc_low y hy fun X m => b X (List.mem_append_left _ (List.mem_append_right _ m))⟩,
      inc_low z hz fun X m => b X (List.mem_append_right _ m)⟩
  | .hi s w n, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => rw [Wd.San]; exact ⟨not_not.mp (not_or.mp ne).2,inc_low w hc b⟩
  | .mk s w p v, k, c, h, b => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨by rw [hm]; rfl,inc_low w hc b⟩

/-- In every larger step the sum is zero; the lead is bounded; so is the step, if the sum is not zero. -/
structure UpOK (D : Desc) (F : SKey → Option Cnf) (k : SKey) (c : Cnf) : Prop where
  up : ∀ k', KGoodS k' → SLt k k' → F k' = some []
  lead : LeadB D c
  low : c.isEmpty ≠ true → LowS D k

theorem abs_up {k1 : SKey} {c1 : Cnf} (g : KGoodS k) (g1 : KGoodS k1) (h : absorbS D k k1 c1 = some c)
    (lo : LowS D k1) (l : LeadB D c1) : UpOK D (fun k' => absorbS D k' k1 c1) k c := by
  rcases absorbS_lt g g1 h with ⟨rfl,rfl⟩|⟨lt,rfl⟩
  · exact ⟨fun k' g' l' => absorbS_lowL g' g1 lo l l',l,fun _ => lo⟩
  · exact ⟨fun k' g' l' => absorbS_lowL g' g1 lo l (lt.trans l'),trivial,fun q => absurd rfl q⟩

theorem up_add {F F' : SKey → Option Cnf} (A : UpOK D F k c) (B : UpOK D F' k d) :
    LeadB D (cnfAdd c d) ∧ ((cnfAdd c d).isEmpty ≠ true → LowS D k) := by
  refine ⟨lead_add A.lead B.lead,fun ne => ?_⟩
  by_cases ey : d.isEmpty = true
  · rw [List.isEmpty_iff] at ey
    subst ey
    exact A.low ne
  · exact B.low ey

theorem inc_up : ∀ (e : Wd) {k : SKey} {c : Cnf}, KGoodS k → e.inc D k = some c → e.San (lowA D) →
    UpOK D (e.inc D) k c
  | .one s, k, c, g, h, sm => by
    rw [Wd.inc] at h
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k2,hk2,lo,l⟩ := sm
    obtain rfl := Option.some.inj (hk.symm.trans hk2)
    have q := abs_up g (s.jumps hk).1 h lo l
    exact ⟨fun k' g' l' => by rw [Wd.inc,hk]; exact q.up k' g' l',q.lead,q.low⟩
  | .put s X, k, c, g, h, sm => by
    rw [Wd.inc] at h
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w2,hw2,k2,hk2,lo,l⟩ := sm
    obtain rfl := Option.some.inj (hk.symm.trans hk2)
    obtain rfl := Option.some.inj (hw.symm.trans hw2)
    have q := abs_up g (s.jumps hk).1 h lo l
    exact ⟨fun k' g' l' => by rw [Wd.inc,hk,Option.bind_some,hw]; exact q.up k' g' l',q.lead,q.low⟩
  | .sm s X n, k, c, g, h, sm => by
    rw [Wd.inc] at h
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w2,hw2,k2,hk2,lo,l⟩ := sm
    obtain rfl := Option.some.inj (hk.symm.trans hk2)
    obtain rfl := Option.some.inj (hw.symm.trans hw2)
    have q := abs_up g (s.jumps hk).1 h lo l
    exact ⟨fun k' g' l' => by rw [Wd.inc,hk,Option.bind_some,hw]; exact q.up k' g' l',q.lead,q.low⟩
  | .cat a b, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have A := inc_up a g hx sm.1
    have B := inc_up b g hy sm.2
    have W := up_add A B
    exact ⟨fun k' g' l' => by rw [Wd.inc,A.up k' g' l',Option.bind_some,B.up k' g' l']; rfl,W.1,W.2⟩
  | .cap s a, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have A := inc_up a (s.jumps hk).1 hc sm
    have q := abs_up g (s.jumps hk).1 h (A.low ne) (lead_mul A.lead _)
    exact ⟨fun k' g' l' => by rw [Wd.inc,hk,Option.bind_some,hc,Option.bind_some,if_neg ne]; exact q.up k' g' l',
      q.lead,q.low⟩
  | .inn s a, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have A := inc_up a (s.jumps hk).1 hc sm
    have q := abs_up g (s.jumps hk).1 h (A.low ne) (lead_mul A.lead _)
    exact ⟨fun k' g' l' => by rw [Wd.inc,hk,Option.bind_some,hc,Option.bind_some,if_neg ne]; exact q.up k' g' l',
      q.lead,q.low⟩
  | .ovr s a X n, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have A := inc_up a (s.jumps hk).1 hc sm.2
    have q := abs_up g (s.jumps hk).1 h (A.low (not_or.mp ne).1) (lead_mul A.lead _)
    exact ⟨fun k' g' l' => by
      rw [Wd.inc,hk,Option.bind_some,hc,Option.bind_some,hf,Option.bind_some,if_neg ne]; exact q.up k' g' l',
      q.lead,q.low⟩
  | .mk s w p v, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have A := inc_up w (s.jumps hk).1 hc sm.2
    have q := abs_up g (s.jumps hk).1 h (A.low ne) (lead_mul A.lead _)
    exact ⟨fun k' g' l' => by
      rw [Wd.inc,hm,Option.bind_some,hk,Option.bind_some,hc,Option.bind_some,if_neg ne]; exact q.up k' g' l',
      q.lead,q.low⟩
  | .hi s w n, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have A := inc_up w (s.jumps hk).1 hc sm.2
    have q := abs_up g (s.jumps hk).1 h (A.low (not_or.mp ne).1) (lead_mul A.lead _)
    exact ⟨fun k' g' l' => by
      rw [Wd.inc,hk,Option.bind_some,hc,Option.bind_some,if_neg ne]; exact q.up k' g' l',q.lead,q.low⟩
  | .ptr s a b, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g1 := (s.jumps hk).1
    have W := up_add (inc_up a g1 hx sm.1) (inc_up b g1 hy sm.2)
    have q := abs_up g g1 h (W.2 ne) (lead_mul W.1 _)
    exact ⟨fun k' g' l' => by
      rw [Wd.inc,hk,Option.bind_some,hx,Option.bind_some,hy,Option.bind_some,if_neg ne]; exact q.up k' g' l',
      q.lead,q.low⟩
  | .nst s a b d, k, c, g, h, sm => by
    rw [Wd.inc] at h
    rw [Wd.San] at sm
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g1 := (s.jumps hk).1
    have W := up_add (inc_up a g1 hx sm.1.1) (inc_up b g1 hy sm.1.2)
    have V := up_add (F:=fun _ => some []) ⟨fun _ _ _ => rfl,W.1,W.2⟩ (inc_up d g1 hz sm.2)
    have q := abs_up g g1 h (V.2 ne) (lead_mul V.1 _)
    exact ⟨fun k' g' l' => by
      rw [Wd.inc,hk,Option.bind_some,hx,Option.bind_some,hy,Option.bind_some,hz,Option.bind_some,if_neg ne]
      exact q.up k' g' l',q.lead,q.low⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

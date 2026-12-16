import LogicUnity.CrossRepo.Gain2KPrimeEnvelope
import LogicUnity.CrossRepo.Gain2CalibPosition

/-!
# Retained-prefix `Step0` descent on `K′` children and strict `D_ω f0 (0) + ω ≤ rank KPRoot ≤ gain 2`

Continues A-R1089 (`Gain2KPrimeEnvelope`, Component 8 / Front 1).

1. **General `iterLx` reduction (`red_node_iter`, `red_unit_Lx`):**
   Let `iterLx n := Term.rep (fun j => .unit j Lx) n .nil`. Inside any `none`-owned Items
   position under an arbitrary frame stack `fs`, `Lx` inside `iterLx (k + 1)` accesses frame
   `fs.length` (whose captured list is `iterLx k`, strictly smaller than `k + 1`). By induction
   on `k`, every `.node i (iterLx k)` (in any zone `z` with `z.under = .items`) reduces via
   `Step0` to `.node i .nil`, and every `.unit (iterLx k) Lx` reduces to `.node (iterLx k) .nil`.

2. **Strict rank monotonicity along `child n` and strict global lower bound on `gain 2`:**
   - `child_to_succ_prev`: `ReflTransGen Step0 (child (n + 1)) (.node (child n) .nil)` for all `n`.
   - `rank_succ_of_root_leaf`: `HasRankRaw (.node t .nil).rows β → ∃ α, β = α + 1 ∧ HasRankRaw t.rows α`.
   - `child_rank_succ_le`: `rank (child n) + 1 ≤ rank (child (n + 1))` for all `n : ℕ`.
   - `child_rank_ge_add`: `(⨆ m, nestValue m) + n ≤ rank (child (n + 1))` for all `n : ℕ`.
   - `KPRoot_rank_ge_add_omega`: `(⨆ m, nestValue m) + ω ≤ rank KPRoot ≤ BOCutSeries.gain 2`.
   - `nest_iSup_lt_gain_two` & `Domega_lt_gain_two`: strict inequalities
     `D ω f0 0 ≤ ⨆ m, nestValue m < (⨆ m, nestValue m) + ω ≤ BOCutSeries.gain 2`.

3. **Prefix-free retained-copy `Step0` descent to `nest m` (A-R1089's remaining question):**
   - `child_to_retainedU2` & `child_to_retainedNest`: for every `n, m : ℕ`,
     `ReflTransGen Step0 (child (n + 1)) (retainedNest n m)` where
     `retainedNest n m = rootI (.unit (iterLx n) (.mark .kf (.copy .nil (nest m))))`,
     retaining all `n` earlier iterations of `Lx` in frame 0 with no prefix truncation.
   - `evq_retainedNest`: exact `evq` formula `ω ^ ω ^ (H (2^m) Delta 0 kfop ((evq Lx []).op^[n] 0))`,
     dominating `nestValue m` while its base argument `(evq Lx []).op^[n] 0` remains `< w`.
-/

namespace LogicUnity.CrossRepo.Gain2KPrimeRetained

open Ordinal Order Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone)
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableFrontier
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form Top Cursor)
open LogicUnity.CrossRepo.DeepRequestsBound (kfop kfop_good)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0 desc0_inv)
open LogicUnity.CrossRepo.Gain2DepthWitness (U nest)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot rootI Lx P1 KP_lim desc_KP KP_ok)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child iter_lt)
open LogicUnity.CrossRepo.Gain2KPrimeEnvelope (child_bound le_rank)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq evq_le_rank copy_act)
open LogicUnity.CrossRepo.Gain2PtOmegaWitness (rs_Delta evq_wrap)
open LogicUnity.CrossRepo.Gain2CalibNest (H H_rmap nestValue Domega_le_nest)
open LogicUnity.CrossRepo.Gain2CalibPsi (w)

private abbrev O := Ordinal.{0}

/-- `n` nested iterations of `unit · Lx` over `nil`. -/
def iterLx (n : ℕ) : Items := Term.rep (fun j => .unit j Lx) n .nil

theorem iterLx_zero : iterLx 0 = .nil := rfl

theorem iterLx_succ (n : ℕ) : iterLx (n + 1) = .unit (iterLx n) Lx :=
  Term.rep_succ _ n .nil

theorem child_eq_iterLx (n : ℕ) : child n = rootI (iterLx n) := rfl

theorem Lx_lift (a δ : ℕ) : Lx.lift a δ = Lx := rfl

theorem iterLx_lift (n a δ : ℕ) : (iterLx n).lift a δ = iterLx n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterLx_succ]
    simp [Term.lift, ih, Lx_lift]

theorem iterLx_ok (n : ℕ) : (iterLx n).Ok Top 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [iterLx_succ]
    refine ⟨ih, ?_⟩
    simp [Lx, P1, Gain2KPrimePath.M, Term.Ok]

theorem child_ok (n : ℕ) : (child n).Ok Top 0 := ⟨trivial, trivial, iterLx_ok n⟩

/-! ### 1. General zoned contexts for `Step0` -/

/-- A `Step0`-compatible context with hole of zone `z`, enclosing frame stack `fs`,
and current owner form `own`. -/
structure ZCtx (z : Zone) where
  plug : Term z → Roots
  fs : List Cap
  own : Form
  mv : ∀ {t u : Term z}, Term.Move fs own t u → Step0 (plug t) (plug u)
  lm : ∀ {t : Term z} {f : ℕ → Term z} (m : ℕ), Term.Lim t f → Step0 (plug t) (plug (f m))

def ZCtx.root : ZCtx .roots where
  plug t := t
  fs := []
  own := none
  mv h := .move h
  lm m h := .lim m h

def ZCtx.node {z : Zone} (c : ZCtx z) (i : Term z) : ZCtx z.under where
  plug k := c.plug (.node i k)
  fs := c.fs
  own := none
  mv h := c.mv (.node h)
  lm m h := c.lm m (.node h)

def ZCtx.req {z : Zone} (c : ZCtx z) (r : ℕ) (i : Term z) : ZCtx .items where
  plug k := c.plug (.req r i k)
  fs := c.fs
  own := some r
  mv h := c.mv (.req h)
  lm m h := c.lm m (.req h)

def ZCtx.unit (c : ZCtx .items) (i : Items) : ZCtx .forest where
  plug l := c.plug (.unit i l)
  fs := c.fs ++ [⟨c.own, i⟩]
  own := c.own
  mv h := c.mv (.unit h)
  lm m h := c.lm m (.unit h)

def ZCtx.mark (c : ZCtx .forest) (l : Forest) : ZCtx .body where
  plug b := c.plug (.mark l b)
  fs := c.fs
  own := c.own
  mv h := c.mv (.mark h)
  lm m h := c.lm m (.mark h)

def ZCtx.copy (c : ZCtx .body) (b : Body) : ZCtx .items where
  plug k := c.plug (.copy b k)
  fs := c.fs
  own := some (c.fs.length - 1)
  mv h := c.mv (.deep h)
  lm m h := c.lm m (.deep h)

/-- Helper for `.node i k` when `z.under = .items`. -/
def nodeItem {z : Zone} (hz : z.under = .items) (i : Term z) (k : Items) : Term z :=
  .node i (hz.symm ▸ k)

def ZCtx.nodeI {z : Zone} (c : ZCtx z) (hz : z.under = .items) (i : Term z) : ZCtx .items where
  plug k := c.plug (nodeItem hz i k)
  fs := c.fs
  own := none
  mv h := by
    cases z <;> cases hz
    · exact c.mv (.node h)
    · exact c.mv (.node h)
    · exact c.mv (.node h)
    · exact c.mv (.node h)
  lm m h := by
    cases z <;> cases hz
    · exact c.lm m (.node h)
    · exact c.lm m (.node h)
    · exact c.lm m (.node h)
    · exact c.lm m (.node h)

theorem ZCtx.nodeLeaf0 {z : Zone} (c : ZCtx z) (hz : z.under = .items) (i : Term z) (k : Items) :
    Step0 (c.plug (nodeItem hz i (.node k .nil))) (c.plug (nodeItem hz i k)) := by
  cases z <;> cases hz
  · exact c.lm 0 (Term.Lim.nodeLeaf i k)
  · exact c.lm 0 (Term.Lim.nodeLeaf i k)
  · exact c.lm 0 (Term.Lim.nodeLeaf i k)
  · exact c.lm 0 (Term.Lim.nodeLeaf i k)

/-! ### 2. Reducing `iterLx k` under any `none`-owned `node` context -/

private theorem reqLeaf_items (c : ZCtx .items) {d : ℕ} {p : Items}
    (hd : d < c.fs.length) (hfs : c.fs[d]'hd = ⟨none, p⟩) (hp : p.lift d (c.fs.length - d) = p)
    (i : Items) :
    Step0 (c.plug (.req d i .nil)) (c.plug (.node i p)) := by
  have hm := Term.Move.reqLeaf (fs := c.fs) (own := c.own) (c := d) (i := i) hd
  rw [hfs, hp] at hm
  exact c.mv hm

private theorem reqLeaf_forest (c : ZCtx .forest) {d : ℕ} {p : Items}
    (hd : d < c.fs.length) (hfs : c.fs[d]'hd = ⟨none, p⟩) (hp : p.lift d (c.fs.length - d) = p)
    (i : Forest) :
    Step0 (c.plug (.req d i .nil)) (c.plug (.node i p)) := by
  have hm := Term.Move.reqLeaf (fs := c.fs) (own := c.own) (c := d) (i := i) hd
  rw [hfs, hp] at hm
  exact c.mv hm

/-- Mutual reduction of `iterLx k` under any `nodeItem` context (`z.under = .items`),
and of `.unit (iterLx k) Lx` under any `none`-owned Items context. -/
theorem red_node_iter_and_unit : ∀ (k : ℕ),
    (∀ {z : Zone} (hz : z.under = .items) (c : ZCtx z) (i : Term z),
      ReflTransGen Step0 (c.plug (nodeItem hz i (iterLx k))) (c.plug (nodeItem hz i .nil))) ∧
    (∀ (ci : ZCtx .items), ci.own = none →
      ReflTransGen Step0 (ci.plug (.unit (iterLx k) Lx)) (ci.plug (.node (iterLx k) .nil)))
  | 0 => by
    refine ⟨fun _ _ _ => .refl, fun ci hown => ?_⟩
    rcases ci with ⟨plug, fs, own, mv, lm⟩
    dsimp only at hown
    subst hown
    let ci : ZCtx .items := ⟨plug, fs, none, mv, lm⟩
    -- k = 0: iterLx 0 = .nil
    let d := ci.fs.length
    let cf : ZCtx .forest := ci.unit .nil
    let cb : ZCtx .body := cf.mark .kf
    let cc : ZCtx .items := cb.copy .nil
    have hcc_own : cc.own = some d := by
      simp [cc, cb, cf, ZCtx.copy, ZCtx.mark, ZCtx.unit, d]
    have hd1 : d < (cc.unit .nil).fs.length := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d]
    have hfs1 : (cc.unit .nil).fs[d]'hd1 = ⟨none, .nil⟩ := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d, ci]
    have hd0 : d < cc.fs.length := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d]
    have hfs0 : cc.fs[d]'hd0 = ⟨none, .nil⟩ := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d, ci]
    -- P1 -> .node .nil .nil inside cc
    have s1 : Step0 (cc.plug P1) (cc.plug (.unit .nil (.req d .nil .nil))) := by
      apply (cc.unit .nil).mv
      have h := Term.Move.mark0 (gs := cc.fs) (F := ⟨cc.own, .nil⟩) (own := cc.own) (l := .nil)
      simpa [ZCtx.unit, hcc_own, Gain2KPrimePath.M, Term.X, Term.lift] using h
    have s2 : Step0 (cc.plug (.unit .nil (.req d .nil .nil)))
        (cc.plug (.unit .nil (.node .nil .nil))) :=
      reqLeaf_forest (cc.unit .nil) hd1 hfs1 rfl .nil
    have s3 : Step0 (cc.plug (.unit .nil (.node .nil .nil))) (cc.plug (.unit .nil .nil)) :=
      cc.lm 0 (Term.Lim.unitLeaf .nil .nil)
    have s4 : Step0 (cc.plug (.unit .nil .nil)) (cc.plug (.req d .nil .nil)) := by
      apply cc.mv
      have h := Term.Move.unit0 (fs := cc.fs) (own := cc.own) (i := .nil)
      simpa [hcc_own, Term.X] using h
    have s5 : Step0 (cc.plug (.req d .nil .nil)) (cc.plug (.node .nil .nil)) :=
      reqLeaf_items cc hd0 hfs0 rfl .nil
    -- Exhaust copy, mark, kf, unit
    have s6 : Step0 (cb.plug (.copy .nil (.node .nil .nil))) (cb.plug (.copy .nil .nil)) :=
      cb.lm 0 (Term.Lim.copyLeaf .nil .nil)
    have s7 : Step0 (cb.plug (.copy .nil .nil)) (cb.plug (.node .nil .nil)) :=
      cb.mv (Term.Move.copy (gs := ci.fs) (F := ⟨none, .nil⟩) (own := none) (b := .nil))
    have s8 : Step0 (cf.plug (.mark .kf (.node .nil .nil))) (cf.plug (.mark .kf .nil)) :=
      cf.lm 0 (Term.Lim.markLeaf .kf .nil)
    have s9 : Step0 (cf.plug (.mark .kf .nil)) (cf.plug (.node .kf .nil)) :=
      cf.mv (Term.Move.mark0 (gs := ci.fs) (F := ⟨none, .nil⟩) (own := none) (l := .kf))
    have s10 : Step0 (ci.plug (.unit .nil (.node .kf .nil))) (ci.plug (.unit .nil .kf)) :=
      ci.lm 0 (Term.Lim.unitLeaf .nil .kf)
    have s11 : Step0 (cf.plug .kf) (cf.plug (.mark .nil (.copy .nil (.node .nil .nil)))) :=
      cf.mv (Term.Move.kf (gs := ci.fs) (F := ⟨none, .nil⟩) (own := none))
    have s12 : Step0 (cf.plug (.mark .nil (.copy .nil (.node .nil .nil))))
        (cf.plug (.mark .nil (.copy .nil .nil))) :=
      (cf.mark .nil).lm 0 (Term.Lim.copyLeaf .nil .nil)
    have s13 : Step0 (cf.plug (.mark .nil (.copy .nil .nil)))
        (cf.plug (.mark .nil (.node .nil .nil))) :=
      (cf.mark .nil).mv (Term.Move.copy (gs := ci.fs) (F := ⟨none, .nil⟩) (own := none) (b := .nil))
    have s14 : Step0 (cf.plug (.mark .nil (.node .nil .nil))) (cf.plug (.mark .nil .nil)) :=
      cf.lm 0 (Term.Lim.markLeaf .nil .nil)
    have s15 : Step0 (cf.plug (.mark .nil .nil)) (cf.plug (.node .nil .nil)) :=
      cf.mv (Term.Move.mark0 (gs := ci.fs) (F := ⟨none, .nil⟩) (own := none) (l := .nil))
    have s16 : Step0 (ci.plug (.unit .nil (.node .nil .nil))) (ci.plug (.unit .nil .nil)) :=
      ci.lm 0 (Term.Lim.unitLeaf .nil .nil)
    have s17 : Step0 (ci.plug (.unit .nil .nil)) (ci.plug (.node .nil .nil)) :=
      ci.mv (Term.Move.unit0 (fs := ci.fs) (own := none) (i := .nil))
    exact ((((((((((((((((ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail
      s7).tail s8).tail s9).tail s10).tail s11).tail s12).tail s13).tail s14).tail s15).tail
      s16).tail s17
  | k + 1 => by
    obtain ⟨ih_node, ih_unit⟩ := red_node_iter_and_unit k
    have h_node : ∀ {z : Zone} (hz : z.under = .items) (c : ZCtx z) (i : Term z),
        ReflTransGen Step0 (c.plug (nodeItem hz i (iterLx (k + 1)))) (c.plug (nodeItem hz i .nil)) := by
      intro z hz c i
      rw [iterLx_succ]
      have h1 := ih_unit (c.nodeI hz i) rfl
      have h2 := c.nodeLeaf0 hz i (iterLx k)
      have h3 := ih_node hz c i
      exact (h1.tail h2).trans h3
    refine ⟨h_node, fun ci hown => ?_⟩
    let p := iterLx (k + 1)
    let d := ci.fs.length
    let cf : ZCtx .forest := ci.unit p
    let cb : ZCtx .body := cf.mark .kf
    let cc : ZCtx .items := cb.copy .nil
    have hcc_own : cc.own = some d := by
      simp [cc, cb, cf, ZCtx.copy, ZCtx.mark, ZCtx.unit, d]
    have hd1 : d < (cc.unit .nil).fs.length := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d]
    have hfs1 : (cc.unit .nil).fs[d]'hd1 = ⟨none, p⟩ := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d, hown]
    have hd0 : d < cc.fs.length := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d]
    have hfs0 : cc.fs[d]'hd0 = ⟨none, p⟩ := by
      simp [cc, cb, cf, ZCtx.unit, ZCtx.copy, ZCtx.mark, d, hown]
    have hp_lift : ∀ a δ, p.lift a δ = p := fun a δ => iterLx_lift (k + 1) a δ
    -- Phase 1: P1 -> .node .nil .nil inside cc
    have s1 : Step0 (cc.plug P1) (cc.plug (.unit .nil (.req d .nil .nil))) := by
      apply (cc.unit .nil).mv
      have h := Term.Move.mark0 (gs := cc.fs) (F := ⟨cc.own, .nil⟩) (own := cc.own) (l := .nil)
      simpa [ZCtx.unit, hcc_own, Gain2KPrimePath.M, Term.X, Term.lift] using h
    have s2 : Step0 (cc.plug (.unit .nil (.req d .nil .nil)))
        (cc.plug (.unit .nil (.node .nil p))) :=
      reqLeaf_forest (cc.unit .nil) hd1 hfs1 (hp_lift _ _) .nil
    have r2 : ReflTransGen Step0 (cc.plug (.unit .nil (.node .nil p)))
        (cc.plug (.unit .nil (.node .nil .nil))) :=
      h_node rfl (cc.unit .nil) .nil
    have s3 : Step0 (cc.plug (.unit .nil (.node .nil .nil))) (cc.plug (.unit .nil .nil)) :=
      cc.lm 0 (Term.Lim.unitLeaf .nil .nil)
    have s4 : Step0 (cc.plug (.unit .nil .nil)) (cc.plug (.req d .nil .nil)) := by
      apply cc.mv
      have h := Term.Move.unit0 (fs := cc.fs) (own := cc.own) (i := .nil)
      simpa [hcc_own, Term.X] using h
    have s5 : Step0 (cc.plug (.req d .nil .nil)) (cc.plug (.node .nil p)) :=
      reqLeaf_items cc hd0 hfs0 (hp_lift _ _) .nil
    have r5 : ReflTransGen Step0 (cc.plug (.node .nil p)) (cc.plug (.node .nil .nil)) :=
      h_node rfl cc .nil
    -- Phase 2: exhaust copy, mark, kf
    have s6 : Step0 (cb.plug (.copy .nil (.node .nil .nil))) (cb.plug (.copy .nil .nil)) :=
      cb.lm 0 (Term.Lim.copyLeaf .nil .nil)
    have s7 : Step0 (cb.plug (.copy .nil .nil)) (cb.plug (.node .nil p)) := by
      apply cb.mv
      have h := Term.Move.copy (gs := ci.fs) (F := ⟨ci.own, p⟩) (own := cb.own) (b := .nil)
      simpa [cb, cf, ZCtx.mark, ZCtx.unit, hown, hp_lift, Term.X] using h
    have r7 : ReflTransGen Step0 (cb.plug (.node .nil p)) (cb.plug (.node .nil .nil)) :=
      h_node rfl cb .nil
    have s8 : Step0 (cf.plug (.mark .kf (.node .nil .nil))) (cf.plug (.mark .kf .nil)) :=
      cf.lm 0 (Term.Lim.markLeaf .kf .nil)
    have s9 : Step0 (cf.plug (.mark .kf .nil)) (cf.plug (.node .kf p)) := by
      apply cf.mv
      have h := Term.Move.mark0 (gs := ci.fs) (F := ⟨ci.own, p⟩) (own := cf.own) (l := .kf)
      simpa [cf, ZCtx.unit, hown, hp_lift, Term.X] using h
    have r9 : ReflTransGen Step0 (cf.plug (.node .kf p)) (cf.plug (.node .kf .nil)) :=
      h_node rfl cf .kf
    have s10 : Step0 (ci.plug (.unit p (.node .kf .nil))) (ci.plug (.unit p .kf)) :=
      ci.lm 0 (Term.Lim.unitLeaf p .kf)
    have s11 : Step0 (cf.plug .kf) (cf.plug (.mark .nil (.copy .nil (.node .nil p)))) := by
      apply cf.mv
      have h := Term.Move.kf (gs := ci.fs) (F := ⟨ci.own, p⟩) (own := cf.own)
      simpa [cf, ZCtx.unit, hown, hp_lift, Term.X] using h
    have r11 : ReflTransGen Step0 (cf.plug (.mark .nil (.copy .nil (.node .nil p))))
        (cf.plug (.mark .nil (.copy .nil (.node .nil .nil)))) :=
      h_node rfl ((cf.mark .nil).copy .nil) .nil
    have s12 : Step0 (cf.plug (.mark .nil (.copy .nil (.node .nil .nil))))
        (cf.plug (.mark .nil (.copy .nil .nil))) :=
      (cf.mark .nil).lm 0 (Term.Lim.copyLeaf .nil .nil)
    have s13 : Step0 (cf.plug (.mark .nil (.copy .nil .nil)))
        (cf.plug (.mark .nil (.node .nil p))) := by
      apply (cf.mark .nil).mv
      have h := Term.Move.copy (gs := ci.fs) (F := ⟨ci.own, p⟩) (own := (cf.mark .nil).own) (b := .nil)
      simpa [cf, ZCtx.mark, ZCtx.unit, hown, hp_lift, Term.X] using h
    have r13 : ReflTransGen Step0 (cf.plug (.mark .nil (.node .nil p)))
        (cf.plug (.mark .nil (.node .nil .nil))) :=
      h_node rfl (cf.mark .nil) .nil
    have s14 : Step0 (cf.plug (.mark .nil (.node .nil .nil))) (cf.plug (.mark .nil .nil)) :=
      cf.lm 0 (Term.Lim.markLeaf .nil .nil)
    have s15 : Step0 (cf.plug (.mark .nil .nil)) (cf.plug (.node .nil p)) := by
      apply cf.mv
      have h := Term.Move.mark0 (gs := ci.fs) (F := ⟨ci.own, p⟩) (own := cf.own) (l := .nil)
      simpa [cf, ZCtx.unit, hown, hp_lift, Term.X] using h
    have r15 : ReflTransGen Step0 (cf.plug (.node .nil p)) (cf.plug (.node .nil .nil)) :=
      h_node rfl cf .nil
    have s16 : Step0 (ci.plug (.unit p (.node .nil .nil))) (ci.plug (.unit p .nil)) :=
      ci.lm 0 (Term.Lim.unitLeaf p .nil)
    have s17 : Step0 (ci.plug (.unit p .nil)) (ci.plug (.node p p)) := by
      apply ci.mv
      have h := Term.Move.unit0 (fs := ci.fs) (own := ci.own) (i := p)
      simpa [hown, Term.X] using h
    have r17 : ReflTransGen Step0 (ci.plug (.node p p)) (ci.plug (.node p .nil)) :=
      h_node rfl ci p
    exact (((((((((((((((((((((ReflTransGen.single s1).tail s2).trans r2).tail s3).tail s4).tail
      s5).trans r5).tail s6).tail s7).trans r7).tail s8).tail s9).trans r9).tail s10).tail
      s11).trans r11).tail s12).tail s13).trans r13).tail s14).tail s15).trans r15
      |>.tail s16 |>.tail s17 |>.trans r17

theorem red_node_iter (k : ℕ) {z : Zone} (hz : z.under = .items) (c : ZCtx z) (i : Term z) :
    ReflTransGen Step0 (c.plug (nodeItem hz i (iterLx k))) (c.plug (nodeItem hz i .nil)) :=
  (red_node_iter_and_unit k).1 hz c i

theorem red_unit_Lx (k : ℕ) (ci : ZCtx .items) (hown : ci.own = none) :
    ReflTransGen Step0 (ci.plug (.unit (iterLx k) Lx)) (ci.plug (.node (iterLx k) .nil)) :=
  (red_node_iter_and_unit k).2 ci hown

/-! ### 3. Strict rank monotonicity along `child n` and strict `gain 2` lower bound -/

/-- Every `child (n + 1)` descends via `Step0` to the root successor leaf `.node (child n) .nil`. -/
theorem child_to_succ_prev (n : ℕ) :
    ReflTransGen Step0 (child (n + 1)) (.node (child n) .nil) := by
  let p := iterLx n
  let cKids : ZCtx .kids := ZCtx.root.node .nil
  let cItems : ZCtx .items := cKids.node .nil
  have h1 : ReflTransGen Step0 (child (n + 1)) (.node .nil (.node .nil (.node p .nil))) := by
    rw [child_eq_iterLx, iterLx_succ]
    exact red_unit_Lx n cItems rfl
  have h2 : Step0 (.node .nil (.node .nil (.node p .nil)))
      (.node .nil (.node (.node .nil p) p)) :=
    cKids.lm 1 (Term.Lim.nodeLeaf (z := .kids) .nil p)
  have h3 : ReflTransGen Step0 (.node .nil (.node (.node .nil p) p))
      (.node .nil (.node (.node .nil p) .nil)) :=
    red_node_iter n rfl cKids (.node .nil p)
  have h4 : Step0 (.node .nil (.node (.node .nil p) .nil))
      (.node (child n) (.node .nil p)) :=
    ZCtx.root.lm 1 (Term.Lim.nodeLeaf (z := .roots) .nil (.node .nil p))
  have h5 : ReflTransGen Step0 (.node (child n) (.node .nil p))
      (.node (child n) (.node .nil .nil)) :=
    red_node_iter n rfl (ZCtx.root.node (child n)) .nil
  have h6 : Step0 (.node (child n) (.node .nil .nil)) (.node (child n) .nil) :=
    ZCtx.root.lm 0 (Term.Lim.nodeLeaf (z := .roots) (child n) .nil)
  exact ((((h1.tail h2).trans h3).tail h4).trans h5).tail h6

/-- A root leaf `.node t .nil` has rank strictly one above `t`'s rank. -/
theorem rank_succ_of_root_leaf {t : Roots} {β : O} (h : HasRankRaw (Term.node t .nil).rows β) :
    ∃ α : O, β = α + 1 ∧ HasRankRaw t.rows α := by
  have hc : Raw.case (Term.node t .nil).rows = .successor := by
    rw [DeepRequests.Block.rows_eq, DeepRequests.Cursor.read_leaf]
    change Raw.case (base ++ Cursor.root.extra t.word ++ [_]) = _
    rw [case_node]; rfl
  have hdl : (Term.node t .nil).rows.dropLast = t.rows := by
    rw [DeepRequests.Block.rows_eq, DeepRequests.Block.rows_eq, DeepRequests.Cursor.read_leaf]
    exact List.dropLast_concat
  cases h with
  | zero h' => rw [hc] at h'; cases h'
  | del h' _ => rw [hc] at h'; cases h'
  | trans h' _ _ => rw [hc] at h'; cases h'
  | lim _ _ h' _ _ => rw [hc] at h'; cases h'
  | succ _ hr =>
    rw [hdl] at hr
    exact ⟨_, rfl, hr⟩

/-- **Strict rank monotonicity along the `K′` iterate chain**:
`rank (child n) + 1 ≤ rank (child (n + 1))` for every `n : ℕ`. -/
theorem child_rank_succ_le (n : ℕ) {α β : O}
    (v : Valid (child (n + 1)).rows) (s : Stable (child (n + 1)).rows)
    (h1 : HasRankRaw (child n).rows α) (h2 : HasRankRaw (child (n + 1)).rows β) :
    α + 1 ≤ β := by
  obtain ⟨_, _, _, γ, hγ, hrγ⟩ :=
    desc0_inv (child_to_succ_prev n) (child_ok (n + 1)) v s h2
  obtain ⟨α', rfl, hrα'⟩ := rank_succ_of_root_leaf hrγ
  have heq : α' = α := hasRankRaw_unique hrα' h1
  subst heq
  exact hγ

/-- Every `child n` is valid, complete, and ranked when `child (n + k)` is. -/
theorem child_prev_ranked (n : ℕ) {β : O}
    (v : Valid (child (n + 1)).rows) (s : Stable (child (n + 1)).rows)
    (h2 : HasRankRaw (child (n + 1)).rows β) :
    Valid (child n).rows ∧ Stable (child n).rows ∧
      ∃ α : O, α + 1 ≤ β ∧ HasRankRaw (child n).rows α := by
  obtain ⟨_, _, _, γ, hγ, hrγ⟩ :=
    desc0_inv (child_to_succ_prev n) (child_ok (n + 1)) v s h2
  obtain ⟨α, rfl, hrα⟩ := rank_succ_of_root_leaf hrγ
  have pre : (child n).rows <+: (child (n + 1)).rows := Gain2KPrimeEnvelope.prefix_step n
  have two : 2 ≤ (child n).rows.length := by simp [Term.rows, base]
  exact ⟨v.prefix (List.prefix_of_prefix_length_le v.starts pre (by simp [base, two])) pre,
    stable_prefix v s pre, α, hγ, hrα⟩

/-- By induction on `n`, `rank (child (n + 1))` exceeds `⨆ m, nestValue m` by at least `n`. -/
theorem child_rank_ge_add : ∀ (n : ℕ) {α : O},
    Valid (child (n + 1)).rows → Stable (child (n + 1)).rows →
    HasRankRaw (child (n + 1)).rows α →
    (⨆ m, nestValue m) + (n : O) ≤ α
  | 0, α, v, s, h => by
    rw [Nat.cast_zero, add_zero]
    exact (child_bound 0).trans (le_rank v s h)
  | n + 1, α, v, s, h => by
    obtain ⟨vp, sp, β, hβ, hrp⟩ := child_prev_ranked (n + 1) v s h
    have ih := child_rank_ge_add n vp sp hrp
    rw [Nat.cast_succ, ← add_assoc]
    exact (add_le_add_left ih 1).trans hβ

/-- **`KPRoot` has rank at least `(⨆ m, nestValue m) + ω` and at most `gain 2`.** -/
theorem KPRoot_rank_ge_add_omega :
    ∃ α ≤ BOCutSeries.gain 2, HasRankRaw KPRoot.rows α ∧
      (⨆ m, nestValue m) + ω ≤ α := by
  obtain ⟨_, vK, sK, α, hα, hrK⟩ :=
    desc0_inv desc_KP DeepRequests.Block.blockRoot_ok
      Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  refine ⟨α, hα, hrK, ?_⟩
  have hfin : ∀ n : ℕ, (⨆ m, nestValue m) + (n : O) ≤ α := by
    intro n
    obtain ⟨_, vc, sc, β, hβ, hrc⟩ :=
      desc0_inv (ReflTransGen.single (Step0.lim (n + 1) KP_lim)) KP_ok vK sK hrK
    have hpow : n + 1 ≤ 2 ^ (n + 1) := by
      have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (2 : ℕ) ^ (n + 1) ≠ 0 by positivity)
    have hge : (⨆ m, nestValue m) + (k : O) ≤ β := by
      change Valid (child (2 ^ (n + 1))).rows at vc
      change Stable (child (2 ^ (n + 1))).rows at sc
      change HasRankRaw (child (2 ^ (n + 1))).rows β at hrc
      rw [hk] at vc sc hrc
      exact child_rank_ge_add k vc sc hrc
    have hnk : (n : O) ≤ (k : O) := by
      exact Nat.cast_le.mpr (by omega)
    exact ((add_le_add_right hnk _).trans hge).trans hβ
  have hsup : (⨆ m, nestValue m) + ω = ⨆ n : ℕ, ((⨆ m, nestValue m) + (n : O)) := by
    rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right _).map_iSup]
    exact ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩
  rw [hsup]
  exact Ordinal.iSup_le hfin

/-- **Strict global lower bound**: `⨆ m, nestValue m < BOCutSeries.gain 2`. -/
theorem nest_iSup_lt_gain_two : (⨆ m, nestValue m) < BOCutSeries.gain 2 := by
  obtain ⟨α, hα, _, hge⟩ := KPRoot_rank_ge_add_omega
  exact (lt_add_of_pos_right _ omega0_pos).trans_le (hge.trans hα)

/-- **Strict global lower bound**: `D ω f0 0 < BOCutSeries.gain 2`, improving A-R1046 / A-R1089. -/
theorem Domega_lt_gain_two :
    DepthHierarchy.D ω TransfiniteClosedTypes.f0 0 < BOCutSeries.gain 2 :=
  Domega_le_nest.trans_lt nest_iSup_lt_gain_two

/-- `D ω f0 0 + ω ≤ BOCutSeries.gain 2`. -/
theorem Domega_add_omega_le_gain_two :
    DepthHierarchy.D ω TransfiniteClosedTypes.f0 0 + ω ≤ BOCutSeries.gain 2 := by
  obtain ⟨α, hα, _, hge⟩ := KPRoot_rank_ge_add_omega
  exact (add_le_add_left Domega_le_nest ω).trans (hge.trans hα)

/-! ### 4. Prefix-free retained-copy `Step0` descent to `nest m` (A-R1089 remaining question) -/

/-- `wrap` with `n` retained `Lx`-iterations in frame 0. -/
def retainedWrap (n : ℕ) (b : Body) : Roots :=
  rootI (.unit (iterLx n) (.mark .kf b))

/-- `nest m` inside the active copy head with all `n` earlier `Lx`-iterations retained in frame 0. -/
def retainedNest (n m : ℕ) : Roots :=
  retainedWrap n (.copy .nil (nest m))

/-- Retaining all `n` earlier iterations in frame 0, `child (n + 1)` reduces via `Step0`
(no prefix truncation) to `retainedWrap n (.copy .nil (U 2))`. -/
theorem child_to_retainedU2 (n : ℕ) :
    ReflTransGen Step0 (child (n + 1)) (retainedWrap n (.copy .nil (U 2))) := by
  let p := iterLx n
  let cItems : ZCtx .items := (ZCtx.root.node .nil).node .nil
  let cf : ZCtx .forest := cItems.unit p
  let cb : ZCtx .body := cf.mark .kf
  let cc : ZCtx .items := cb.copy .nil
  have hcc_own : cc.own = some 0 := rfl
  have hd1 : 0 < (cc.unit .nil).fs.length := by
    simp [cc, cb, cf, cItems, ZCtx.unit, ZCtx.mark, ZCtx.copy, ZCtx.node, ZCtx.root]
  have hfs1 : (cc.unit .nil).fs[0]'hd1 = ⟨none, p⟩ := rfl
  have s1 : Step0 (cc.plug P1) (cc.plug (.unit .nil (.req 0 .nil .nil))) := by
    apply (cc.unit .nil).mv
    have h := Term.Move.mark0 (gs := cc.fs) (F := ⟨cc.own, .nil⟩) (own := cc.own) (l := .nil)
    simpa [ZCtx.unit, hcc_own, Gain2KPrimePath.M, Term.X, Term.lift] using h
  have s2 : Step0 (cc.plug (.unit .nil (.req 0 .nil .nil)))
      (cc.plug (.unit .nil (.node .nil p))) :=
    reqLeaf_forest (cc.unit .nil) hd1 hfs1 (iterLx_lift n _ _) .nil
  have r2 : ReflTransGen Step0 (cc.plug (.unit .nil (.node .nil p)))
      (cc.plug (.unit .nil (.node .nil .nil))) :=
    red_node_iter n rfl (cc.unit .nil) .nil
  have s3 : Step0 (cc.plug (.unit .nil (.node .nil .nil))) (cc.plug (U 2)) :=
    cc.lm 1 (Term.Lim.unitLeaf .nil .nil)
  rw [child_eq_iterLx, iterLx_succ]
  exact ((ReflTransGen.single s1).tail s2).trans r2 |>.tail s3

/-- Retaining all `n` earlier iterations in frame 0, `child (n + 1)` reduces via `Step0`
(no prefix truncation) to `retainedNest n m` for every `m : ℕ`. -/
theorem child_to_retainedNest (n m : ℕ) :
    ReflTransGen Step0 (child (n + 1)) (retainedNest n m) := by
  let p := iterLx n
  let cItems : ZCtx .items := (ZCtx.root.node .nil).node .nil
  let cf : ZCtx .forest := cItems.unit p
  let cb : ZCtx .body := cf.mark .kf
  let cc : ZCtx .items := cb.copy .nil
  have hcc_own : cc.own = some 0 := rfl
  have h1 := child_to_retainedU2 n
  have s1 : Step0 (cc.plug (U 2)) (cc.plug (.req 0 (U 1) (U 1))) := by
    apply cc.mv
    have h := Term.Move.unit0 (fs := cc.fs) (own := cc.own) (i := U 1)
    simpa [hcc_own, Gain2DepthWitness.U, Term.rep_succ, Term.X] using h
  have s2 : Step0 (cc.plug (.req 0 (U 1) (U 1))) (cc.plug (.req 0 (U 1) (.req 0 .nil .nil))) := by
    apply (cc.req 0 (U 1)).mv
    exact Term.Move.unit0 (fs := (cc.req 0 (U 1)).fs) (own := (cc.req 0 (U 1)).own) (i := .nil)
  have hd : 0 < (cc.req 0 (U 1)).fs.length := by
    simp [cc, cb, cf, cItems, ZCtx.req, ZCtx.unit, ZCtx.mark, ZCtx.copy, ZCtx.node, ZCtx.root]
  have hfs : (cc.req 0 (U 1)).fs[0]'hd = ⟨none, p⟩ := rfl
  have s3 : Step0 (cc.plug (.req 0 (U 1) (.req 0 .nil .nil)))
      (cc.plug (.req 0 (U 1) (.node .nil p))) :=
    reqLeaf_items (cc.req 0 (U 1)) hd hfs (iterLx_lift n _ _) .nil
  have r3 : ReflTransGen Step0 (cc.plug (.req 0 (U 1) (.node .nil p)))
      (cc.plug (.req 0 (U 1) (.node .nil .nil))) :=
    red_node_iter n rfl (cc.req 0 (U 1)) .nil
  have s4 : Step0 (cc.plug (.req 0 (U 1) (.node .nil .nil))) (cc.plug (nest m)) :=
    cc.lm m (Term.Lim.reqLeaf 0 (U 1) .nil)
  exact (((h1.tail s1).tail s2).tail s3).trans r3 |>.tail s4

/-! ### 5. Exact `evq` formula on `retainedNest n m` and diagnosis of the `evq` barrier -/

theorem evq_iterLx (n : ℕ) : (evq (iterLx n) []).val 0 = (evq Lx []).op^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterLx_succ, Function.iterate_succ_apply']
    change (evq Lx []).op ((evq (iterLx n) []).val 0) = _
    rw [ih]

theorem evq_retainedNest (n m : ℕ) :
    (evq (retainedNest n m) []).val 0 =
      ω ^ ω ^ (H (2 ^ m) Delta (fun _ => 0) kfop ((evq Lx []).op^[n] 0)) := by
  change 0 + ω ^ (0 + ω ^ ((evq (.mark .kf (.copy .nil (nest m))) []).op ((evq (iterLx n) []).val 0))) = _
  rw [zero_add, zero_add, evq_iterLx]
  congr 2
  change (evq (.copy .nil (nest m) : Body) []).act kfop _ = _
  rw [copy_act]
  rfl

/-- `evq` on `retainedNest n m` dominates `nestValue m` for every `n, m : ℕ`. -/
theorem nestValue_le_evq_retainedNest (n m : ℕ) :
    nestValue m ≤ (evq (retainedNest n m) []).val 0 := by
  rw [evq_retainedNest]
  unfold nestValue
  rw [evq_wrap, copy_act]
  have hmono : Monotone (H (2 ^ m) Delta (fun _ => 0) kfop) :=
    (((H_rmap (2 ^ m)).rs Delta (fun _ => 0) rs_Delta monotone_const).2.1 kfop kfop_good).2
  exact opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (hmono zero_le))

/-- Without any prefix truncation, `evq (retainedNest n m)` bounds `rank (child (n + 1))` below. -/
theorem retainedNest_le_rank (n m : ℕ) {α : O}
    (v : Valid (child (n + 1)).rows) (s : Stable (child (n + 1)).rows)
    (h : HasRankRaw (child (n + 1)).rows α) :
    (evq (retainedNest n m) []).val 0 ≤ α := by
  obtain ⟨hok, _, _, β, hβ, hrβ⟩ :=
    desc0_inv (child_to_retainedNest n m) (child_ok (n + 1)) v s h
  exact (evq_le_rank _ hok hrβ).trans hβ

/-- **Diagnosis of the `evq` barrier**: the base argument supplied by `iterLx n` to `H (2^m)`
in `evq_retainedNest` stays strictly below `w < ptOmegaValue < nestValue 2`. -/
theorem retainedNest_base_lt_w (n : ℕ) : (evq (iterLx n) []).val 0 < w := by
  rw [evq_iterLx]
  exact iter_lt n

end LogicUnity.CrossRepo.Gain2KPrimeRetained

#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.red_node_iter
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.red_unit_Lx
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.child_to_succ_prev
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.child_rank_succ_le
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.child_rank_ge_add
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.KPRoot_rank_ge_add_omega
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.nest_iSup_lt_gain_two
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.Domega_lt_gain_two
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.Domega_add_omega_le_gain_two
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.child_to_retainedU2
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.child_to_retainedNest
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.evq_retainedNest
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.nestValue_le_evq_retainedNest
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.retainedNest_le_rank
#print axioms LogicUnity.CrossRepo.Gain2KPrimeRetained.retainedNest_base_lt_w

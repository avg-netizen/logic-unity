import LogicUnity.CrossRepo.RoadCrossRootWqoVboth

/-!
# CROSS-ROOT: the embedding of terms with points, with `ε_0` below the seed

`Tm.ll s t`, `At.hl s a`: like `Tm.le`, `At.has` with one more clause: `ε_0` embeds in the seed.

* `ll_of_le`: it contains `Tm.le`. `ll_refl`, `ll_trans`, **`ll_wqo`**. **`ll_val`**: monotone for the value if the larger term is normal.
* `covL` on `OrdW`: **`covL_rank`**, `covL_refl`, `covL_trans`, **`covL_wqo`**, `covL_equiv`, `covL_of_covW`.
* `covL_onlyP`: it holds for the pair `ε_0`, `C` of `onlyP`, where `covP` holds and `covW` does not. `covL_not_covP`: it does not imply `covP`.
* **`covP_covL_iff`**: `covP` implies `covL` on `OrdP` exactly if this holds for all pairs of attained epsilon numbers. It does: `letter_ok`, `covL_joins` in `WqoZtree`.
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
open RnRespectingForestWQO
namespace Wide
variable {a b p q p' q' : At} {c d e s t u x y : Tm} {i j : ℕ}

mutual
/-- The embedding of terms, with `ε_0` below the seed. -/
def Tm.ll (s : Tm) : Tm → Bool
  | .z => match s with
    | .z => true
    | _ => false
  | .pw e t => (s.cuts.any fun p => Tm.ll p.1 e && Tm.ll p.2 t) || match s with
    | .pw e' t' => Tm.ll e' e && Tm.ll t' t
    | _ => false
  | .at a t => s.cuts.any fun p => At.hl p.1 a && Tm.ll p.2 t
termination_by structural t => t
/-- The term embeds in the epsilon number. -/
def At.hl (s : Tm) : At → Bool
  | .sd => match s with
    | .z => true
    | .at .sd .z => true
    | .at (.ix .z) .z => true
    | _ => false
  | .ix c => Tm.ll s c || match s with
    | .at (.ix c') .z => Tm.ll c' c
    | _ => false
  | .mv i p q c => (At.hl s p || (At.hl s q || Tm.ll s c)) || match s with
    | .at (.ix c') .z => Tm.ll c' c
    | .at (.mv i' p' q' c') .z => (decide (i' ≤ i) && At.hl (.at p' .z) p) && (At.hl (.at q' .z) q && Tm.ll c' c)
    | _ => false
termination_by structural t => t
end

theorem ll_z : Tm.ll s .z = true ↔ s = .z := by cases s <;> simp [Tm.ll]
theorem ll_pw : Tm.ll s (.pw e t) = true ↔ (∃ x y, x.app y = s ∧ Tm.ll x e = true ∧ Tm.ll y t = true) ∨
    ∃ e' t', s = .pw e' t' ∧ Tm.ll e' e = true ∧ Tm.ll t' t = true := by
  have key : (s.cuts.any fun p => Tm.ll p.1 e && Tm.ll p.2 t) = true ↔ ∃ x y, x.app y = s ∧ Tm.ll x e = true ∧ Tm.ll y t = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨x,y⟩,m,h⟩; exact ⟨x,y,Tm.cuts_iff.mp m,Bool.and_eq_true_iff.mp h⟩
    · rintro ⟨x,y,m,h⟩; exact ⟨(x,y),Tm.cuts_iff.mpr m,Bool.and_eq_true_iff.mpr h⟩
  rw [← key]
  cases s <;> simp [Tm.ll]
theorem ll_at : Tm.ll s (.at a t) = true ↔ ∃ x y, x.app y = s ∧ At.hl x a = true ∧ Tm.ll y t = true := by
  rw [Tm.ll,List.any_eq_true]
  constructor
  · rintro ⟨⟨x,y⟩,m,h⟩; exact ⟨x,y,Tm.cuts_iff.mp m,Bool.and_eq_true_iff.mp h⟩
  · rintro ⟨x,y,m,h⟩; exact ⟨(x,y),Tm.cuts_iff.mpr m,Bool.and_eq_true_iff.mpr h⟩
theorem hl_sd : At.hl s .sd = true ↔ s = .z ∨ s = .at .sd .z ∨ s = .at (.ix .z) .z := by
  rcases s with _|_|⟨_|(_|_|_)|_,_|_|_⟩ <;> simp [At.hl]
theorem hl_ix : At.hl s (.ix c) = true ↔ Tm.ll s c = true ∨ ∃ c', s = .at (.ix c') .z ∧ Tm.ll c' c = true := by
  rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [At.hl]
theorem hl_mv : At.hl s (.mv i p q c) = true ↔ At.hl s p = true ∨ At.hl s q = true ∨ Tm.ll s c = true ∨
    (∃ c', s = .at (.ix c') .z ∧ Tm.ll c' c = true) ∨
    ∃ i' p' q' c', s = .at (.mv i' p' q' c') .z ∧ i' ≤ i ∧ At.hl (.at p' .z) p = true ∧ At.hl (.at q' .z) q = true ∧ Tm.ll c' c = true := by
  rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [At.hl,or_assoc,and_assoc]

mutual
/-- It contains `Tm.le`. -/
theorem ll_of_le : ∀ (t : Tm) {s : Tm}, Tm.le s t = true → Tm.ll s t = true
  | .z, _, h => ll_z.mpr (le_z.mp h)
  | .pw e t, _, h => ll_pw.mpr <| (le_pw.mp h).imp (fun ⟨x,y,k,h1,h2⟩ => ⟨x,y,k,ll_of_le e h1,ll_of_le t h2⟩)
      fun ⟨e',t',k,h1,h2⟩ => ⟨e',t',k,ll_of_le e h1,ll_of_le t h2⟩
  | .at a t, _, h => let ⟨x,y,k,h1,h2⟩ := le_at.mp h; ll_at.mpr ⟨x,y,k,hl_of_has a h1,ll_of_le t h2⟩
theorem hl_of_has : ∀ (a : At) {s : Tm}, At.has s a = true → At.hl s a = true
  | .sd, _, h => hl_sd.mpr ((has_sd.mp h).imp_right .inl)
  | .ix c, _, h => hl_ix.mpr <| (has_ix.mp h).imp (ll_of_le c) fun ⟨c',k,h1⟩ => ⟨c',k,ll_of_le c h1⟩
  | .mv _ p q c, _, h => hl_mv.mpr <| (has_mv.mp h).imp (hl_of_has p) <| Or.imp (hl_of_has q) <| Or.imp (ll_of_le c) <|
      Or.imp (fun ⟨c',k,h1⟩ => ⟨c',k,ll_of_le c h1⟩) fun ⟨i',p',q',c',k,hi,hp,hq,hc⟩ => ⟨i',p',q',c',k,hi,hl_of_has p hp,hl_of_has q hq,ll_of_le c hc⟩
end
theorem ll_refl (t : Tm) : Tm.ll t t = true := ll_of_le t (Tm.le_refl t)
theorem ll_atom : Tm.ll s (.at a .z) = true ↔ At.hl s a = true := by
  rw [ll_at]
  constructor
  · rintro ⟨x,y,rfl,h,k⟩
    obtain rfl := ll_z.mp k
    rwa [Tm.app_z]
  · exact fun h => ⟨s,.z,Tm.app_z s,h,ll_z.mpr rfl⟩
/-- **A well-quasi-order on all terms.** -/
theorem ll_wqo : WellQuasiOrdered fun s t : Tm => Tm.ll s t = true := fun f =>
  let ⟨i,j,l,h⟩ := Tm.le_wqo f; ⟨i,j,l,ll_of_le _ h⟩

theorem ll_split : ∀ (t : Tm) {u s : Tm}, Tm.ll s (t.app u) = true → ∃ x y, x.app y = s ∧ Tm.ll x t = true ∧ Tm.ll y u = true
  | .z, u, s, h => ⟨.z,s,rfl,ll_z.mpr rfl,h⟩
  | .pw e t, u, s, h => by
    rw [Tm.app] at h
    rcases ll_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨v,w,rfl,k1,k2⟩ := ll_split t h2
      exact ⟨x.app v,w,Tm.app_assoc _ _ _,ll_pw.mpr (.inl ⟨x,v,rfl,h1,k1⟩),k2⟩
    · obtain ⟨v,w,rfl,k1,k2⟩ := ll_split t h2
      exact ⟨.pw e' v,w,rfl,ll_pw.mpr (.inr ⟨_,_,rfl,h1,k1⟩),k2⟩
  | .at a t, u, s, h => by
    rw [Tm.app] at h
    obtain ⟨x,y,rfl,h1,h2⟩ := ll_at.mp h
    obtain ⟨v,w,rfl,k1,k2⟩ := ll_split t h2
    exact ⟨x.app v,w,Tm.app_assoc _ _ _,ll_at.mpr ⟨x,v,rfl,h1,k1⟩,k2⟩

mutual
theorem ll_trans : ∀ (u : Tm) {s t : Tm}, Tm.ll s t = true → Tm.ll t u = true → Tm.ll s u = true
  | .z, s, t, h, k => by obtain rfl := ll_z.mp k; exact h
  | .pw e u, s, t, h, k => by
    rcases ll_pw.mp k with ⟨t1,t2,rfl,k1,k2⟩|⟨e',t',rfl,k1,k2⟩
    · obtain ⟨x,y,q,h1,h2⟩ := ll_split t1 h
      exact ll_pw.mpr (.inl ⟨x,y,q,ll_trans e h1 k1,ll_trans u h2 k2⟩)
    · rcases ll_pw.mp h with ⟨x,y,q,h1,h2⟩|⟨e'',t'',rfl,h1,h2⟩
      · exact ll_pw.mpr (.inl ⟨x,y,q,ll_trans e h1 k1,ll_trans u h2 k2⟩)
      · exact ll_pw.mpr (.inr ⟨_,_,rfl,ll_trans e h1 k1,ll_trans u h2 k2⟩)
  | .at a u, s, t, h, k => by
    obtain ⟨t1,t2,rfl,k1,k2⟩ := ll_at.mp k
    obtain ⟨x,y,q,h1,h2⟩ := ll_split t1 h
    exact ll_at.mpr ⟨x,y,q,hl_trans a h1 k1,ll_trans u h2 k2⟩
theorem hl_trans : ∀ (a : At) {s t : Tm}, Tm.ll s t = true → At.hl t a = true → At.hl s a = true
  | .sd, s, t, h, k => by
    rcases hl_sd.mp k with rfl|rfl|rfl
    · exact hl_sd.mpr (.inl (ll_z.mp h))
    · exact ll_atom.mp h
    · rcases hl_ix.mp (ll_atom.mp h) with h1|⟨c',rfl,h1⟩
      · exact hl_sd.mpr (.inl (ll_z.mp h1))
      · obtain rfl := ll_z.mp h1
        exact hl_sd.mpr (.inr (.inr rfl))
  | .ix c, s, t, h, k => by
    rcases hl_ix.mp k with k1|⟨c',rfl,k1⟩
    · exact hl_ix.mpr (.inl (ll_trans c h k1))
    · rcases hl_ix.mp (ll_atom.mp h) with h1|⟨c'',rfl,h1⟩
      · exact hl_ix.mpr (.inl (ll_trans c h1 k1))
      · exact hl_ix.mpr (.inr ⟨_,rfl,ll_trans c h1 k1⟩)
  | .mv i p q c, s, t, h, k => by
    rcases hl_mv.mp k with k1|k1|k1|⟨c',rfl,k1⟩|⟨i',p',q',c',rfl,ki,kp,kq,kc⟩
    · exact hl_mv.mpr (.inl (hl_trans p h k1))
    · exact hl_mv.mpr (.inr (.inl (hl_trans q h k1)))
    · exact hl_mv.mpr (.inr (.inr (.inl (ll_trans c h k1))))
    · rcases hl_ix.mp (ll_atom.mp h) with h1|⟨c'',rfl,h1⟩
      · exact hl_mv.mpr (.inr (.inr (.inl (ll_trans c h1 k1))))
      · exact hl_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,ll_trans c h1 k1⟩))))
    · rcases hl_mv.mp (ll_atom.mp h) with h1|h1|h1|⟨c'',rfl,h1⟩|⟨i'',p'',q'',c'',rfl,hi,hp,hq,hc⟩
      · exact hl_mv.mpr (.inl (hl_trans p (ll_atom.mpr h1) kp))
      · exact hl_mv.mpr (.inr (.inl (hl_trans q (ll_atom.mpr h1) kq)))
      · exact hl_mv.mpr (.inr (.inr (.inl (ll_trans c h1 kc))))
      · exact hl_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,ll_trans c h1 kc⟩))))
      · exact hl_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,Nat.le_trans hi ki,hl_trans p (ll_atom.mpr hp) kp,hl_trans q (ll_atom.mpr hq) kq,ll_trans c hc kc⟩))))
end

theorem low_seed : (At.ix .z).val ≤ At.sd.val := kind_false.2.le

mutual
/-- **Monotone for the value**, if the larger term is normal. -/
theorem ll_val : ∀ (t : Tm) {s : Tm}, t.Nf → Tm.ll s t = true → s.val ≤ t.val
  | .z, s, _, h => by obtain rfl := ll_z.mp h; exact _root_.le_rfl
  | .pw e t, s, n, h => by
    rw [Tm.val]
    rcases ll_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · rw [Tm.app_val]
      exact add_le_add ((ll_val e n.1 h1).trans (right_le_opow _ one_lt_omega0)) (ll_val t n.2.1 h2)
    · rw [Tm.val]
      exact add_le_add (opow_le_opow_right omega0_pos (ll_val e n.1 h1)) (ll_val t n.2.1 h2)
  | .at a t, s, n, h => by
    rw [Tm.val]
    obtain ⟨x,y,rfl,h1,h2⟩ := ll_at.mp h
    rw [Tm.app_val]
    exact add_le_add (hl_val a n.1 h1) (ll_val t n.2.1 h2)
theorem hl_val : ∀ (a : At) {s : Tm}, a.Nf → At.hl s a = true → s.val ≤ a.val
  | .sd, s, _, h => by
    rcases hl_sd.mp h with rfl|rfl|rfl
    · rw [Tm.val]; exact zero_le
    · rw [Tm.val,Tm.val,add_zero]
    · rw [Tm.val,Tm.val,add_zero]; exact low_seed
  | .ix c, s, n, h => by
    rcases hl_ix.mp h with h1|⟨c',rfl,h1⟩
    · rw [At.val]; exact (ll_val c n.1 h1).trans epsilon_jump.normal.strictMono.le_apply
    · rw [Tm.val,Tm.val,add_zero,At.val,At.val]
      exact epsilon_jump.normal.strictMono.monotone (ll_val c n.1 h1)
  | .mv i p q c, s, n, h => by
    obtain ⟨np,nq,nc,_,lq,lc⟩ := n
    rw [← At.val] at lq lc
    rcases hl_mv.mp h with h1|h1|h1|⟨c',rfl,h1⟩|⟨i',p',q',c',rfl,hi,hp,hq,hc⟩
    · exact (hl_val p np h1).trans (At.mv_gt i p q c).le
    · exact (hl_val q nq h1).trans lq.le
    · exact (ll_val c nc h1).trans lc.le
    · rw [Tm.val,Tm.val,add_zero,At.ix_fix,← At.mv_fix i p q c]
      exact epsilon_jump.normal.strictMono.monotone ((ll_val c nc h1).trans lc.le)
    · have kp := hl_val p np hp
      have kq := hl_val q nq hq
      rw [Tm.val,Tm.val,add_zero] at kp kq ⊢
      exact mv_mono hi kp kq (ll_val c nc hc) lq lc
end


/-! ## On `OrdW` -/

variable {P Q R P' Q' : Pat} {v w : O}
/-- The embedding of the terms of the ranks. -/
def covL (P Q : Pat) (p : OrdW P) (q : OrdW Q) : Bool := Tm.ll (back (termW P p)) (back (termW Q q))
theorem covL_of_covW {p : OrdW P} {q : OrdW Q} (h : covW P Q p q = true) : covL P Q p q = true := ll_of_le _ h
theorem covL_refl (p : OrdW P) : covL P P p p = true := ll_refl _
theorem covL_trans {p : OrdW P} {q : OrdW Q} {r : OrdW R} (h : covL P Q p q = true) (k : covL Q R q r = true) : covL P R p r = true := ll_trans _ h k
theorem covL_wqo (f : ℕ → Pat) (h : ∀ n, OrdW (f n)) : ∃ i j, i < j ∧ covL (f i) (f j) (h i) (h j) = true :=
  let ⟨i,j,l,k⟩ := covW_wqo f h; ⟨i,j,l,covL_of_covW k⟩
theorem covL_rank {p : OrdW P} {q : OrdW Q} (h : covL P Q p q = true) (hx : HasRankRaw P v) (hy : HasRankRaw Q w) : v ≤ w := by
  obtain ⟨_,b⟩ := back_spec (termW_spec p).nf
  obtain ⟨c,d⟩ := back_spec (termW_spec q).nf
  rw [hasRankRaw_unique hx (termW_spec p).rank,hasRankRaw_unique hy (termW_spec q).rank,← b,← d]
  exact ll_val _ c h
theorem covL_equiv (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P v) (hy : HasRankRaw Q w) : (covL P Q p q = true ∧ covL Q P q p = true) ↔ v = w := by
  refine ⟨fun h => le_antisymm (covL_rank h.1 hx hy) (covL_rank h.2 hy hx),?_⟩
  rintro rfl
  rw [covL,covL,termW_same p q hx hy]
  exact ⟨ll_refl _,ll_refl _⟩
end Wide

/-- The pair of `onlyP`: `covL` and `covP` hold, `covW` does not. -/
theorem covL_onlyP : ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw P (ε_ 0) ∧ HasRankRaw Q coreBound ∧ covP P Q p q = true ∧
    Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = false ∧ Wide.covL P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true := by
  obtain ⟨P,Q,p,q,rp,rq,h,k⟩ := onlyP
  refine ⟨P,Q,p,q,rp,rq,h,k,?_⟩
  rw [Wide.covL,Wide.point_term Wide.ix0_nf _ (by rw [Wide.At.val,Wide.Tm.val]; exact rp),Wide.point_term Wide.sd_nf _ (by rw [Wide.At.val]; exact rq)]
  decide +kernel
/-- `covL` does not imply `covP`: the ranks 1 and `ε_1` of `onlyW`. -/
theorem covL_not_covP : ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw P 1 ∧ HasRankRaw Q (ε_ 1) ∧
    Wide.covL P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true ∧ covP P Q p q = false :=
  let ⟨P,Q,p,q,rp,rq,h,k⟩ := onlyW
  ⟨P,Q,p,q,rp,rq,Wide.covL_of_covW h,k⟩

/-! ## Only the letters matter -/

/-- For two epsilon numbers: the embedding of the trees implies the new embedding. -/
def LetterOk (D E : Ix) : Prop := ixLe D E = true → Wide.At.hl (.at (Wide.ofD D.d) .z) (Wide.ofD E.d) = true
theorem ofT_app : ∀ s t : Te Ix, Wide.ofT (Te.app s t) = (Wide.ofT s).app (Wide.ofT t)
  | .z, _ => rfl
  | .pw e s, t => congrArg (Wide.Tm.pw (Wide.ofT e)) (ofT_app s t)
  | .ep D s, t => congrArg (Wide.Tm.at (Wide.ofD D.d)) (ofT_app s t)
theorem emb_ofT {K : Ix → Prop} (H : ∀ D E, K D → K E → LetterOk D E) : ∀ (t : Te Ix) {s : Te Ix}, Te.All K s → Te.All K t → tzLe s t = true →
    Wide.Tm.ll (Wide.ofT s) (Wide.ofT t) = true
  | .z, _, _, _, h => by obtain rfl := Te.emb_z.mp h; exact Wide.ll_z.mpr rfl
  | .pw e t, s, a, b, h => by
    rcases Te.emb_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨k1,k2⟩ := Te.all_app.mp a
      exact Wide.ll_pw.mpr (.inl ⟨_,_,(ofT_app x y).symm,emb_ofT H e k1 b.1 h1,emb_ofT H t k2 b.2 h2⟩)
    · exact Wide.ll_pw.mpr (.inr ⟨_,_,rfl,emb_ofT H e a.1 b.1 h1,emb_ofT H t a.2 b.2 h2⟩)
  | .ep E t, s, a, b, h => by
    rcases Te.emb_ep.mp h with h|⟨D,t',rfl,h1,h2⟩
    · exact Wide.ll_at.mpr ⟨.z,_,rfl,Wide.hl_of_has _ (Wide.z_has _),emb_ofT H t a b.2 h⟩
    · exact Wide.ll_at.mpr ⟨.at (Wide.ofD D.d) .z,_,rfl,H D E a.1 b.1 h1,emb_ofT H t a.2 b.2 h2⟩
theorem back_termW {P : Pat} (p : OrdP P) : Wide.back (Wide.termW P (Wide.ordP_ordW p)) = Wide.ofT (termP P p) := by
  have sp := termP_spec p
  obtain ⟨n,v⟩ := Wide.ofT_spec sp.nf
  have e := Wide.toW_spec _ n
  rw [Wide.termW_eq _ e.1 (by rw [e.2,v]; exact sp.rank),Wide.back_toW]
/-- **`covP` implies `covL` on `OrdP` exactly if it does so for all pairs of attained epsilon numbers.** The right side is proved in `WqoZtree` (`letter_ok`). -/
theorem covP_covL_iff : (∀ P Q : Pat, ∀ (p : OrdP P) (q : OrdP Q), covP P Q p q = true → Wide.covL P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true) ↔
    ∀ D E : Ix, Att D.d → Att E.d → LetterOk D E := by
  constructor
  · intro H D E a b h
    obtain ⟨p,_,tp⟩ := letter_in a
    obtain ⟨q,_,tq⟩ := letter_in b
    have := H _ _ p q (by rw [covP,tp,tq,tzLe,Te.emb_atom]; exact h)
    rw [Wide.covL,back_termW p,back_termW q,tp,tq] at this
    exact Wide.ll_atom.mp this
  · intro H P Q p q h
    rw [Wide.covL,back_termW p,back_termW q]
    exact emb_ofT (K:=fun D => Att D.d) H _ (allAtt_iff.mp (termP_all p)) (allAtt_iff.mp (termP_all q)) h
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.ll_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.ll_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.ll_val
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covL_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covL_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covL_equiv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covL_onlyP
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covL_not_covP
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_covL_iff

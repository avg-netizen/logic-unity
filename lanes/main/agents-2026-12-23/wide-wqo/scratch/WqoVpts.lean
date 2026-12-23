import LogicUnity.CrossRepo.RoadCrossRootWqoVemb
import LogicUnity.CrossRepo.RoadCrossRootWqoXar

/-!
# CROSS-ROOT: an embedding of the terms with points

`Tm.le s t`, `At.has s a`: the term `s` embeds in the term `t`, in the epsilon number `a`. Sums are split as in `Te.emb`. A term may go down into the index of `ε_c` and into the
position, the coefficient and the number of a point. Letters match as follows: the seed with the seed; `ε_c'` with `ε_c` and with a point of number `c`, if `c'` embeds in `c`;
a point with a point if the stage grows and position, coefficient and number embed.

* `Tm.le_refl`, `Tm.le_trans`, **`Tm.le_wqo`** (Kruskal).
* `mv_mono`: a point grows with all four parameters, if coefficient and number of the larger one are below it.
* **`Tm.le_val`**: monotone for the value if the larger term is normal.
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

/-! ## The relation -/

def Tm.app : Tm → Tm → Tm
  | .z, u => u
  | .pw e t, u => .pw e (t.app u)
  | .at a t, u => .at a (t.app u)
def Tm.cuts : Tm → List (Tm × Tm)
  | .z => [(.z,.z)]
  | .pw e t => (.z,.pw e t) :: t.cuts.map fun p => (.pw e p.1,p.2)
  | .at a t => (.z,.at a t) :: t.cuts.map fun p => (.at a p.1,p.2)

theorem Tm.app_z : ∀ t : Tm, t.app .z = t
  | .z => rfl
  | .pw e t => by rw [app,app_z t]
  | .at a t => by rw [app,app_z t]
theorem Tm.app_assoc : ∀ s t u : Tm, (s.app t).app u = s.app (t.app u)
  | .z, _, _ => rfl
  | .pw e s, t, u => by rw [app,app,app,app_assoc s]
  | .at a s, t, u => by rw [app,app,app,app_assoc s]
theorem Tm.app_val : ∀ s t : Tm, (s.app t).val = s.val+t.val
  | .z, t => by rw [app,Tm.val,zero_add]
  | .pw e s, t => by rw [app,Tm.val,Tm.val,app_val s t,add_assoc]
  | .at a s, t => by rw [app,Tm.val,Tm.val,app_val s t,add_assoc]
theorem Tm.cuts_iff : ∀ {s x y : Tm}, (x,y) ∈ s.cuts ↔ x.app y = s
  | .z, x, y => by cases x <;> simp [cuts,app]
  | .pw e t, x, y => by
    cases x with
    | z => simp [cuts,app]
    | pw e' x' => simp [cuts,app,cuts_iff (s:=t),eq_comm,and_comm]
    | «at» a x' => simp [cuts,app]
  | .at a t, x, y => by
    cases x with
    | z => simp [cuts,app]
    | pw e' x' => simp [cuts,app]
    | «at» a' x' => simp [cuts,app,cuts_iff (s:=t),eq_comm,and_comm]

mutual
/-- **The embedding of terms.** -/
def Tm.le (s : Tm) : Tm → Bool
  | .z => match s with
    | .z => true
    | _ => false
  | .pw e t => (s.cuts.any fun p => Tm.le p.1 e && Tm.le p.2 t) || match s with
    | .pw e' t' => Tm.le e' e && Tm.le t' t
    | _ => false
  | .at a t => s.cuts.any fun p => At.has p.1 a && Tm.le p.2 t
termination_by structural t => t
/-- The term embeds in the epsilon number. -/
def At.has (s : Tm) : At → Bool
  | .sd => match s with
    | .z => true
    | .at .sd .z => true
    | _ => false
  | .ix c => Tm.le s c || match s with
    | .at (.ix c') .z => Tm.le c' c
    | _ => false
  | .mv i p q c => (At.has s p || (At.has s q || Tm.le s c)) || match s with
    | .at (.ix c') .z => Tm.le c' c
    | .at (.mv i' p' q' c') .z => (decide (i' ≤ i) && At.has (.at p' .z) p) && (At.has (.at q' .z) q && Tm.le c' c)
    | _ => false
termination_by structural t => t
end
/-- The embedding of epsilon numbers. -/
def At.le (a b : At) : Bool := At.has (.at a .z) b

theorem le_z : Tm.le s .z = true ↔ s = .z := by cases s <;> simp [Tm.le]
theorem le_pw : Tm.le s (.pw e t) = true ↔ (∃ x y, x.app y = s ∧ Tm.le x e = true ∧ Tm.le y t = true) ∨
    ∃ e' t', s = .pw e' t' ∧ Tm.le e' e = true ∧ Tm.le t' t = true := by
  have key : (s.cuts.any fun p => Tm.le p.1 e && Tm.le p.2 t) = true ↔ ∃ x y, x.app y = s ∧ Tm.le x e = true ∧ Tm.le y t = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨x,y⟩,m,h⟩; exact ⟨x,y,Tm.cuts_iff.mp m,Bool.and_eq_true_iff.mp h⟩
    · rintro ⟨x,y,m,h⟩; exact ⟨(x,y),Tm.cuts_iff.mpr m,Bool.and_eq_true_iff.mpr h⟩
  rw [← key]
  cases s <;> simp [Tm.le]
theorem le_at : Tm.le s (.at a t) = true ↔ ∃ x y, x.app y = s ∧ At.has x a = true ∧ Tm.le y t = true := by
  rw [Tm.le,List.any_eq_true]
  constructor
  · rintro ⟨⟨x,y⟩,m,h⟩; exact ⟨x,y,Tm.cuts_iff.mp m,Bool.and_eq_true_iff.mp h⟩
  · rintro ⟨x,y,m,h⟩; exact ⟨(x,y),Tm.cuts_iff.mpr m,Bool.and_eq_true_iff.mpr h⟩
theorem has_sd : At.has s .sd = true ↔ s = .z ∨ s = .at .sd .z := by
  rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [At.has]
theorem has_ix : At.has s (.ix c) = true ↔ Tm.le s c = true ∨ ∃ c', s = .at (.ix c') .z ∧ Tm.le c' c = true := by
  rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [At.has]
theorem has_mv : At.has s (.mv i p q c) = true ↔ At.has s p = true ∨ At.has s q = true ∨ Tm.le s c = true ∨
    (∃ c', s = .at (.ix c') .z ∧ Tm.le c' c = true) ∨
    ∃ i' p' q' c', s = .at (.mv i' p' q' c') .z ∧ i' ≤ i ∧ At.has (.at p' .z) p = true ∧ At.has (.at q' .z) q = true ∧ Tm.le c' c = true := by
  rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [At.has,or_assoc,and_assoc]

mutual
theorem z_le : ∀ t : Tm, Tm.le .z t = true
  | .z => le_z.mpr rfl
  | .pw e t => le_pw.mpr (.inl ⟨.z,.z,rfl,z_le e,z_le t⟩)
  | .at a t => le_at.mpr ⟨.z,.z,rfl,z_has a,z_le t⟩
theorem z_has : ∀ a : At, At.has .z a = true
  | .sd => has_sd.mpr (.inl rfl)
  | .ix c => has_ix.mpr (.inl (z_le c))
  | .mv _ _ _ c => has_mv.mpr (.inr (.inr (.inl (z_le c))))
end
theorem le_atom : Tm.le s (.at a .z) = true ↔ At.has s a = true := by
  rw [le_at]
  constructor
  · rintro ⟨x,y,rfl,h,k⟩
    obtain rfl := le_z.mp k
    rwa [Tm.app_z]
  · exact fun h => ⟨s,.z,Tm.app_z s,h,le_z.mpr rfl⟩

mutual
theorem Tm.le_refl : ∀ t : Tm, Tm.le t t = true
  | .z => le_z.mpr rfl
  | .pw e t => le_pw.mpr (.inr ⟨e,t,rfl,Tm.le_refl e,Tm.le_refl t⟩)
  | .at a t => le_at.mpr ⟨.at a .z,t,rfl,At.le_refl a,Tm.le_refl t⟩
theorem At.le_refl : ∀ a : At, At.has (.at a .z) a = true
  | .sd => has_sd.mpr (.inr rfl)
  | .ix c => has_ix.mpr (.inr ⟨c,rfl,Tm.le_refl c⟩)
  | .mv i p q c => has_mv.mpr (.inr (.inr (.inr (.inr ⟨i,p,q,c,rfl,Nat.le_refl i,At.le_refl p,At.le_refl q,Tm.le_refl c⟩))))
end

theorem Tm.le_split : ∀ (t : Tm) {u s : Tm}, Tm.le s (t.app u) = true → ∃ x y, x.app y = s ∧ Tm.le x t = true ∧ Tm.le y u = true
  | .z, u, s, h => ⟨.z,s,rfl,le_z.mpr rfl,h⟩
  | .pw e t, u, s, h => by
    rw [app] at h
    rcases le_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨v,w,rfl,k1,k2⟩ := le_split t h2
      exact ⟨x.app v,w,app_assoc _ _ _,le_pw.mpr (.inl ⟨x,v,rfl,h1,k1⟩),k2⟩
    · obtain ⟨v,w,rfl,k1,k2⟩ := le_split t h2
      exact ⟨.pw e' v,w,rfl,le_pw.mpr (.inr ⟨_,_,rfl,h1,k1⟩),k2⟩
  | .at a t, u, s, h => by
    rw [app] at h
    obtain ⟨x,y,rfl,h1,h2⟩ := le_at.mp h
    obtain ⟨v,w,rfl,k1,k2⟩ := le_split t h2
    exact ⟨x.app v,w,app_assoc _ _ _,le_at.mpr ⟨x,v,rfl,h1,k1⟩,k2⟩

mutual
theorem Tm.le_trans : ∀ (u : Tm) {s t : Tm}, Tm.le s t = true → Tm.le t u = true → Tm.le s u = true
  | .z, s, t, h, k => by obtain rfl := le_z.mp k; exact h
  | .pw e u, s, t, h, k => by
    rcases le_pw.mp k with ⟨t1,t2,rfl,k1,k2⟩|⟨e',t',rfl,k1,k2⟩
    · obtain ⟨x,y,q,h1,h2⟩ := Tm.le_split t1 h
      exact le_pw.mpr (.inl ⟨x,y,q,Tm.le_trans e h1 k1,Tm.le_trans u h2 k2⟩)
    · rcases le_pw.mp h with ⟨x,y,q,h1,h2⟩|⟨e'',t'',rfl,h1,h2⟩
      · exact le_pw.mpr (.inl ⟨x,y,q,Tm.le_trans e h1 k1,Tm.le_trans u h2 k2⟩)
      · exact le_pw.mpr (.inr ⟨_,_,rfl,Tm.le_trans e h1 k1,Tm.le_trans u h2 k2⟩)
  | .at a u, s, t, h, k => by
    obtain ⟨t1,t2,rfl,k1,k2⟩ := le_at.mp k
    obtain ⟨x,y,q,h1,h2⟩ := Tm.le_split t1 h
    exact le_at.mpr ⟨x,y,q,At.has_trans a h1 k1,Tm.le_trans u h2 k2⟩
theorem At.has_trans : ∀ (a : At) {s t : Tm}, Tm.le s t = true → At.has t a = true → At.has s a = true
  | .sd, s, t, h, k => by
    rcases has_sd.mp k with rfl|rfl
    · exact has_sd.mpr (.inl (le_z.mp h))
    · exact le_atom.mp h
  | .ix c, s, t, h, k => by
    rcases has_ix.mp k with k1|⟨c',rfl,k1⟩
    · exact has_ix.mpr (.inl (Tm.le_trans c h k1))
    · rcases has_ix.mp (le_atom.mp h) with h1|⟨c'',rfl,h1⟩
      · exact has_ix.mpr (.inl (Tm.le_trans c h1 k1))
      · exact has_ix.mpr (.inr ⟨_,rfl,Tm.le_trans c h1 k1⟩)
  | .mv i p q c, s, t, h, k => by
    rcases has_mv.mp k with k1|k1|k1|⟨c',rfl,k1⟩|⟨i',p',q',c',rfl,ki,kp,kq,kc⟩
    · exact has_mv.mpr (.inl (At.has_trans p h k1))
    · exact has_mv.mpr (.inr (.inl (At.has_trans q h k1)))
    · exact has_mv.mpr (.inr (.inr (.inl (Tm.le_trans c h k1))))
    · rcases has_ix.mp (le_atom.mp h) with h1|⟨c'',rfl,h1⟩
      · exact has_mv.mpr (.inr (.inr (.inl (Tm.le_trans c h1 k1))))
      · exact has_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,Tm.le_trans c h1 k1⟩))))
    · rcases has_mv.mp (le_atom.mp h) with h1|h1|h1|⟨c'',rfl,h1⟩|⟨i'',p'',q'',c'',rfl,hi,hp,hq,hc⟩
      · exact has_mv.mpr (.inl (At.has_trans p (le_atom.mpr h1) kp))
      · exact has_mv.mpr (.inr (.inl (At.has_trans q (le_atom.mpr h1) kq)))
      · exact has_mv.mpr (.inr (.inr (.inl (Tm.le_trans c h1 kc))))
      · exact has_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,Tm.le_trans c h1 kc⟩))))
      · exact has_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,Nat.le_trans hi ki,At.has_trans p (le_atom.mpr hp) kp,At.has_trans q (le_atom.mpr hq) kq,Tm.le_trans c hc kc⟩))))
end

/-! ## Values -/

/-- **A point grows with all its parameters.** -/
theorem mv_mono (hi : i ≤ j) (hp : p.val ≤ p'.val) (hq : q.val ≤ q'.val) (hc : c.val ≤ d.val) (lq : q'.val < (At.mv j p' q' d).val)
    (lc : d.val < (At.mv j p' q' d).val) : (At.mv i p q c).val ≤ (At.mv j p' q' d).val := by
  have ji := support epsilon_jump i
  have pu : p.val < (At.mv j p' q' d).val := hp.trans_lt (At.mv_gt j p' q' d)
  have go : Diag p.val (stage εF i) (At.mv j p' q' d).val = (At.mv j p' q' d).val → (At.mv i p q c).val ≤ (At.mv j p' q' d).val := fun fx => by
    have w := ((sectionAfter_cmp_of_diag ji.normal ji.eps pu fx (b:=q.val) (c:=c.val)).2.2 (hq.trans_lt lq)).1 (hc.trans_lt lc)
    rw [← At.val] at w
    exact w.le
  rcases hi.lt_or_eq with hi|rfl
  · exact go (dia_stage hi p' q' d pu)
  · rcases hp.lt_or_eq with hp|hp
    · exact go (dia_pos p' q' d hp)
    · have m := (section_normal ji.normal ji.eps p.val q.val).strictMono
      rcases hq.lt_or_eq with hq|hq
      · have w := m (hc.trans_lt lc)
        rw [coef_fix d hp hq,← At.val] at w
        exact w.le
      · rw [At.val,At.val,← hp,← hq]
        exact m.monotone hc

mutual
/-- **Monotone for the value**, if the larger term is normal. -/
theorem Tm.le_val : ∀ (t : Tm) {s : Tm}, t.Nf → Tm.le s t = true → s.val ≤ t.val
  | .z, s, _, h => by obtain rfl := le_z.mp h; exact _root_.le_rfl
  | .pw e t, s, n, h => by
    rw [Tm.val]
    rcases le_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · rw [Tm.app_val]
      exact add_le_add ((Tm.le_val e n.1 h1).trans (right_le_opow _ one_lt_omega0)) (Tm.le_val t n.2.1 h2)
    · rw [Tm.val]
      exact add_le_add (opow_le_opow_right omega0_pos (Tm.le_val e n.1 h1)) (Tm.le_val t n.2.1 h2)
  | .at a t, s, n, h => by
    rw [Tm.val]
    obtain ⟨x,y,rfl,h1,h2⟩ := le_at.mp h
    rw [Tm.app_val]
    exact add_le_add (At.has_val a n.1 h1) (Tm.le_val t n.2.1 h2)
theorem At.has_val : ∀ (a : At) {s : Tm}, a.Nf → At.has s a = true → s.val ≤ a.val
  | .sd, s, _, h => by
    rcases has_sd.mp h with rfl|rfl
    · rw [Tm.val]; exact zero_le
    · rw [Tm.val,Tm.val,add_zero]
  | .ix c, s, n, h => by
    rcases has_ix.mp h with h1|⟨c',rfl,h1⟩
    · rw [At.val]; exact (Tm.le_val c n.1 h1).trans epsilon_jump.normal.strictMono.le_apply
    · rw [Tm.val,Tm.val,add_zero,At.val,At.val]
      exact epsilon_jump.normal.strictMono.monotone (Tm.le_val c n.1 h1)
  | .mv i p q c, s, n, h => by
    obtain ⟨np,nq,nc,_,lq,lc⟩ := n
    rw [← At.val] at lq lc
    rcases has_mv.mp h with h1|h1|h1|⟨c',rfl,h1⟩|⟨i',p',q',c',rfl,hi,hp,hq,hc⟩
    · exact (At.has_val p np h1).trans (At.mv_gt i p q c).le
    · exact (At.has_val q nq h1).trans lq.le
    · exact (Tm.le_val c nc h1).trans lc.le
    · rw [Tm.val,Tm.val,add_zero,At.ix_fix,← At.mv_fix i p q c]
      exact epsilon_jump.normal.strictMono.monotone ((Tm.le_val c nc h1).trans lc.le)
    · have kp := At.has_val p np hp
      have kq := At.has_val q nq hq
      rw [Tm.val,Tm.val,add_zero] at kp kq ⊢
      exact mv_mono hi kp kq (Tm.le_val c nc hc) lq lc
end

/-! ## Kruskal -/

abbrev PQ := Fin 6 × ℕ
def PR' (a b : PQ) : Prop := a.1 = b.1 ∧ a.2 ≤ b.2
theorem pr_wqo : WellQuasiOrdered PR' := by
  haveI : IsPreorder (Fin 6) Eq := { refl := Eq.refl, trans := fun _ _ _ => Eq.trans }
  exact (Finite.wellQuasiOrdered (@Eq (Fin 6))).prod (wellQuasiOrdered_le (α:=ℕ))
abbrev PT := GTree 1 PQ
abbrev PE : PT → PT → Prop := GEmb PR'
mutual
def encTm : Tm → PT
  | .z => .leaf (0,0)
  | .pw e t => .node 0 [.leaf (1,0),.leaf (0,0),encTm e,encTm t]
  | .at a t => .node 0 [.leaf (2,0),.leaf (0,0),encAt a,encTm t]
def encAt : At → PT
  | .sd => .leaf (3,0)
  | .ix c => .node 0 [.leaf (4,0),.leaf (0,0),.leaf (0,0),encTm c]
  | .mv i p q c => .node 0 [.leaf (5,i),encAt p,encAt q,encTm c]
end
theorem subl4 {α : Type} {r : α → α → Prop} {a b c d a' b' c' d' : α} (h : List.SublistForall₂ r [a,b,c,d] [a',b',c',d']) : r a a' ∧ r b b' ∧ r c c' ∧ r d d' := by
  cases h with
  | cons h k => exact ⟨h,subl3 k⟩
  | cons_right h =>
    exfalso
    obtain ⟨l,h1,h2⟩ := List.sublistForall₂_iff.mp h
    have := h1.length_eq
    have := h2.length_le
    simp at *
    omega

/-- The tree `g` stands for the term `x`. -/
def Stands (g : PT) (x : Tm) : Prop := g = encTm x ∨ ∃ a, g = encAt a ∧ x = .at a .z

theorem rep_leaf {g : PT} {k : Fin 6} {n : ℕ} (r : Stands g x) (h : PE g (.leaf (k,n))) : (x = .z ∧ k = 0) ∨ (x = .at .sd .z ∧ k = 3) := by
  obtain ⟨⟨k',n'⟩,rfl,h1⟩ := leaf_inv h
  obtain rfl : k' = k := h1.1
  rcases r with e|⟨a,e,rfl⟩
  · cases x with
    | z => rw [encTm] at e; exact .inl ⟨rfl,(Prod.mk.inj (GTree.leaf.inj e)).1⟩
    | pw _ _ => rw [encTm] at e; cases e
    | «at» _ _ => rw [encTm] at e; cases e
  · cases a with
    | sd => rw [encAt] at e; exact .inr ⟨rfl,(Prod.mk.inj (GTree.leaf.inj e)).1⟩
    | ix _ => rw [encAt] at e; cases e
    | mv _ _ _ _ => rw [encAt] at e; cases e
theorem rep_z {g : PT} (r : Stands g x) (h : PE g (.leaf (0,0))) : x = .z := by
  rcases rep_leaf r h with ⟨e,_⟩|⟨_,e⟩
  · exact e
  · exact absurd e (by decide)
theorem tag_ne {k k' : Fin 6} {n n' : ℕ} (h : PE (.leaf (k,n)) (.leaf (k',n'))) : k = k' ∧ n ≤ n' := by
  obtain ⟨q,e,h⟩ := leaf_inv h
  obtain rfl := GTree.leaf.inj e
  exact h
/-- A node that stands for a term, by its mark. -/
theorem rep_node {g : PT} {ds : List PT} (r : Stands g x) (e : g = .node 0 ds) : (∃ e t, x = .pw e t ∧ ds = [.leaf (1,0),.leaf (0,0),encTm e,encTm t]) ∨
    (∃ a t, x = .at a t ∧ ds = [.leaf (2,0),.leaf (0,0),encAt a,encTm t]) ∨ (∃ c, x = .at (.ix c) .z ∧ ds = [.leaf (4,0),.leaf (0,0),.leaf (0,0),encTm c]) ∨
    ∃ i p q c, x = .at (.mv i p q c) .z ∧ ds = [.leaf (5,i),encAt p,encAt q,encTm c] := by
  subst e
  rcases r with e|⟨a,e,rfl⟩
  · cases x with
    | z => rw [encTm] at e; cases e
    | pw e' t => rw [encTm] at e; exact .inl ⟨_,_,rfl,(GTree.node.inj e).2⟩
    | «at» a t => rw [encTm] at e; exact .inr (.inl ⟨_,_,rfl,(GTree.node.inj e).2⟩)
  · cases a with
    | sd => rw [encAt] at e; cases e
    | ix c => rw [encAt] at e; exact .inr (.inr (.inl ⟨_,rfl,(GTree.node.inj e).2⟩))
    | mv i p q c => rw [encAt] at e; exact .inr (.inr (.inr ⟨_,_,_,_,rfl,(GTree.node.inj e).2⟩))

mutual
theorem Tm.le_of : ∀ (t : Tm) {x : Tm} {g : PT}, Stands g x → PE g (encTm t) → Tm.le x t = true
  | .z, x, g, r, h => by rw [encTm] at h; obtain rfl := rep_z r h; exact le_z.mpr rfl
  | .pw e t, x, g, r, h => by
    rw [encTm] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,q,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · rcases rep_leaf r h with ⟨_,e⟩|⟨_,e⟩ <;> exact absurd e (by decide)
      · obtain rfl := rep_z r h; exact z_le _
      · exact le_pw.mpr (.inl ⟨x,.z,Tm.app_z x,Tm.le_of e r h,z_le t⟩)
      · exact le_pw.mpr (.inl ⟨.z,x,rfl,z_le e,Tm.le_of t r h⟩)
    · rcases rep_node r q with ⟨e',t',rfl,rfl⟩|⟨a,t',rfl,rfl⟩|⟨c,rfl,rfl⟩|⟨i,p,q,c,rfl,rfl⟩ <;> obtain ⟨h1,h2,h3,h4⟩ := subl4 h
      · exact le_pw.mpr (.inr ⟨_,_,rfl,Tm.le_of e (.inl rfl) h3,Tm.le_of t (.inl rfl) h4⟩)
      all_goals exact absurd (tag_ne h1).1 (by decide)
  | .at b t, x, g, r, h => by
    rw [encTm] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,q,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · rcases rep_leaf r h with ⟨_,e⟩|⟨_,e⟩ <;> exact absurd e (by decide)
      · obtain rfl := rep_z r h; exact z_le _
      · exact le_at.mpr ⟨x,.z,Tm.app_z x,At.has_of b r h,z_le t⟩
      · exact le_at.mpr ⟨.z,x,rfl,z_has b,Tm.le_of t r h⟩
    · rcases rep_node r q with ⟨e',t',rfl,rfl⟩|⟨a,t',rfl,rfl⟩|⟨c,rfl,rfl⟩|⟨i,p,q,c,rfl,rfl⟩ <;> obtain ⟨h1,h2,h3,h4⟩ := subl4 h
      · exact absurd (tag_ne h1).1 (by decide)
      · exact le_at.mpr ⟨.at a .z,t',rfl,At.has_of b (.inr ⟨_,rfl,rfl⟩) h3,Tm.le_of t (.inl rfl) h4⟩
      all_goals exact absurd (tag_ne h1).1 (by decide)
theorem At.has_of : ∀ (b : At) {x : Tm} {g : PT}, Stands g x → PE g (encAt b) → At.has x b = true
  | .sd, x, g, r, h => by
    rw [encAt] at h
    rcases rep_leaf r h with ⟨rfl,_⟩|⟨rfl,_⟩
    exacts [has_sd.mpr (.inl rfl),has_sd.mpr (.inr rfl)]
  | .ix d, x, g, r, h => by
    rw [encAt] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,q,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · rcases rep_leaf r h with ⟨_,e⟩|⟨_,e⟩ <;> exact absurd e (by decide)
      · obtain rfl := rep_z r h; exact z_has _
      · obtain rfl := rep_z r h; exact z_has _
      · exact has_ix.mpr (.inl (Tm.le_of d r h))
    · rcases rep_node r q with ⟨e',t',rfl,rfl⟩|⟨a,t',rfl,rfl⟩|⟨c,rfl,rfl⟩|⟨i,p,q,c,rfl,rfl⟩ <;> obtain ⟨h1,h2,h3,h4⟩ := subl4 h
      · exact absurd (tag_ne h1).1 (by decide)
      · exact absurd (tag_ne h1).1 (by decide)
      · exact has_ix.mpr (.inr ⟨_,rfl,Tm.le_of d (.inl rfl) h4⟩)
      · exact absurd (tag_ne h1).1 (by decide)
  | .mv j p' q' d, x, g, r, h => by
    rw [encAt] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,q,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · rcases rep_leaf r h with ⟨_,e⟩|⟨_,e⟩ <;> exact absurd e (by decide)
      · exact has_mv.mpr (.inl (At.has_of p' r h))
      · exact has_mv.mpr (.inr (.inl (At.has_of q' r h)))
      · exact has_mv.mpr (.inr (.inr (.inl (Tm.le_of d r h))))
    · rcases rep_node r q with ⟨e',t',rfl,rfl⟩|⟨a,t',rfl,rfl⟩|⟨c,rfl,rfl⟩|⟨i,p,q,c,rfl,rfl⟩ <;> obtain ⟨h1,h2,h3,h4⟩ := subl4 h
      · exact absurd (tag_ne h1).1 (by decide)
      · exact absurd (tag_ne h1).1 (by decide)
      · exact absurd (tag_ne h1).1 (by decide)
      · exact has_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,(tag_ne h1).2,At.has_of p' (.inr ⟨_,rfl,rfl⟩) h2,At.has_of q' (.inr ⟨_,rfl,rfl⟩) h3,Tm.le_of d (.inl rfl) h4⟩))))
end

theorem pe_wqo : WellQuasiOrdered PE := gTree_wqo 1 pr_wqo (fun _ => ⟨rfl,_root_.le_rfl⟩) fun _ _ _ h k => ⟨h.1.trans k.1,h.2.trans k.2⟩
/-- **A well-quasi-order on all terms**, normal or not. -/
theorem Tm.le_wqo : WellQuasiOrdered fun s t : Tm => Tm.le s t = true := by
  intro f
  obtain ⟨i,j,l,q⟩ := pe_wqo fun n => encTm (f n)
  exact ⟨i,j,l,Tm.le_of _ (.inl rfl) q⟩
theorem At.le_wqo : WellQuasiOrdered fun a b : At => At.le a b = true := by
  intro f
  obtain ⟨i,j,l,q⟩ := pe_wqo fun n => encAt (f n)
  exact ⟨i,j,l,At.has_of _ (.inr ⟨_,rfl,rfl⟩) q⟩
end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.Tm.le_refl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.Tm.le_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.mv_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.Tm.le_val
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.At.has_val
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.Tm.le_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.At.le_wqo

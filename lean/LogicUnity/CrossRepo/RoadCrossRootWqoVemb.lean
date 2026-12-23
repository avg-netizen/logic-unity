import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootBasesTerm

/-!
# CROSS-ROOT: an embedding of terms over any family of epsilon letters

A term is a sum of parts `ω^e` and `ε_f`. `Te.emb r s t`: `s` embeds in `t`, by recursion on `t`, as a forest. `s ≤ ω^e+t` if `s` is a sum `a+b` (as written, `app a b`)
with `a ≤ e` and `b ≤ t`, or if `s = ω^e'+t'` with `e' ≤ e` and `t' ≤ t`. `s ≤ ε_f+t` if `s ≤ t`, or if `s = ε_g+t'` with `r g f` and `t' ≤ t`. A term does not go into a letter.

* `emb_app`: `s` embeds in a sum exactly if it is a sum of two terms that embed in the summands.
* `emb_refl`, `emb_trans`: a quasi-order if `r` is one. **`emb_wqo`**: a well-quasi-order if `r` is one, by Kruskal's theorem, not by values.
* **`emb_val`**: monotone for the value, on terms whose letters satisfy a condition `K` under which `r` is monotone. No normal form is needed.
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
namespace Te
variable {ι : Type} {r : ι → ι → Bool} {f g : ι} {e e' s s' t u : Te ι}

/-- The sum as written. -/
def app : Te ι → Te ι → Te ι
  | .z, u => u
  | .pw e t, u => .pw e (app t u)
  | .ep f t, u => .ep f (app t u)
theorem app_z : ∀ t : Te ι, app t .z = t
  | .z => rfl
  | .pw e t => by rw [app,app_z t]
  | .ep f t => by rw [app,app_z t]
theorem app_assoc : ∀ s t u : Te ι, app (app s t) u = app s (app t u)
  | .z, _, _ => rfl
  | .pw e s, t, u => by rw [app,app,app,app_assoc s]
  | .ep f s, t, u => by rw [app,app,app,app_assoc s]

/-- All ways to write a term as a sum. -/
def cuts : Te ι → List (Te ι × Te ι)
  | .z => [(.z,.z)]
  | .pw e t => (.z,.pw e t) :: (cuts t).map fun p => (.pw e p.1,p.2)
  | .ep f t => (.z,.ep f t) :: (cuts t).map fun p => (.ep f p.1,p.2)
theorem cuts_iff : ∀ {s a b : Te ι}, (a,b) ∈ cuts s ↔ app a b = s
  | .z, a, b => by cases a <;> simp [cuts,app]
  | .pw e t, a, b => by
    cases a with
    | z => simp [cuts,app]
    | pw e' a' => simp [cuts,app,cuts_iff (s:=t),eq_comm,and_comm]
    | ep f a' => simp [cuts,app]
  | .ep f t, a, b => by
    cases a with
    | z => simp [cuts,app]
    | pw e' a' => simp [cuts,app]
    | ep f' a' => simp [cuts,app,cuts_iff (s:=t),eq_comm,and_comm]

/-- **The embedding of terms.** -/
def emb (r : ι → ι → Bool) (s : Te ι) : Te ι → Bool
  | .z => match s with
    | .z => true
    | _ => false
  | .pw e t => ((cuts s).any fun p => emb r p.1 e && emb r p.2 t) || match s with
    | .pw e' t' => emb r e' e && emb r t' t
    | _ => false
  | .ep f t => emb r s t || match s with
    | .ep f' t' => r f' f && emb r t' t
    | _ => false

theorem emb_z : emb r s .z = true ↔ s = .z := by cases s <;> simp [emb]
theorem emb_pw : emb r s (.pw e t) = true ↔ (∃ a b, app a b = s ∧ emb r a e = true ∧ emb r b t = true) ∨
    ∃ e' t', s = .pw e' t' ∧ emb r e' e = true ∧ emb r t' t = true := by
  have key : ((cuts s).any fun p => emb r p.1 e && emb r p.2 t) = true ↔ ∃ a b, app a b = s ∧ emb r a e = true ∧ emb r b t = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨a,b⟩,m,h⟩
      exact ⟨a,b,cuts_iff.mp m,Bool.and_eq_true_iff.mp h⟩
    · rintro ⟨a,b,m,h⟩
      exact ⟨(a,b),cuts_iff.mpr m,Bool.and_eq_true_iff.mpr h⟩
  rw [← key]
  cases s <;> simp [emb]
theorem emb_ep : emb r s (.ep f t) = true ↔ emb r s t = true ∨ ∃ f' t', s = .ep f' t' ∧ r f' f = true ∧ emb r t' t = true := by
  cases s <;> simp [emb]

theorem z_emb : ∀ t : Te ι, emb r .z t = true
  | .z => emb_z.mpr rfl
  | .pw e t => emb_pw.mpr (.inl ⟨.z,.z,rfl,z_emb e,z_emb t⟩)
  | .ep _ t => emb_ep.mpr (.inl (z_emb t))
theorem emb_exp (h : emb r s e = true) : emb r s (.pw e t) = true := emb_pw.mpr (.inl ⟨s,.z,app_z s,h,z_emb t⟩)
theorem emb_rest (h : emb r s t = true) : emb r s (.pw e t) = true := emb_pw.mpr (.inl ⟨.z,s,rfl,z_emb e,h⟩)

theorem emb_refl (hr : ∀ f, r f f = true) : ∀ t : Te ι, emb r t t = true
  | .z => emb_z.mpr rfl
  | .pw e t => emb_pw.mpr (.inr ⟨e,t,rfl,emb_refl hr e,emb_refl hr t⟩)
  | .ep f t => emb_ep.mpr (.inr ⟨f,t,rfl,hr f,emb_refl hr t⟩)

/-- **Sums**: an embedding in a sum splits. -/
theorem emb_split : ∀ (t : Te ι) {u s : Te ι}, emb r s (app t u) = true → ∃ a b, app a b = s ∧ emb r a t = true ∧ emb r b u = true
  | .z, u, s, h => ⟨.z,s,rfl,emb_z.mpr rfl,h⟩
  | .pw e t, u, s, h => by
    rw [app] at h
    rcases emb_pw.mp h with ⟨a,b,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨c,d,rfl,k1,k2⟩ := emb_split t h2
      exact ⟨app a c,d,app_assoc _ _ _,emb_pw.mpr (.inl ⟨a,c,rfl,h1,k1⟩),k2⟩
    · obtain ⟨c,d,rfl,k1,k2⟩ := emb_split t h2
      exact ⟨.pw e' c,d,rfl,emb_pw.mpr (.inr ⟨_,_,rfl,h1,k1⟩),k2⟩
  | .ep f t, u, s, h => by
    rw [app] at h
    rcases emb_ep.mp h with h|⟨f',t',rfl,h1,h2⟩
    · obtain ⟨c,d,q,k1,k2⟩ := emb_split t h
      exact ⟨c,d,q,emb_ep.mpr (.inl k1),k2⟩
    · obtain ⟨c,d,rfl,k1,k2⟩ := emb_split t h2
      exact ⟨.ep f' c,d,rfl,emb_ep.mpr (.inr ⟨_,_,rfl,h1,k1⟩),k2⟩
theorem emb_sum : ∀ (t : Te ι) {u a b : Te ι}, emb r a t = true → emb r b u = true → emb r (app a b) (app t u) = true
  | .z, u, a, b, h, k => by obtain rfl := emb_z.mp h; exact k
  | .pw e t, u, a, b, h, k => by
    rw [app]
    rcases emb_pw.mp h with ⟨c,d,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · exact emb_pw.mpr (.inl ⟨c,app d b,(app_assoc _ _ _).symm,h1,emb_sum t h2 k⟩)
    · exact emb_pw.mpr (.inr ⟨e',app t' b,rfl,h1,emb_sum t h2 k⟩)
  | .ep f t, u, a, b, h, k => by
    rw [app]
    rcases emb_ep.mp h with h|⟨f',t',rfl,h1,h2⟩
    · exact emb_ep.mpr (.inl (emb_sum t h k))
    · exact emb_ep.mpr (.inr ⟨f',app t' b,rfl,h1,emb_sum t h2 k⟩)
theorem emb_app : emb r s (app t u) = true ↔ ∃ a b, app a b = s ∧ emb r a t = true ∧ emb r b u = true :=
  ⟨emb_split t,fun ⟨_,_,e,h,k⟩ => e ▸ emb_sum t h k⟩

theorem emb_trans (hr : ∀ a b c, r a b = true → r b c = true → r a c = true) : ∀ (u : Te ι) {s t : Te ι},
    emb r s t = true → emb r t u = true → emb r s u = true
  | .z, s, t, h, k => by obtain rfl := emb_z.mp k; exact h
  | .pw e u, s, t, h, k => by
    rcases emb_pw.mp k with ⟨t1,t2,rfl,k1,k2⟩|⟨e',t',rfl,k1,k2⟩
    · obtain ⟨a,b,q,h1,h2⟩ := emb_split t1 h
      exact emb_pw.mpr (.inl ⟨a,b,q,emb_trans hr e h1 k1,emb_trans hr u h2 k2⟩)
    · rcases emb_pw.mp h with ⟨a,b,q,h1,h2⟩|⟨e'',t'',rfl,h1,h2⟩
      · exact emb_pw.mpr (.inl ⟨a,b,q,emb_trans hr e h1 k1,emb_trans hr u h2 k2⟩)
      · exact emb_pw.mpr (.inr ⟨_,_,rfl,emb_trans hr e h1 k1,emb_trans hr u h2 k2⟩)
  | .ep f u, s, t, h, k => by
    rcases emb_ep.mp k with k|⟨f',t',rfl,k1,k2⟩
    · exact emb_ep.mpr (.inl (emb_trans hr u h k))
    · rcases emb_ep.mp h with h|⟨f'',t'',rfl,h1,h2⟩
      · exact emb_ep.mpr (.inl (emb_trans hr u h k2))
      · exact emb_ep.mpr (.inr ⟨_,_,rfl,hr _ _ _ h1 k1,emb_trans hr u h2 k2⟩)

/-! ## Kruskal -/

/-- Marks: `none` and the letters. -/
def OpR (r : ι → ι → Bool) : Option ι → Option ι → Prop
  | none, none => True
  | some f, some g => r f g = true
  | _, _ => False

theorem opR_wqo (h : WellQuasiOrdered fun f g => r f g = true) : WellQuasiOrdered (OpR r) := by
  intro f
  by_contra bad
  push Not at bad
  have key : ∃ N, ∀ n, ∃ a, f (N+n) = some a := by
    by_cases c : ∃ i, f i = none
    · obtain ⟨i,hi⟩ := c
      refine ⟨i+1,fun n => ?_⟩
      cases e : f (i+1+n) with
      | some a => exact ⟨a,rfl⟩
      | none => exact absurd (by rw [hi,e]; trivial) (bad i (i+1+n) (by omega))
    · refine ⟨0,fun n => ?_⟩
      cases e : f (0+n) with
      | some a => exact ⟨a,rfl⟩
      | none => exact absurd ⟨_,e⟩ c
  obtain ⟨N,hN⟩ := key
  choose a ha using hN
  obtain ⟨i,j,l,q⟩ := h a
  exact bad (N+i) (N+j) (by omega) (by rw [ha,ha]; exact q)

abbrev KT (ι : Type) := GTree 1 (Option ι)
def enc : Te ι → KT ι
  | .z => .leaf none
  | .pw e t => .node 0 [.leaf none,enc e,enc t]
  | .ep f t => .node 0 [.leaf (some f),.leaf none,enc t]

theorem enc_leaf {q : Option ι} (h : GEmb (OpR r) (enc s) (.leaf q)) : s = .z := by
  cases s with
  | z => rfl
  | pw _ _ => rw [enc] at h; exact absurd h node_leaf
  | ep _ _ => rw [enc] at h; exact absurd h node_leaf
theorem marks {a b : Option ι} (h : GEmb (k:=1) (OpR r) (.leaf a) (.leaf b)) : OpR r a b := by
  obtain ⟨q,e,h⟩ := leaf_inv h
  obtain rfl := GTree.leaf.inj e; exact h

theorem emb_of : ∀ (t : Te ι) {s : Te ι}, GEmb (OpR r) (enc s) (enc t) → emb r s t = true
  | .z, s, h => emb_z.mpr (enc_leaf (by rwa [enc.eq_def .z] at h))
  | .pw e t, s, h => by
    rw [enc.eq_def (.pw e t)] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,q,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · obtain rfl := enc_leaf h; exact z_emb _
      · exact emb_exp (emb_of e h)
      · exact emb_rest (emb_of t h)
    · cases s with
      | z => exact z_emb _
      | pw e' t' =>
        rw [enc] at q
        obtain ⟨_,rfl⟩ := GTree.node.inj q
        obtain ⟨_,b,c⟩ := subl3 h
        exact emb_pw.mpr (.inr ⟨_,_,rfl,emb_of e b,emb_of t c⟩)
      | ep f' t' =>
        rw [enc] at q
        obtain ⟨_,rfl⟩ := GTree.node.inj q
        exact absurd (marks (subl3 h).1) id
  | .ep f t, s, h => by
    rw [enc.eq_def (.ep f t)] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,q,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · obtain rfl := enc_leaf h; exact z_emb _
      · obtain rfl := enc_leaf h; exact z_emb _
      · exact emb_ep.mpr (.inl (emb_of t h))
    · cases s with
      | z => exact z_emb _
      | pw e' t' =>
        rw [enc] at q
        obtain ⟨_,rfl⟩ := GTree.node.inj q
        exact absurd (marks (subl3 h).1) id
      | ep f' t' =>
        rw [enc] at q
        obtain ⟨_,rfl⟩ := GTree.node.inj q
        obtain ⟨a,_,c⟩ := subl3 h
        exact emb_ep.mpr (.inr ⟨_,_,rfl,marks a,emb_of t c⟩)

/-- **A well-quasi-order on all terms.** -/
theorem emb_wqo (h : WellQuasiOrdered fun f g => r f g = true) (hr : ∀ f, r f f = true) (ht : ∀ a b c, r a b = true → r b c = true → r a c = true) :
    WellQuasiOrdered fun s t : Te ι => emb r s t = true := by
  intro f
  obtain ⟨i,j,l,q⟩ := gTree_wqo 1 (opR_wqo h) (by rintro (_|a); exacts [trivial,hr a])
    (by rintro (_|a) (_|b) (_|c) p q <;> first | exact trivial | exact absurd p id | exact absurd q id | exact ht _ _ _ p q) fun n => enc (f n)
  exact ⟨i,j,l,emb_of _ q⟩

/-! ## Values -/

/-- All letters satisfy `K`. -/
def All (K : ι → Prop) : Te ι → Prop
  | .z => True
  | .pw e t => All K e ∧ All K t
  | .ep f t => K f ∧ All K t

theorem all_app {K : ι → Prop} : ∀ {a b : Te ι}, All K (app a b) ↔ All K a ∧ All K b
  | .z, b => by simp [app,All]
  | .pw e a, b => by rw [app,All,All,all_app,and_assoc]
  | .ep f a, b => by rw [app,All,All,all_app,and_assoc]
theorem val_app [LinearOrder ι] {κ : ι → O} : ∀ a b : Te ι, Compose.Te.val κ (app a b) = Compose.Te.val κ a+Compose.Te.val κ b
  | .z, b => by rw [app,Compose.Te.val,zero_add]
  | .pw e a, b => by rw [app,Compose.Te.val,Compose.Te.val,val_app a b,add_assoc]
  | .ep f a, b => by rw [app,Compose.Te.val,Compose.Te.val,val_app a b,add_assoc]

/-- **Monotone for the value.** -/
theorem emb_val [LinearOrder ι] {κ : ι → O} {K : ι → Prop} (hr : ∀ f g, K f → K g → r f g = true → κ f ≤ κ g) : ∀ (t : Te ι) {s : Te ι},
    All K s → All K t → emb r s t = true → Compose.Te.val κ s ≤ Compose.Te.val κ t
  | .z, s, _, _, h => by obtain rfl := emb_z.mp h; exact le_rfl
  | .pw e t, s, a, b, h => by
    rw [Compose.Te.val]
    rcases emb_pw.mp h with ⟨c,d,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨a1,a2⟩ := all_app.mp a
      rw [val_app]
      exact add_le_add ((emb_val hr e a1 b.1 h1).trans (right_le_opow _ one_lt_omega0)) (emb_val hr t a2 b.2 h2)
    · rw [Compose.Te.val]
      exact add_le_add (opow_le_opow_right omega0_pos (emb_val hr e a.1 b.1 h1)) (emb_val hr t a.2 b.2 h2)
  | .ep f t, s, a, b, h => by
    rw [Compose.Te.val]
    rcases emb_ep.mp h with h|⟨f',t',rfl,h1,h2⟩
    · exact (emb_val hr t a b.2 h).trans le_add_self
    · rw [Compose.Te.val]
      exact add_le_add (epsilon_jump.normal.strictMono.monotone (hr _ _ a.1 b.1 h1)) (emb_val hr t a.2 b.2 h2)

/-- Letters embed as terms exactly as `r` says. -/
theorem emb_atom : emb r (.ep f .z) (.ep g .z) = r f g := by
  rw [Bool.eq_iff_iff,emb_ep,emb_z]
  constructor
  · rintro (h|⟨_,_,e,h,_⟩)
    · cases h
    · obtain ⟨rfl,_⟩ := Compose.Te.ep.inj e; exact h
  · exact fun h => .inr ⟨_,_,rfl,h,emb_z.mpr rfl⟩
end Te
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_refl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_val
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_atom
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_app

import LogicUnity.CrossRepo.RoadWeakBaseKruStd
/-! Second reading of `RoadWeakBaseKru{Tree,Kt}`: the three clauses of Definition 1.5 determine the relation, and the definitions written again from the paper. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.AuditKru
open LogicUnity.CrossRepo.WeakBase RCA0 Kru
set_option autoImplicit false
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- Definition 1.5 for a relation R, written from the page: t = p[ss], s = q[ts]; the third clause with n ≥ 1 (Definition 1.3). -/
def Clauses (Q : QO 𝔐) (R : 𝔐.N → 𝔐.N → Prop) (p ss q ts : 𝔐.N) : Prop :=
  (ss = 0 ∧ ts = 0 ∧ pair p q ∈ Q.L) ∨ (∃ i, i < leng ts ∧ R (cons p ss) (nth ts i)) ∨
  (1 ≤ leng ss ∧ pair p q ∈ Q.L ∧ ∃ f, (∀ k, k < leng ss → ent f k < leng ts ∧ R (nth ss k) (nth ts (ent f k))) ∧ ∀ k, k < leng ss → ∀ i, i < k → ent f i < ent f k)

theorem kem_clauses {Q : QO 𝔐} {p ss q ts : 𝔐.N} : Kem Q 0 (cons p ss) (cons q ts) ↔ Clauses Q (Kem Q 0) p ss q ts := by
  rw [kem_printed]
  refine or_congr_right (or_congr_right ?_)
  have e : (1 : 𝔐.N) ≤ leng ss ↔ ss ≠ 0 := by
    have : (1 : 𝔐.N) ≤ leng ss ↔ 0 < leng ss := by rw [← succ_le, _root_.zero_add]
    rw [this, pos_iff_ne_zero]; exact not_congr leng_eq_zero
  rw [e]
  refine ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, b, f, c⟩ => ⟨a, fun h => ?_, b, f, c⟩⟩
  have := (c.1 0 (pos_iff_ne_zero.mpr (leng_eq_zero.not.mpr a))).1
  rw [h, leng_nil] at this; exact not_lt_zero _ this

theorem nth_lt {q ts i : 𝔐.N} : nth ts i < cons q ts := (nth_le ts i).trans_lt (by simpa using tl_lt (cons_ne q ts))

/-- **On trees the clauses have only one solution** among the relations given by bounded formulas with parameters. -/
theorem unique {Q : QO 𝔐} {n : 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1))
    (h : ∀ p ss q ts, Kt Q.D n (cons p ss) → Kt Q.D n (cons q ts) → (R (cons p ss) (cons q ts) ↔ Clauses Q R p ss q ts)) (s t : 𝔐.N) : Kt Q.D n s → Kt Q.D n t → (R s t ↔ Kem Q 0 s t) := by
  have hD := Q.memD
  refine sum2 (R := fun s t => Kt Q.D n s → Kt Q.D n t → (R s t ↔ Kem Q 0 s t)) (by rdd [hR.ap2, sig_kem.ap2, (sig_kt hD).ap1]) (fun s t ih hs ht => ?_) s t
  obtain ⟨p, ss, rfl⟩ : ∃ p u, s = cons p u := ⟨_, _, hs.1⟩
  obtain ⟨q, ts, rfl⟩ : ∃ p u, t = cons p u := ⟨_, _, ht.1⟩
  have ks (k : 𝔐.N) (hk : k < leng ss) := ((fo_iff hD ss).mp (kt_cons.mp hs).2.2).2 k hk
  have kt (k : 𝔐.N) (hk : k < leng ts) := ((fo_iff hD ts).mp (kt_cons.mp ht).2.2).2 k hk
  rw [h _ _ _ _ hs ht, kem_clauses]
  refine or_congr_right (or_congr (exists_congr fun i => and_congr_right fun hi => ih _ _ (add_lt_add_right nth_lt _) hs (kt i hi)) (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun f => and_congr_left fun _ => ?_))
  exact forall_congr' fun k => imp_congr_right fun hk => and_congr_right fun hf => ih _ _ (add_lt_add nth_lt nth_lt) (ks k hk) (kt _ hf)

/-- The branching degree: `Kt D n t` for t = q[ts] says q ∈ D, ts a list of at most n entries, each again such a tree. -/
theorem deg {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets) {n q ts : 𝔐.N} : Kt D n (cons q ts) ↔ q ∈ D ∧ Ls ts ∧ leng ts ≤ n ∧ ∀ i, i < leng ts → Kt D n (nth ts i) := by
  rw [kt_cons, fo_iff hD]; tauto

/-- KT_ℓ(n) of Theorem 1.1, written out with sets of the model only. -/
def Again (𝔐 : Model.{u}) [RCA0 𝔐] (n : 𝔐.N) : Prop := ∀ D L : Set 𝔐.N, D ∈ 𝔐.sets → L ∈ 𝔐.sets → (∀ x ∈ D, pair x x ∈ L) → (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, pair x y ∈ L → pair y z ∈ L → pair x z ∈ L) →
  (∀ F, ∀ f : IsFun F, (∀ k, f.val k ∈ D) → ∃ i j, i < j ∧ pair (f.val i) (f.val j) ∈ L) →
  ∀ E : Set 𝔐.N, E ∈ 𝔐.sets → (∀ p ss q ts, Kt D n (cons p ss) → Kt D n (cons q ts) → (pair (cons p ss) (cons q ts) ∈ E ↔
    (ss = 0 ∧ ts = 0 ∧ pair p q ∈ L) ∨ (∃ i, i < leng ts ∧ pair (cons p ss) (nth ts i) ∈ E) ∨
    (1 ≤ leng ss ∧ pair p q ∈ L ∧ ∃ f, (∀ k, k < leng ss → ent f k < leng ts ∧ pair (nth ss k) (nth ts (ent f k)) ∈ E) ∧ ∀ k, k < leng ss → ∀ i, i < k → ent f i < ent f k))) →
  ∀ G, ∀ g : IsFun G, (∀ k, Kt D n (g.val k)) → ∃ i j, i < j ∧ pair (g.val i) (g.val j) ∈ E
theorem again_iff (n : 𝔐.N) : KTl 𝔐 0 n ↔ Again 𝔐 n := by
  constructor
  · intro H D L hD hL r t w E hE cl G g hg
    let Q : QO 𝔐 := ⟨D, L, hD, hL, r, fun x y z a b c => t x a y b z c⟩
    obtain ⟨i, j, l, k⟩ := H Q (fun F f d => w F f d) G g hg
    exact ⟨i, j, l, (unique (Q := Q) (R := fun s t => pair s t ∈ E) (by rdd) cl _ _ (hg i) (hg j)).mpr k⟩
  · intro H Q w G g hg
    have hE : relSet (fun s t : 𝔐.N => Kem Q 0 s t) ∈ 𝔐.sets := relSet_mem (by rdd [sig_kem.ap2])
    obtain ⟨i, j, l, k⟩ := H Q.D Q.L Q.memD Q.memL Q.refl (fun x a y b z c => Q.trans x y z a b c) (fun F f d => w F f d) _ hE (fun p ss q ts _ _ => by
      have e (s t : 𝔐.N) : pair s t ∈ relSet (fun s t : 𝔐.N => Kem Q 0 s t) ↔ Kem Q 0 s t := mem_relSet
      simp only [e]; exact kem_clauses) G g hg
    exact ⟨i, j, l, mem_relSet.mp k⟩

/-- The two results with the hypothesis in the form written here. -/
theorem link (h : Again 𝔐 three) : KT 𝔐 sig4 sig4 ∧ WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := ⟨kt_of_ktl ((again_iff _).mpr h), wo_of_ktl ((again_iff _).mpr h)⟩
theorem nat (n : standard.N) : Again standard n := (again_iff n).mp (ktl_nat 0 n)
#print axioms link
#print axioms nat
#print axioms unique
#print axioms one_of_kt
end LogicUnity.CrossRepo.WeakBase.AuditKru

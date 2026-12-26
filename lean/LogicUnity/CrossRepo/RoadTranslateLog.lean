import LogicUnity.CrossRepo.RoadNamesInfo
import Mathlib.SetTheory.Ordinal.Veblen
/-!
# Translations: a condition on the system alone

A system α with ranks r. Rest and exponent of an element x of rank > 0 are elements b x, c x **of the same system** with r x = r (b x) + ω^(r (c x)).

* **`names_iff_log`**: let all ranks be below ε₀ and form an initial segment. Then a program finds the Cantor normal form of the rank of each element exactly if programs find a rest and an exponent.
* **`log_rank`**: how to see from the calls alone that b and c are rest and exponent. (1) Each call of x is b x followed by finitely many blocks whose exponents have a rank below that of c x. (2) Some call is at least b x, and for each call v of c x and each n there is a call with n blocks of exponent ≥ v, or with one block of greater exponent. How many blocks, and which, may depend on everything. No fundamental sequences are mentioned.
-/
namespace LogicUnity.CrossRepo.RoadTranslateLog
open Ordinal LogicUnity.CrossRepo.RoadNamesInfo
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## Rest and exponent from the calls -/

section calls
variable {α : Type} (r : α → O) (zero : α → Prop) (b c : α → α)

/-- y is u, or something of rank ≤ that of u, followed by finitely many blocks with exponents in P. -/
inductive Built (P : α → Prop) (u : α) : α → Prop
  | base {w} : r w ≤ r u → Built P u w
  | step {y} : ¬ zero y → P (c y) → Built P u (b y) → Built P u y
/-- y is u, or something of rank ≥ that of u, followed by blocks, at least n of them with an exponent in P. -/
inductive Many (P : α → Prop) (u : α) : ℕ → α → Prop
  | base {w} : r u ≤ r w → Many P u 0 w
  | step {n y} : ¬ zero y → P (c y) → Many P u n (b y) → Many P u (n+1) y
  | skip {n y} : ¬ zero y → Many P u n (b y) → Many P u n y

theorem add_lt_block {a g d e : O} (h : a < g+ω^e) (k : d < e) : a+ω^d < g+ω^e := by
  have p : ω^d < ω^e := (opow_lt_opow_iff_right one_lt_omega0).mpr k
  obtain ⟨x,hx,l⟩ := (lt_add_iff (opow_pos e omega0_pos).ne').mp h
  calc a+ω^d ≤ g+x+ω^d := add_le_add l le_rfl
    _ = g+(x+ω^d) := add_assoc _ _ _
    _ < g+ω^e := (add_lt_add_iff_left g).mpr (isPrincipal_add_omega0_opow e hx p)

variable {r zero b c} {call : α → α → Prop}
/-- **Rest and exponent from the calls.** r is the rank for `call`: above all calls (`up`), and the least such value (`least`). -/
theorem log_rank (up : ∀ x y, call x y → r y < r x) (least : ∀ x o, (∀ y, call x y → r y < o) → r x ≤ o)
    (h1 : ∀ x, ¬ zero x → ∀ y, call x y → Built r zero b c (fun v => r v < r (c x)) (b x) y)
    (h2 : ∀ x, ¬ zero x → ∃ y, call x y ∧ r (b x) ≤ r y)
    (h3 : ∀ x, ¬ zero x → ∀ v, call (c x) v → ∀ n, ∃ y, call x y ∧ (Many r zero b c (fun w => r v ≤ r w) (b x) n y ∨ Many r zero b c (fun w => r v < r w) (b x) 1 y)) :
    ∀ x, ¬ zero x → r x = r (b x)+ω^(r (c x)) := by
  have key : ∀ o : O, ∀ x, r x = o → ¬ zero x → r x = r (b x)+ω^(r (c x)) := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      rintro x rfl z
      have low {y} (h : r y < r x) (zy : ¬ zero y) := ih _ h y rfl zy
      refine le_antisymm (least x _ fun y hy => ?_) ?_
      · have go : ∀ y, Built r zero b c (fun v => r v < r (c x)) (b x) y → r y < r x → r y < r (b x)+ω^(r (c x)) := by
          intro y h
          induction h with
          | base q => intro _; exact q.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
          | step zy p _ q =>
            intro l
            have e := low l zy
            rw [e]
            exact add_lt_block (q ((e ▸ le_self_add : r (b _) ≤ r _).trans_lt l)) p
        exact go y (h1 x z y hy) (up x y hy)
      · by_cases e0 : r (c x) = 0
        · obtain ⟨y,hy,l⟩ := h2 x z
          rw [e0,opow_zero]
          exact Order.add_one_le_of_lt (l.trans_lt (up x y hy))
        · refine le_of_forall_lt fun a ha => ?_
          obtain ⟨d,hd,la⟩ := (lt_add_iff (opow_pos _ omega0_pos).ne').mp ha
          obtain ⟨e,he,n,hn⟩ := (lt_omega0_opow e0).mp hd
          obtain ⟨v,hv,ev⟩ : ∃ v, call (c x) v ∧ e ≤ r v := by
            by_contra k; push Not at k
            exact absurd (least (c x) e k) (not_le.mpr he)
          have many : ∀ (P : α → Prop) (g : O), (∀ w, P w → g ≤ r w) → ∀ n y, Many r zero b c P (b x) n y → r y < r x → r (b x)+ω^g*n ≤ r y := by
            intro P g hP n y h
            induction h with
            | base q => intro _; simpa using q
            | step zy p _ q =>
              intro l
              have e := low l zy
              rw [e]
              have q := q ((e ▸ le_self_add : r (b _) ≤ r _).trans_lt l)
              rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
              exact add_le_add q (opow_le_opow_right omega0_pos (hP _ p))
            | skip zy _ q =>
              intro l
              have e := low l zy
              have m : r (b _) ≤ r _ := e ▸ le_self_add
              exact (q (m.trans_lt l)).trans m
          obtain ⟨y,hy,k⟩ := h3 x z v hv n
          have l := up x y hy
          refine lt_of_le_of_lt ?_ l
          refine la.trans (le_trans (add_le_add le_rfl hn.le) ?_)
          have s : ω^e*(n : O) ≤ ω^(r v)*n := mul_le_mul_left (opow_le_opow_right omega0_pos ev) _
          rcases k with k | k
          · exact (add_le_add le_rfl s).trans (many _ _ (fun _ h => h) n y k l)
          · have t := many _ (r v+1) (fun _ h => Order.add_one_le_of_lt h) 1 y k l
            refine le_trans (add_le_add le_rfl (s.trans ?_)) t
            rw [Nat.cast_one,mul_one,opow_add,opow_one]
            exact mul_le_mul_right (natCast_lt_omega0 n).le _
  exact fun x => key _ x rfl
end calls

/-! ## Programs -/

/-- Cantor normal forms, as names: each ordinal below ε₀ has exactly one, and programs find zero, rest and exponent, and put them together. -/
structure Forms (ι : Type) [Primcodable ι] where
  val : ι → O
  inj : Function.Injective val
  small : ∀ i, val i < ε₀
  onto : ∀ a < ε₀, ∃ i, val i = a
  rest : ι → ι
  exp : ι → ι
  put : ι × ι → ι
  rest_comp : Computable rest
  exp_comp : Computable exp
  put_comp : Computable put
  parts : ∀ i, val i ≠ 0 → val i = val (rest i)+ω^(val (exp i))
  put_val : ∀ i j, val (put (i,j)) = val i+ω^(val j)

variable {α ι : Type} [Primcodable α] [Primcodable ι]

theorem exp_lt {a g e : O} (h : a = g+ω^e) (l : a < ε₀) : e < a := by
  have k : ω^e ≤ a := h ▸ le_add_self
  refine lt_of_lt_of_le (lt_of_not_ge fun q => ?_) k
  exact absurd (epsilon_zero_le_of_omega0_opow_le q) (not_le.mpr ((right_le_opow e one_lt_omega0).trans k |>.trans_lt l))

/-- **Names are the same as programs for rest and exponent inside the system.** -/
theorem names_iff_log (N : Forms ι) (r : α → O) (small : ∀ x, r x < ε₀) (init : ∀ x, ∀ a < r x, ∃ y, r y = a) :
    (∃ f : α → ι, Computable f ∧ ∀ x, N.val (f x) = r x) ↔
    ∃ (z : α → Bool) (b c : α → α), Computable z ∧ Computable b ∧ Computable c ∧ (∀ x, z x = true ↔ r x = 0) ∧ ∀ x, r x ≠ 0 → r x = r (b x)+ω^(r (c x)) := by
  obtain ⟨o,ho⟩ := N.onto 0 (epsilon_pos 0)
  constructor
  · rintro ⟨f,cf,hf⟩
    have z : Computable fun x => decide (Encodable.encode (f x) = Encodable.encode o) := Primrec.eq.decide.to_comp.comp (Computable.encode.comp cf) (.const _)
    have hz (x : α) : f x = o ↔ r x = 0 := by rw [← hf x,← ho]; exact N.inj.eq_iff.symm
    -- an element with a given name below that of x
    have inv {g : ι → ι} (cg : Computable g) (hg : ∀ i, N.val i ≠ 0 → N.val (g i) < N.val i) : ∃ b : α → α, Computable b ∧ ∀ x, r x ≠ 0 → r (b x) = N.val (g (f x)) := by
      have c : ComputablePred fun q : α × α => f q.1 = o ∨ f q.2 = g (f q.1) := by
        have a : Computable fun q : α × α => decide (Encodable.encode (f q.2) = Encodable.encode (g (f q.1))) :=
          Primrec.eq.decide.to_comp.comp (Computable.encode.comp (cf.comp .snd)) (Computable.encode.comp (cg.comp (cf.comp .fst)))
        exact ComputablePred.computable_iff.mpr ⟨_,Primrec.or.to_comp.comp (z.comp .fst) a,by funext q; simp⟩
      obtain ⟨h,ch,k⟩ := search c.to_re
      have d (x : α) : (h x).Dom := (k x).2 (by
        by_cases e : r x = 0
        · exact ⟨x,.inl ((hz x).mpr e)⟩
        · obtain ⟨y,hy⟩ := init x (N.val (g (f x))) (hf x ▸ hg _ (by rw [hf x]; exact e))
          exact ⟨y,.inr (N.inj (by rw [hf y,hy]))⟩)
      choose b hb using fun x => Part.dom_iff_mem.mp (d x)
      refine ⟨b,Partrec.of_eq_tot ch hb,fun x hx => ?_⟩
      rcases (k x).1 _ (hb x) with e | e
      · exact absurd ((hz x).mp e) hx
      · exact (hf _).symm.trans (congrArg N.val e)
    obtain ⟨b,cb,hb⟩ := inv N.rest_comp fun i h => by
      conv_rhs => rw [N.parts i h]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    obtain ⟨c,cc,hc⟩ := inv N.exp_comp fun i h => exp_lt (N.parts i h) (N.small i)
    refine ⟨_,b,c,z,cb,cc,fun x => ?_,fun x hx => ?_⟩
    · rw [decide_eq_true_eq,Encodable.encode_inj]; exact hz x
    · rw [hb x hx,hc x hx,← hf x]; exact N.parts _ (by rw [hf x]; exact hx)
  · rintro ⟨z,b,c,cz,cb,cc,hz,h⟩
    let ask : Code × α →. ι := fun w => (w.1.eval (Encodable.encode w.2)).bind fun n => (Encodable.decode (α := ι) n : Part ι)
    have ca : Partrec ask := (Code.eval_part.comp .fst (Computable.encode.comp .snd)).bind (Computable.ofOption (Computable.decode.comp .snd)).to₂
    let body : Code × α →. ι := fun w => cond (z w.2) (Part.some o) ((ask (w.1,b w.2)).bind fun i => (ask (w.1,c w.2)).map fun j => N.put (i,j))
    have cbody : Partrec body := by
      refine Partrec.cond (cz.comp .snd) (Computable.const o).partrec ?_
      refine Partrec.bind (f := fun w : Code × α => ask (w.1,b w.2)) (ca.comp (Computable.fst.pair (cb.comp .snd))) ?_
      refine Partrec.map (f := fun w : (Code × α) × ι => ask (w.1.1,c w.1.2)) (ca.comp ((Computable.fst.comp .fst).pair (cc.comp (Computable.snd.comp .fst)))) ?_
      exact (N.put_comp.comp ((Computable.snd.comp .fst).pair .snd)).to₂
    have cG : Partrec₂ fun (e : Code) (n : ℕ) => ((Encodable.decode (α := α) n : Part α).bind fun x => (body (e,x)).map Encodable.encode : Part ℕ) := by
      refine Partrec.bind (Computable.ofOption (Computable.decode.comp .snd)) ?_
      exact (cbody.comp ((Computable.fst.comp .fst).pair .snd)).map (Computable.encode.comp .snd).to₂
    obtain ⟨e,he⟩ := Code.fixed_point₂ cG
    have eq (x : α) : ask (e,x) = body (e,x) := by
      show (e.eval (Encodable.encode x)).bind _ = _
      rw [he]
      simp only [Encodable.encodek,Part.coe_some,Part.bind_some]
      refine Part.ext fun i => ?_
      simp only [Part.mem_bind_iff,Part.mem_map_iff]
      constructor
      · rintro ⟨n,⟨j,m,rfl⟩,h⟩
        simp only [Encodable.encodek,Part.coe_some,Part.mem_some_iff] at h
        exact h ▸ m
      · intro m; exact ⟨_,⟨i,m,rfl⟩,by simp⟩
    have all : ∀ a : O, ∀ x, r x = a → ∃ i ∈ ask (e,x), N.val i = r x := by
      intro a
      induction a using WellFoundedLT.induction with
      | _ a ih =>
        rintro x rfl
        rw [eq]
        by_cases q : r x = 0
        · exact ⟨o,by simp [body,(hz x).mpr q],by rw [ho,q]⟩
        · have p := h x q
          have zf : z x = false := Bool.eq_false_iff.mpr fun k => q ((hz x).mp k)
          have lb : r (b x) < r x := by conv_rhs => rw [p]
                                        exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
          obtain ⟨i,mi,ei⟩ := ih _ lb (b x) rfl
          obtain ⟨j,mj,ej⟩ := ih _ (exp_lt p (small x)) (c x) rfl
          refine ⟨N.put (i,j),?_,by rw [N.put_val,ei,ej,← p]⟩
          simp only [body,zf,cond_false]
          exact Part.mem_bind mi (Part.mem_map _ mj)
    choose f hf vf using fun x => all _ x rfl
    exact ⟨f,Partrec.of_eq_tot (ca.comp ((Computable.const e).pair .id)) hf,vf⟩

end LogicUnity.CrossRepo.RoadTranslateLog

#print axioms LogicUnity.CrossRepo.RoadTranslateLog.log_rank
#print axioms LogicUnity.CrossRepo.RoadTranslateLog.names_iff_log

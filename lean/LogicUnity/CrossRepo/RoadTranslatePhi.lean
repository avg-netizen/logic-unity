import LogicUnity.CrossRepo.RoadTranslateLog
/-!
# Names from maps inside a system, from ε₀ on

* **`names_of_maps`**: each element x that is not a base element has a label and three parts inside the system, its rank is a function G of the label and the ranks of the parts, and names can be put together by a program in the way of G. If the passage to the parts always ends, then a program finds names for all ranks. G is arbitrary: ω-powers, φ, natural sums, ….
* **`names_iff_maps`**: if the ranks form an initial segment, this is also necessary.
* **`own_exponent`**: "always ends" cannot be left out, and this happens first at ε₀. One fixed system with programs for "rank 0?", rest and exponent, all ranks ≤ ε₀, and no program that tells the ranks below ε₀ from ε₀.
* **`phi_least`**: φ_i(a) is the least γ > 0 that is closed under sums and under φ_j for j < i, and lies above φ_i(a′) for a′ < a.
* **`phi_rank`**: how to see from the calls that rank x = rank (b x) + φ_(rank (i x)) (rank (a x)).
-/
namespace LogicUnity.CrossRepo.RoadTranslatePhi
open Ordinal LogicUnity.CrossRepo.RoadNamesInfo LogicUnity.CrossRepo.RoadTranslateLog
open LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## Programs from maps -/

section maps
variable {α ι : Type} [Primcodable α] [Primcodable ι]

/-- y is one of the parts of x. -/
def Part' (z : α → Bool) (b i a : α → α) (y x : α) : Prop := z x = false ∧ (y = b x ∨ y = i x ∨ y = a x)

/-- **Names from maps inside the system**, if the passage to the parts always ends. -/
theorem names_of_maps {r : α → O} {N : ι → O → Prop} {z : α → Bool} {b i a : α → α} {k : α → ℕ} {o : α → ι} {put : ℕ × ι × ι × ι → ι} {G : ℕ → O → O → O → O}
    (cz : Computable z) (cb : Computable b) (ci : Computable i) (ca : Computable a) (ck : Computable k) (co : Computable o) (cput : Computable put)
    (ho : ∀ x, z x = true → N (o x) (r x)) (hput : ∀ n u v w p q s, N u p → N v q → N w s → N (put (n,u,v,w)) (G n p q s))
    (hr : ∀ x, z x = false → r x = G (k x) (r (b x)) (r (i x)) (r (a x))) (wf : WellFounded (Part' z b i a)) :
    ∃ f : α → ι, Computable f ∧ ∀ x, N (f x) (r x) := by
  let ask : Code × α →. ι := fun w => (w.1.eval (Encodable.encode w.2)).bind fun n => (Encodable.decode (α := ι) n : Part ι)
  have cask : Partrec ask := (Code.eval_part.comp .fst (Computable.encode.comp .snd)).bind (Computable.ofOption (Computable.decode.comp .snd)).to₂
  let body : Code × α →. ι := fun w => cond (z w.2) (Part.some (o w.2)) ((ask (w.1,b w.2)).bind fun u => (ask (w.1,i w.2)).bind fun v => (ask (w.1,a w.2)).map fun t => put (k w.2,u,v,t))
  have cbody : Partrec body := by
    refine Partrec.cond (cz.comp .snd) (co.comp .snd).partrec ?_
    refine Partrec.bind (f := fun w : Code × α => ask (w.1,b w.2)) (cask.comp (Computable.fst.pair (cb.comp .snd))) ?_
    refine Partrec.bind (f := fun w : (Code × α) × ι => ask (w.1.1,i w.1.2)) (cask.comp ((Computable.fst.comp .fst).pair (ci.comp (Computable.snd.comp .fst)))) ?_
    have x : Computable fun w : ((Code × α) × ι) × ι => w.1.1.2 := Computable.snd.comp (Computable.fst.comp .fst)
    refine Partrec.map (f := fun w : ((Code × α) × ι) × ι => ask (w.1.1.1,a w.1.1.2)) (cask.comp ((Computable.fst.comp (Computable.fst.comp .fst)).pair (ca.comp x))) ?_
    exact (cput.comp ((ck.comp (x.comp .fst)).pair ((Computable.snd.comp (Computable.fst.comp .fst)).pair ((Computable.snd.comp .fst).pair .snd)))).to₂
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
  have all (x : α) : ∃ u ∈ ask (e,x), N u (r x) := by
    induction x using wf.induction with
    | _ x ih =>
      rw [eq]
      cases q : z x with
      | true => exact ⟨o x,by simp [body,q],ho x q⟩
      | false =>
        obtain ⟨u,mu,hu⟩ := ih _ ⟨q,.inl rfl⟩
        obtain ⟨v,mv,hv⟩ := ih _ ⟨q,.inr (.inl rfl)⟩
        obtain ⟨t,mt,ht⟩ := ih _ ⟨q,.inr (.inr rfl)⟩
        refine ⟨put (k x,u,v,t),?_,by rw [hr x q]; exact hput _ _ _ _ _ _ _ hu hv ht⟩
        simp only [body,q,cond_false]
        exact Part.mem_bind mu (Part.mem_bind mv (Part.mem_map _ mt))
  choose f hf vf using all
  exact ⟨f,Partrec.of_eq_tot (cask.comp ((Computable.const e).pair .id)) hf,vf⟩
/-- **Names are the same as such maps**, for a system whose ranks form an initial segment. The names N have their own zero test, label and parts, all of smaller value, with the same G. For G (_,p,q,s) = p + φ_q(s) and ranks below Γ₀ these are the normal forms with φ. -/
theorem names_iff_maps {r : α → O} {val : ι → O} (inj : Function.Injective val) (init : ∀ x, ∀ a < r x, ∃ y, r y = a)
    {G : ℕ → O → O → O → O} {o : ι} (ho : val o = 0) {put : ℕ × ι × ι × ι → ι} (cput : Computable put) (hput : ∀ n u v w, val (put (n,u,v,w)) = G n (val u) (val v) (val w))
    {k : ι → ℕ} {b i a : ι → ι} (ck : Computable k) (cb : Computable b) (ci : Computable i) (ca : Computable a)
    (parts : ∀ u, val u ≠ 0 → val (b u) < val u ∧ val (i u) < val u ∧ val (a u) < val u ∧ val u = G (k u) (val (b u)) (val (i u)) (val (a u))) :
    (∃ f : α → ι, Computable f ∧ ∀ x, val (f x) = r x) ↔
    ∃ (z : α → Bool) (k : α → ℕ) (b i a : α → α), Computable z ∧ Computable k ∧ Computable b ∧ Computable i ∧ Computable a ∧ (∀ x, z x = true ↔ r x = 0) ∧
      (∀ x, z x = false → r x = G (k x) (r (b x)) (r (i x)) (r (a x))) ∧ WellFounded (Part' z b i a) := by
  constructor
  · rintro ⟨f,cf,hf⟩
    have z : Computable fun x => decide (Encodable.encode (f x) = Encodable.encode o) := Primrec.eq.decide.to_comp.comp (Computable.encode.comp cf) (.const _)
    have hz (x : α) : f x = o ↔ r x = 0 := by rw [← hf x,← ho]; exact inj.eq_iff.symm
    have inv {g : ι → ι} (cg : Computable g) (hg : ∀ i, val i ≠ 0 → val (g i) < val i) : ∃ b : α → α, Computable b ∧ ∀ x, r x ≠ 0 → r (b x) = val (g (f x)) := by
      have c : ComputablePred fun q : α × α => f q.1 = o ∨ f q.2 = g (f q.1) := by
        have a : Computable fun q : α × α => decide (Encodable.encode (f q.2) = Encodable.encode (g (f q.1))) :=
          Primrec.eq.decide.to_comp.comp (Computable.encode.comp (cf.comp .snd)) (Computable.encode.comp (cg.comp (cf.comp .fst)))
        exact ComputablePred.computable_iff.mpr ⟨_,Primrec.or.to_comp.comp (z.comp .fst) a,by funext q; simp⟩
      obtain ⟨h,ch,k⟩ := search c.to_re
      have d (x : α) : (h x).Dom := (k x).2 (by
        by_cases e : r x = 0
        · exact ⟨x,.inl ((hz x).mpr e)⟩
        · obtain ⟨y,hy⟩ := init x (val (g (f x))) (hf x ▸ hg _ (by rw [hf x]; exact e))
          exact ⟨y,.inr (inj (by rw [hf y,hy]))⟩)
      choose b hb using fun x => Part.dom_iff_mem.mp (d x)
      refine ⟨b,Partrec.of_eq_tot ch hb,fun x hx => ?_⟩
      rcases (k x).1 _ (hb x) with e | e
      · exact absurd ((hz x).mp e) hx
      · exact (hf _).symm.trans (congrArg val e)
    obtain ⟨b',cb',hb⟩ := inv cb fun u h => (parts u h).1
    obtain ⟨i',ci',hi⟩ := inv ci fun u h => (parts u h).2.1
    obtain ⟨a',ca',ha⟩ := inv ca fun u h => (parts u h).2.2.1
    have nz (x : α) (h : decide (Encodable.encode (f x) = Encodable.encode o) = false) : r x ≠ 0 := fun e => by
      rw [(hz x).mpr e] at h; simp at h
    refine ⟨_,fun x => k (f x),b',i',a',z,ck.comp cf,cb',ci',ca',fun x => ?_,fun x hx => ?_,?_⟩
    · rw [decide_eq_true_eq,Encodable.encode_inj]; exact hz x
    · have h := nz x hx
      rw [hb x h,hi x h,ha x h,← hf x]; exact (parts _ (by rw [hf x]; exact h)).2.2.2
    · refine Subrelation.wf (r := InvImage (· < ·) r) ?_ (InvImage.wf r wellFounded_lt)
      rintro y x ⟨hx,h⟩
      have n := nz x hx
      have q := parts (f x) (by rw [hf x]; exact n)
      show r y < r x
      rw [← hf x]
      rcases h with rfl | rfl | rfl
      · rw [hb x n]; exact q.1
      · rw [hi x n]; exact q.2.1
      · rw [ha x n]; exact q.2.2.1
  · rintro ⟨z,k,b,i,a,cz,ck,cb,ci,ca,hz,h,wf⟩
    exact names_of_maps (N := fun u p => val u = p) cz cb ci ca ck (Computable.const o) cput (fun x q => by rw [ho,(hz x).mp q])
      (fun n u v w p q s hu hv hw => by rw [hput,hu,hv,hw]) h wf
end maps

/-! ## An element that may be its own exponent -/

/-- Program e has ended at some step ≤ n. This is the test for rank 0; `none` is the element 0. -/
def zz : Option (ℕ × ℕ) → Bool | none => true | some x => ended x.1 x.2
/-- The exponent of (e,n) is (e,n+1). -/
def cc : Option (ℕ × ℕ) → Option (ℕ × ℕ) | none => none | some x => some (x.1,x.2+1)
/-- A tower of ω as high as the number of steps that program e still runs. -/
noncomputable def tow (n : ℕ) : O := (fun a : O => ω^a)^[n] 0
open Classical in
noncomputable def rr : Option (ℕ × ℕ) → O
  | none => 0
  | some x => if h : ∃ m, ended x.1 m = true then tow (Nat.find h-x.2) else ε₀

/-- **Rest and exponent alone are not enough at ε₀.** Programs for "rank 0?", rest and exponent; ranks ≤ ε₀; and no program that says "true" at ranks below ε₀ and "false" at ε₀, so none that finds names. -/
theorem own_exponent : Computable zz ∧ Computable cc ∧ (∀ x, zz x = true ↔ rr x = 0) ∧ (∀ x, zz x = false → rr x = rr none+ω^(rr (cc x))) ∧ (∀ x, rr x ≤ ε₀) ∧
    ¬ ∃ g : Option (ℕ × ℕ) → Bool, Computable g ∧ ∀ x, g x = true ↔ rr x < ε₀ := by
  classical
  have ts (n : ℕ) : tow (n+1) = ω^(tow n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : tow n < ε₀ := iterate_omega0_opow_lt_epsilon_zero n
  have pos : (ε₀ : O) ≠ 0 := (epsilon_pos 0).ne'
  have find {x : ℕ × ℕ} (h : ∃ m, ended x.1 m = true) : ended x.1 x.2 = true ↔ Nat.find h ≤ x.2 :=
    ⟨fun k => Nat.find_min' h k,fun k => ended_mono k (Nat.find_spec h)⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine (Computable.option_casesOn (o := fun x : Option (ℕ × ℕ) => x) (f := fun _ => true) (g := fun _ x => ended x.1 x.2) .id (.const _) (ended_comp.comp .snd).to₂).of_eq fun x => by cases x <;> rfl
  · refine (Computable.option_map (f := fun x : Option (ℕ × ℕ) => x) (g := fun _ x => (x.1,x.2+1)) .id ((Computable.fst.comp .snd).pair (Computable.succ.comp (Computable.snd.comp .snd))).to₂).of_eq fun x => by cases x <;> rfl
  · rintro (_ | x)
    · simp [zz,rr]
    · simp only [zz,rr]
      split_ifs with h
      · rw [find h]
        constructor
        · intro k; rw [Nat.sub_eq_zero_of_le k]; rfl
        · intro k; by_contra l
          obtain ⟨n,hn⟩ : ∃ n, Nat.find h-x.2 = n+1 := ⟨Nat.find h-x.2-1,by omega⟩
          rw [hn,ts] at k; exact (opow_pos _ omega0_pos).ne' k
      · exact iff_of_false (fun k => h ⟨_,k⟩) pos
  · rintro (_ | x) hx
    · simp [zz] at hx
    · simp only [zz] at hx
      simp only [cc,rr,zero_add]
      split_ifs with h
      · have : ¬ Nat.find h ≤ x.2 := fun k => by rw [(find h).mpr k] at hx; cases hx
        rw [← ts]; congr 1; omega
      · exact (omega0_opow_epsilon 0).symm
  · rintro (_ | x)
    · exact zero_le
    · simp only [rr]; split_ifs
      · exact (lt _).le
      · exact le_rfl
  · rintro ⟨g,cg,hg⟩
    have d : Computable fun c : Code => g (some (Encodable.encode c,0)) := cg.comp (Computable.option_some.comp (Computable.encode.pair (.const 0)))
    refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr ⟨_,d,?_⟩)
    funext c
    rw [hg]
    have out : (∃ m, ended (Encodable.encode c) m = true) ↔ (c.eval 0).Dom := by rw [ended_iff,Denumerable.ofNat_encode]
    rw [← out]
    simp only [rr]
    split_ifs with h
    · exact propext (iff_of_true h (lt _))
    · exact propext (iff_of_false h (lt_irrefl _))

/-! ## φ from closure -/

/-- **φ_i(a) as a least closed point.** -/
theorem phi_least {i a g : O} (pos : 0 < g) (add : ∀ d < g, d+d < g) (cl : ∀ j < i, ∀ d < g, veblen j d < g) (old : ∀ d < a, veblen i d < g) : veblen i a ≤ g := by
  have mul (d : O) (h : d < g) : ∀ n : ℕ, d*n < g := by
    have p : ∀ n : ℕ, d*((2^n : ℕ) : O) < g := by
      intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        have e : ((2^(n+1) : ℕ) : O) = ((2^n : ℕ) : O)+((2^n : ℕ) : O) := by rw [pow_succ,mul_two,Nat.cast_add]
        rw [e,mul_add]; exact add _ ih
    intro n
    exact (mul_le_mul_right (by exact_mod_cast n.lt_two_pow_self.le) d).trans_lt (p n)
  by_cases hi : i = 0
  · subst hi
    simp only [veblen_zero_apply] at old ⊢
    by_cases ha : a = 0
    · subst ha; rw [opow_zero]; exact Order.one_le_iff_pos.mpr pos
    · refine le_of_forall_lt fun x hx => ?_
      obtain ⟨c,hc,n,hn⟩ := (lt_omega0_opow ha).mp hx
      exact hn.trans (mul _ (old c hc) n)
  · have h0 : 0 < i := pos_iff_ne_zero.mpr hi
    have one : 1 < g := by simpa [veblen_zero_apply] using cl 0 h0 0 pos
    have lim : Order.IsSuccLimit g := by
      refine ⟨fun h => absurd (h zero_le) (not_le.mpr pos),fun d h => ?_⟩
      have e : g = d+1 := by simpa using (Order.succ_eq_of_covBy h).symm
      have hd : d < g := h.lt
      have d1 : 1 ≤ d := by rw [e] at one; exact Order.lt_add_one_iff.mp one
      have := add d hd
      exact absurd (this.trans_eq e) (not_lt.mpr (add_le_add le_rfl d1))
    have fix (j : O) (hj : j < i) : veblen j g = g := by
      refine le_antisymm ?_ (right_le_veblen j g)
      exact ((isNormal_veblen j).le_iff_forall_le lim).mpr fun d hd => (cl j hj d hd).le
    obtain ⟨c,rfl⟩ := (mem_range_veblen hi).mpr fix
    refine veblen_le_veblen_iff_right.mpr (le_of_forall_lt fun d hd => ?_)
    exact veblen_lt_veblen_iff_right.mp (old d hd)

/-! ## The rank from the calls -/

section calls
variable {α : Type} (r : α → O) (b i a : α → α)

/-- A single block, given by index j and argument d, that is small beside x. -/
inductive Low (x : α) : α → Prop
  | le {w} : r w ≤ r (a x) → Low x w
  | low {w} : Low x (b w) → r (i w) < r (i x) → Low x (a w) → Low x w
  | same {w} : Low x (b w) → r (i w) ≤ r (i x) → r (a w) < r (a x) → Low x w
  | old {w v} : Low x (b w) → r (b v) = 0 → r (i v) = r (i w) → r (a v) = r (a w) → r v ≠ 0 → r v ≤ r (a x) → Low x w
/-- y is b x, or something of at most this rank, followed by small blocks. -/
inductive Tail (x : α) : α → Prop
  | base {w} : r w ≤ r (b x) → Tail x w
  | low {w} : Tail x (b w) → r (i w) < r (i x) → Low r b i a x (a w) → Tail x w
  | same {w} : Tail x (b w) → r (i w) ≤ r (i x) → r (a w) < r (a x) → Tail x w
  | old {w v} : Tail x (b w) → r (b v) = 0 → r (i v) = r (i w) → r (a v) = r (a w) → r v ≠ 0 → r v ≤ r (a x) → Tail x w

variable {r b i a} {zero : α → Prop} {call : α → α → Prop}
/-- The calls of x reach r (b x) + d. -/
def Reach (r : α → O) (b : α → α) (call : α → α → Prop) (x : α) (d : O) : Prop := ∃ y, call x y ∧ r (b x)+d ≤ r y

/-- **The rank with φ from the calls.** `norm`: the argument is given in normal form, x is not its own argument. -/
theorem phi_rank (up : ∀ x y, call x y → r y < r x) (least : ∀ x o, (∀ y, call x y → r y < o) → r x ≤ o)
    (hz : ∀ x, zero x → r x = 0) (norm : ∀ x, ¬ zero x → r (a x) < veblen (r (i x)) (r (a x)))
    (h1 : ∀ x, ¬ zero x → ∀ y, call x y → Tail r b i a x y)
    (h0 : ∀ x, ¬ zero x → Reach r b call x 0)
    (h2 : ∀ x, ¬ zero x → ∀ d, Reach r b call x d → Reach r b call x (d+d))
    (h3 : ∀ x, ¬ zero x → ∀ d, Reach r b call x d → ∀ j < r (i x), Reach r b call x (veblen j d))
    (h4 : ∀ x, ¬ zero x → ∀ d < r (a x), Reach r b call x (veblen (r (i x)) d)) :
    ∀ x, ¬ zero x → r x = r (b x)+veblen (r (i x)) (r (a x)) := by
  have key : ∀ o : O, ∀ x, r x = o → ¬ zero x → r x = r (b x)+veblen (r (i x)) (r (a x)) := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      rintro x rfl z
      set κ := veblen (r (i x)) (r (a x)) with hκ
      obtain ⟨e,he⟩ : ∃ e, ω^e = κ := veblen_mem_range_opow _ _
      have kp : 0 < κ := veblen_pos
      have na : r (a x) < κ := norm x z
      have sum {p q : O} (hp : p < κ) (hq : q < κ) : p+q < κ := by rw [← he] at *; exact isPrincipal_add_omega0_opow e hp hq
      have sum' {g p q : O} (hp : p < g+κ) (hq : q < κ) : p+q < g+κ := by
        obtain ⟨d,hd,l⟩ := (lt_add_iff kp.ne').mp hp
        exact (add_le_add l le_rfl).trans_lt (by rw [add_assoc]; exact (add_lt_add_iff_left g).mpr (sum hd hq))
      -- blocks
      have B1 {j d : O} (h : j < r (i x)) (k : d < κ) : veblen j d < κ := by
        rw [hκ,veblen_lt_veblen_iff]; exact .inr (.inl ⟨h,k⟩)
      have B2 {j d : O} (h : j ≤ r (i x)) (k : d < r (a x)) : veblen j d < κ :=
        (veblen_left_monotone d h).trans_lt (veblen_lt_veblen_iff_right.mpr k)
      -- lower bound
      have b0 : r (b x) ≤ r x := by obtain ⟨y,hy,l⟩ := h0 x z; rw [add_zero] at l; exact l.trans (up x y hy).le
      have D (d : O) : d < r x-r (b x) ↔ Reach r b call x d := by
        rw [lt_sub]
        constructor
        · intro h
          by_contra n
          refine absurd (least x (r (b x)+d) fun y hy => ?_) (not_le.mpr h)
          by_contra m; exact n ⟨y,hy,not_lt.mp m⟩
        · rintro ⟨y,hy,l⟩; exact l.trans_lt (up x y hy)
      have lo : κ ≤ r x-r (b x) := phi_least ((D 0).mpr (h0 x z)) (fun d h => (D _).mpr (h2 x z d ((D d).mp h)))
        (fun j hj d h => (D _).mpr (h3 x z d ((D d).mp h) j hj)) fun d h => (D _).mpr (h4 x z d h)
      have low : r (b x)+κ ≤ r x := by
        calc r (b x)+κ ≤ r (b x)+(r x-r (b x)) := add_le_add le_rfl lo
          _ = r x := Ordinal.add_sub_cancel_of_le b0
      have ax : r (a x) < r x := na.trans_le (le_add_self.trans low)
      -- the formula for smaller elements
      have F {w} (h : r w < r x) : r w = 0 ∨ r w = r (b w)+veblen (r (i w)) (r (a w)) := by
        by_cases zw : zero w
        · exact .inl (hz w zw)
        · exact .inr (ih _ h w rfl zw)
      have B3 {w v} (e1 : r (b v) = 0) (e2 : r (i v) = r (i w)) (e3 : r (a v) = r (a w)) (vz : r v ≠ 0) (l : r v ≤ r (a x)) : veblen (r (i w)) (r (a w)) < κ := by
        have := (F (l.trans_lt ax)).resolve_left vz
        rw [e1,zero_add,e2,e3] at this
        exact this ▸ l.trans_lt na
      have pb {w} (h : r w = r (b w)+veblen (r (i w)) (r (a w))) (l : r w < r x) : r (b w) < r x := (le_self_add.trans_eq h.symm).trans_lt l
      have pa {w} (h : r w = r (b w)+veblen (r (i w)) (r (a w))) (l : r w < r x) : r (a w) < r x := ((right_le_veblen _ _).trans (le_add_self.trans_eq h.symm)).trans_lt l
      have L : ∀ w, Low r b i a x w → r w < r x → r w < κ := by
        intro w h
        induction h with
        | le h => intro _; exact h.trans_lt na
        | low _ h _ q1 q2 =>
          intro l; rcases F l with e | e
          · rw [e]; exact kp
          · rw [e]; exact sum (q1 (pb e l)) (B1 h (q2 (pa e l)))
        | same _ h k q1 =>
          intro l; rcases F l with e | e
          · rw [e]; exact kp
          · rw [e]; exact sum (q1 (pb e l)) (B2 h k)
        | old _ e1 e2 e3 vz h q1 =>
          intro l; rcases F l with e | e
          · rw [e]; exact kp
          · rw [e]; exact sum (q1 (pb e l)) (B3 e1 e2 e3 vz h)
      have g0 : 0 < r (b x)+κ := kp.trans_le le_add_self
      have U : ∀ w, Tail r b i a x w → r w < r x → r w < r (b x)+κ := by
        intro w h
        induction h with
        | base h => intro _; exact h.trans_lt (lt_add_of_pos_right _ kp)
        | low _ h k q1 =>
          intro l; rcases F l with e | e
          · rw [e]; exact g0
          · rw [e]; exact sum' (q1 (pb e l)) (B1 h (L _ k (pa e l)))
        | same _ h k q1 =>
          intro l; rcases F l with e | e
          · rw [e]; exact g0
          · rw [e]; exact sum' (q1 (pb e l)) (B2 h k)
        | old _ e1 e2 e3 vz h q1 =>
          intro l; rcases F l with e | e
          · rw [e]; exact g0
          · rw [e]; exact sum' (q1 (pb e l)) (B3 e1 e2 e3 vz h)
      exact le_antisymm (least x _ fun y hy => U y (h1 x z y hy) (up x y hy)) low
  exact fun x => key _ x rfl
end calls

end LogicUnity.CrossRepo.RoadTranslatePhi

#print axioms LogicUnity.CrossRepo.RoadTranslatePhi.names_of_maps
#print axioms LogicUnity.CrossRepo.RoadTranslatePhi.own_exponent
#print axioms LogicUnity.CrossRepo.RoadTranslatePhi.phi_least
#print axioms LogicUnity.CrossRepo.RoadTranslatePhi.phi_rank
#print axioms LogicUnity.CrossRepo.RoadTranslatePhi.names_iff_maps

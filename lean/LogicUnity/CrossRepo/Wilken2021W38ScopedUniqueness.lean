import LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure

namespace LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open Ordinal Order
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
open LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure (Deep deep_valid)

noncomputable section

/-- Positive levels use the current enclosing ladder. A low θ atom gets its
base from the fixed scope policy at its own value, and its argument is read
in that selected base. The complete normal term is a list of such atoms. -/
inductive Canon (select : O → O → O) : O → Code → Prop
  | nil (τ : O) : Canon select τ (.hole 0)
  | cons {τ : O} {a : Atom} {r : Code} :
      IsE1 a.base → a.base < ω₁ →
      val a.arg < thetaLimSup (baseΩ a.base) (a.k+1) →
      a.base = (if a.k=0 then select τ a.value else τ) →
      Canon select a.base a.arg → Canon select τ r →
      front r≤a.value → Canon select τ (.sum a.code r)

theorem canon_data {select : O → O → O} {τ : O} {c : Code} (h : Canon select τ c) :
    Deep c ∧ peak c=0 ∧ Normal c := by
  induction h with
  | nil τ => exact ⟨trivial,rfl,.empty⟩
  | @cons τ a r e q d s ac rc f ia ir =>
    exact ⟨⟨⟨e,d,ia.1⟩,ir.1⟩,by simp [peak,Atom.code,ia.2.1,ir.2.1],.add ia.2.2 ir.2.2 f⟩

private theorem encode_injective : Function.Injective encode := by
  intro a b e
  induction a generalizing b with
  | nil => cases b <;> simp_all [encode]
  | cons x a ih =>
    cases b with
    | nil => simp [encode] at e
    | cons y b =>
      have ee := Code.sum.inj e
      have hxy : x=y := by
        cases x
        cases y
        simpa [Atom.code] using ee.1
      rw [hxy,ih ee.2]

theorem normalize_cons_of_normal {a : Atom} {r : Code}
    (h : Normal (.sum a.code r)) (t : Normal r) : Wilken2021W33ResolvedANF.normalize (.sum a.code r)=a::Wilken2021W33ResolvedANF.normalize r := by
  apply encode_injective
  rw [normal_retract h,encode,normal_retract t]

private theorem principal_heads {s : O → O → O} {τ : O} {a b : Atom} {l r : Code}
    (h : Canon s τ (.sum a.code l)) (j : Canon s τ (.sum b.code r))
    (hl : Canon s τ l) (hr : Canon s τ r)
    (e : val (.sum a.code l)=val (.sum b.code r)) : a.value=b.value ∧ val l=val r := by
  have H := canon_data h
  have J := canon_data j
  have S := same_normal_sum_values (deep_valid H.1) (deep_valid J.1) H.2.1 J.2.1 e
  rw [normalize_cons_of_normal H.2.2 (canon_data hl).2.2,
    normalize_cons_of_normal J.2.2 (canon_data hr).2.2] at S
  have eq := (List.cons.inj S).1
  change a.value+val l=b.value+val r at e
  rw [eq] at e
  exact ⟨eq,add_left_cancel e⟩

theorem low_atom_iff {a : Atom} (h : IsE1 a.base) (c : a.base<ω₁)
    (d : val a.arg<thetaLimSup (baseΩ a.base) (a.k+1)) :
    a.value<ω₁ ↔ a.k=0 := by
  have L := baseLadder h
  have aΩ : baseΩ a.base 1=ω₁ := (baseΩ_succ_of_lt_omega1 c 0).trans stdΩ_one
  constructor
  · intro sm
    by_contra ne
    have hi : baseΩ a.base 1≤a.value :=
      (L.strictMono.monotone (by omega)).trans (Omega_le_thetaLim L _ _)
    rw [aΩ] at hi
    exact sm.not_ge hi
  · intro z
    have lt := thetaLim_lt L d
    change a.value < baseΩ a.base (a.k+1) at lt
    rwa [z,zero_add,aΩ] at lt

private theorem matching_tags {s : O → O → O} {τ : O} {a b : Atom}
    (ea : IsE1 a.base) (ca : a.base<ω₁) (da : val a.arg<thetaLimSup (baseΩ a.base) (a.k+1))
    (sa : a.base=(if a.k=0 then s τ a.value else τ))
    (eb : IsE1 b.base) (cb : b.base<ω₁) (db : val b.arg<thetaLimSup (baseΩ b.base) (b.k+1))
    (sb : b.base=(if b.k=0 then s τ b.value else τ))
    (eq : a.value=b.value) : a.base=b.base ∧ a.k=b.k ∧ val a.arg=val b.arg := by
  have k := (low_atom_iff ea ca da).symm.trans ((eq ▸ Iff.rfl : a.value<ω₁ ↔ b.value<ω₁).trans
    (low_atom_iff eb cb db))
  have h : a.base=b.base := by
    by_cases z : a.k=0
    · rw [sa,sb,if_pos z,if_pos (k.1 z),eq]
    · rw [sa,sb,if_neg z,if_neg (mt k.2 z)]
  have d' : val b.arg<thetaLimSup (baseΩ a.base) (b.k+1) := h.symm ▸ db
  have q : thetaLim (baseΩ a.base) a.k (val a.arg)=thetaLim (baseΩ a.base) b.k (val b.arg) := by
    change thetaLim (baseΩ a.base) a.k (val a.arg)=thetaLim (baseΩ b.base) b.k (val b.arg) at eq
    exact eq.trans (congrArg (fun x => thetaLim (baseΩ x) b.k (val b.arg)) h.symm)
  exact ⟨h,thetaLim_inj (baseLadder ea) da d' q⟩

/-- A given ordinal admits at most one fully resolved normal code in a fixed
deterministic base scope. In particular, length no longer depends on parse. -/
theorem canon_unique {select : O → O → O} {τ : O} {c d : Code}
    (h : Canon select τ c) (j : Canon select τ d) (e : val c=val d) : c=d := by
  induction h generalizing d with
  | nil τ =>
    cases j with
    | nil => rfl
    | @cons τ b r eb cb db sb jb jr f =>
      have p : 0<b.value := thetaLim_pos (baseLadder eb) _ _
      have q : 0<val (.sum b.code r) := p.trans_le le_self_add
      exact (q.ne' e.symm).elim
  | @cons τ a l ea ca da sa ha hl fl ia il =>
    have h := Canon.cons ea ca da sa ha hl fl
    cases j with
    | nil =>
      have p : 0<a.value := thetaLim_pos (baseLadder ea) _ _
      have q : 0<val (.sum a.code l) := p.trans_le le_self_add
      exact (q.ne' e).elim
    | @cons τ b r eb cb db sb jb jr fr =>
      have j := Canon.cons eb cb db sb jb jr fr
      obtain ⟨eq,eqr⟩ := principal_heads h j hl jr e
      obtain ⟨bs,ks,cs⟩ := matching_tags ea ca da sa eb cb db sb eq
      have arg_eq : a.arg=b.arg := ia (bs.symm ▸ jb) cs
      have rest_eq : l=r := il jr eqr
      have ab : a=b := by
        cases a
        cases b
        simp only [Atom.mk.injEq]
        exact ⟨bs,ks,arg_eq⟩
      rw [ab,rest_eq]

theorem canon_length_unique {select : O → O → O} {τ : O} {c d : Code}
    (h : Canon select τ c) (j : Canon select τ d) (e : val c=val d) :
    termLength c=termLength d := congrArg termLength (canon_unique h j e)

private theorem canon_change_policy {select select' : O → O → O} {τ : O} {c : Code}
    (h : Canon select τ c) (e : ∀ t x, select t x=select' t x) : Canon select' τ c := by
  induction h with
  | nil τ => exact .nil τ
  | cons ha hc hd hs _ _ hfront ia ir =>
    exact .cons ha hc hd (by simp only [←e]; exact hs) ia ir hfront

/-- A canonical size function once existence in the chosen scope has been
supplied. Its value does not depend on any choices of witnesses. -/
def scopedLength (select : O → O → O) (τ x : O) : ℕ :=
  if h : ∃ c, Canon select τ c ∧ val c=x then termLength h.choose else 0

theorem scopedLength_eq {select : O → O → O} {τ : O} {c : Code} (h : Canon select τ c) :
    scopedLength select τ (val c)=termLength c := by
  have p : ∃ d, Canon select τ d ∧ val d=val c := ⟨c,h,rfl⟩
  rw [scopedLength,dif_pos p]
  exact canon_length_unique p.choose_spec.1 h p.choose_spec.2

end
end LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness


#print axioms LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness.canon_data
#print axioms LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness.canon_unique
#print axioms LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness.canon_length_unique
#print axioms LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness.scopedLength_eq

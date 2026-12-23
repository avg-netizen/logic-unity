import LogicUnity.CrossRepo.RoadCrossRootBasesTerm
/-!
# Products and powers of terms
-/
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace Te
variable {ι : Type} [LinearOrder ι] {κ : ι → O} [hm : Fact (StrictMono κ)]

/-- The term of 1. -/
def one : Te ι := pow z
theorem one_spec : Nf κ (one : Te ι) ∧ val κ (one : Te ι) = 1 := by
  obtain ⟨a,b⟩ := pow_spec (κ:=κ) (e:=(z : Te ι)) trivial
  exact ⟨a,by rw [one,b]; simp [val]⟩

/-- t·s for a positive t. -/
def mulGo (t : Te ι) : Te ι → Te ι
  | z => z
  | pw e r => add (mulPow t e) (mulGo t r)
  | ep f r => add (mulPow t (ep f z)) (mulGo t r)

def mulT (t s : Te ι) : Te ι := if t = z then z else mulGo t s

theorem mulGo_spec {t : Te ι} (h : Nf κ t) (p : 0 < val κ t) : ∀ {s : Te ι}, Nf κ s →
    Nf κ (mulGo t s) ∧ val κ (mulGo t s) = val κ t * val κ s
  | z,_ => ⟨trivial,by simp [mulGo,val]⟩
  | pw e r,k => by
    obtain ⟨a,b⟩ := mulPow_spec h k.1 p
    obtain ⟨c,d⟩ := mulGo_spec h p k.2.1
    obtain ⟨u,v⟩ := add_spec a c
    exact ⟨u,by rw [mulGo,v,b,d,val,mul_add]⟩
  | ep f r,k => by
    obtain ⟨a,b⟩ := mulPow_spec h (nf_atom f) p
    obtain ⟨c,d⟩ := mulGo_spec h p k.1
    obtain ⟨u,v⟩ := add_spec a c
    exact ⟨u,by rw [mulGo,v,b,d,val_atom,eps_fix,val,mul_add]⟩

theorem mulT_spec {t s : Te ι} (h : Nf κ t) (k : Nf κ s) :
    Nf κ (mulT t s) ∧ val κ (mulT t s) = val κ t * val κ s := by
  unfold mulT
  split_ifs with c
  · subst c; exact ⟨trivial,by simp [val]⟩
  · exact mulGo_spec h (pos_iff_ne_zero.mpr fun e => c (val_eq_zero e)) k

theorem succ_absorb {a : O} (p : 0 < a) {y : O} (q : 0 < y) : (a+1)*(ω:O)^y = a*ω^y := by
  have e : (ω:O)^y = ω*ω^(y-1) := by
    rw [←opow_one_add,Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr q)]
  have w : (a+1)*ω = a*ω := by
    refine le_antisymm ?_ (mul_le_mul_left le_self_add _)
    calc (a+1)*ω ≤ (a*2)*ω := mul_le_mul_left (by
            rw [show (2:O) = 1+1 by norm_num,mul_add,mul_one]
            exact add_le_add_right (Order.one_le_iff_pos.mpr p) _) _
      _ = a*ω := by rw [mul_assoc]; congr 1; exact_mod_cast Ordinal.natCast_mul_omega0 (n:=2) (by norm_num)
  rw [e,←mul_assoc,←mul_assoc,w]

/-- The power with an exponent ω^y, y > 0, over a base with leading exponent a > 0. -/
theorem opow_lead {x a y : O} (lo : (ω:O)^a ≤ x) (hi : x < (ω:O)^(a+1)) (p : 0 < a) (q : 0 < y) :
    x^((ω:O)^y) = ω^(a*ω^y) := by
  refine le_antisymm ?_ ?_
  · calc x^((ω:O)^y) ≤ ((ω:O)^(a+1))^((ω:O)^y) := opow_le_opow_left _ hi.le
      _ = _ := by rw [←opow_mul,succ_absorb p q]
  · rw [opow_mul]; exact opow_le_opow_left _ lo

theorem finite_opow {x y : O} (lo : 1 < x) (hi : x < ω) : x^((ω:O)^(1+y)) = ω^((ω:O)^y) := by
  obtain ⟨n,rfl⟩ := lt_omega0.mp hi
  have : (n:O)^(ω:O) = ω := Ordinal.natCast_opow_omega0 (by exact_mod_cast lo)
  rw [opow_add,opow_one,opow_mul,this]

/-- t^(ω^e) for t > 1. -/
def powStep (t e : Te ι) : Te ι :=
  if e = z then t else
  if lead t = z then pow (pow (sub e one)) else pow (mulPow (lead t) e)

theorem powStep_spec {t e : Te ι} (h : Nf κ t) (k : Nf κ e) (p : 1 < val κ t) :
    Nf κ (powStep t e) ∧ val κ (powStep t e) = val κ t^((ω:O)^val κ e) := by
  obtain ⟨nl,lo,hi⟩ := lead_spec h (zero_lt_one.trans p)
  unfold powStep
  split_ifs with c d
  · subst c; exact ⟨h,by simp [val]⟩
  · have pe : 0 < val κ e := pos_iff_ne_zero.mpr fun w => c (val_eq_zero w)
    obtain ⟨n1,v1⟩ := one_spec (κ:=κ)
    obtain ⟨a,b⟩ := sub_spec k n1 (by rw [v1]; exact Order.one_le_iff_pos.mpr pe)
    obtain ⟨u,v⟩ := pow_spec a
    obtain ⟨u',v'⟩ := pow_spec u
    refine ⟨u',?_⟩
    rw [d] at hi
    rw [v1] at b
    rw [v',v,←b,finite_opow p (by simpa [val] using hi)]
  · have pe : 0 < val κ e := pos_iff_ne_zero.mpr fun w => c (val_eq_zero w)
    have pl : 0 < val κ (lead t) := pos_iff_ne_zero.mpr fun w => d (val_eq_zero w)
    obtain ⟨a,b⟩ := mulPow_spec nl k pl
    obtain ⟨u,v⟩ := pow_spec a
    exact ⟨u,by rw [v,b,opow_lead lo hi pl pe]⟩

def powGo (t : Te ι) : Te ι → Te ι
  | z => one
  | pw e r => mulT (powStep t e) (powGo t r)
  | ep f r => mulT (powStep t (ep f z)) (powGo t r)

/-- t^s. -/
def opowT (t s : Te ι) : Te ι :=
  if s = z then one else if t = z then z else if t = one then one else powGo t s

theorem powGo_spec {t : Te ι} (h : Nf κ t) (p : 1 < val κ t) : ∀ {s : Te ι}, Nf κ s →
    Nf κ (powGo t s) ∧ val κ (powGo t s) = val κ t^val κ s
  | z,_ => ⟨one_spec.1,by rw [powGo,one_spec.2]; simp [val]⟩
  | pw e r,k => by
    obtain ⟨a,b⟩ := powStep_spec h k.1 p
    obtain ⟨c,d⟩ := powGo_spec h p k.2.1
    obtain ⟨u,v⟩ := mulT_spec a c
    exact ⟨u,by rw [powGo,v,b,d,val,opow_add]⟩
  | ep f r,k => by
    obtain ⟨a,b⟩ := powStep_spec h (nf_atom f) p
    obtain ⟨c,d⟩ := powGo_spec h p k.1
    obtain ⟨u,v⟩ := mulT_spec a c
    exact ⟨u,by rw [powGo,v,b,d,val_atom,eps_fix,val,opow_add]⟩

theorem opowT_spec {t s : Te ι} (h : Nf κ t) (k : Nf κ s) :
    Nf κ (opowT t s) ∧ val κ (opowT t s) = val κ t^val κ s := by
  obtain ⟨n1,v1⟩ := one_spec (κ:=κ) (ι:=ι)
  unfold opowT
  split_ifs with a b c
  · subst a; exact ⟨n1,by rw [v1]; simp [val]⟩
  · subst b
    have : val κ s ≠ 0 := fun e => a (val_eq_zero e)
    exact ⟨trivial,by simp only [val]; rw [zero_opow this]⟩
  · subst c; exact ⟨n1,by rw [v1,one_opow]⟩
  · refine powGo_spec h (lt_of_le_of_ne ?_ fun e => c (val_inj h n1 (by rw [v1,←e]))) k
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun e => b (val_eq_zero e))

end Te
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.mulT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.opowT_spec

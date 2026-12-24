from mk import *
SK=HEAD.replace("open Rel Cert","open MainCoit (Stage clubs ClubIn)\nopen Rel Str Cert")
def cv(m):
    m=m.replace("Omc.lims ","").replace("(hE : Omc (typeLT A))","(hE : Order.IsSuccLimit (typeLT A))").replace("(hE' : Omc (typeLT B))","(hE' : Order.IsSuccLimit (typeLT B))")
    m=m.replace("(hL : Lims (typeLT A))","(hL : Order.IsSuccLimit (typeLT A))")
    m=m.replace("hE.lims","hE").replace("hE'.lims","hE'").replace("hE.limit (pos_type c)","hE")
    m=m.replace("Omc δ'","Order.IsSuccLimit δ'").replace("Cld.pt","Ale.pt")
    m=m.replace(" with ω·δ' = δ'"," for a limit δ'").replace("ω·δ' = δ'","δ' a limit").replace("ω·δ = δ","δ a limit").replace("ω·ε = ε","ε a limit")
    return m
def body(n,a):
    s=rd(n); return cv(s[s.index(a):s.index("end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld")].rstrip()+'\n')
# Iter
m=body('CldIter',"variable {A : Type u}")
m=rep(m,"(hE.succ_lt hd)" if "(hE.succ_lt hd)" in m else "((hE).succ_lt hd)","(hE.succ_lt hd)")
d=rd('DirIter'); k=d.index("theorem small_iter"); k0=max(d.rfind("/--",0,k),d.rfind("\n\n",0,k)); sm=cv(d[k0:d.index("\n\n",k)])+"\n\n"
sm=sm.replace("  classical\n","  classical\n",1)
i0=m.index("/-- κ as an element"); m=m[:i0]+"\nomit [WellFoundedLT A] in\n".replace("\nomit [WellFoundedLT A] in\n","")+sm.strip()+"\n\n"+m[i0:]
i=m.index("/-- **The form of a well-founded iterate**"); 
m2=m[i:]
m2=rep(m2,"(e (cst hE H I (kp V c))).1 = κ'.toZFSet := by","(e (cst hE H I (kp V c))).1 = κ'.toZFSet ∧\n      ∃ f : Ordinal.{u} → Ordinal.{u}, f (place c) = κ' ∧ (∀ x, ∀ hx : x < typeLT A, f x < δ' ∧ (e (cst hE H I (od V hx))).1 = (f x).toZFSet ∧ ∀ n : ℕ, f (x + n) = f x + n) ∧ ∀ x < δ', ∃ y < typeLT A, x < f y := by")
m2=rep(m2,"obtain ⟨δ', κ', h1, h2, h3, h4, h5⟩ := image_normal hE hj (typein_lt_type _ c)","have hω : ω < typeLT A := (omega_lt hE H).trans (typein_lt_type _ c)\n  obtain ⟨δ', κ', h1, h2, h3, h4, h5, f, h6, h7⟩ := image_normal hE hω hj (typein_lt_type _ c)")
m2=rep(m2,"(coll_big wf' ext).symm, h4⟩\n","(coll_big wf' ext).symm, h4, f, ?_, fun x hx => ⟨(h6 x hx).1, (h6 x hx).2.1, fun n => ?_⟩, h7⟩\n  rotate_left\n  · exact Ordinal.toZFSet_injective ((h6 _ (typein_lt_type _ c)).2.1.symm.trans h4)\n  · obtain ⟨l, k⟩ := image_add hE hj hx (h6 x hx).2.1 n\n    exact Ordinal.toZFSet_injective ((h6 _ l).2.1.symm.trans k)\n")
m2=rep(m2,"⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -⟩","⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -, -⟩")
extra='''
/-- **The length κ + ω is kept**: if δ = κ + ω, then δ' = κ' + ω for each structure as in `iterate_map`. -/
theorem length_add {δ δ' κ κ' : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}} (e : δ = κ + ω) (h0 : f κ = κ') (h1 : ∀ x < δ, f x < δ' ∧ ∀ n : ℕ, f (x + n) = f x + n) (h2 : ∀ x < δ', ∃ y < δ, x < f y)
    (mono : ∀ x y, x < y → y < δ → f x < f y) : δ' = κ' + ω := by
  subst e
  have κδ : κ < κ + ω := lt_add_of_pos_right _ omega0_pos
  have L : Order.IsSuccLimit (κ' + ω) := isSuccLimit_add _ isSuccLimit_omega0
  refine le_antisymm (le_of_forall_lt fun x hx => ?_) (le_of_forall_lt fun x hx => ?_)
  · obtain ⟨y, hy, l⟩ := h2 x hx
    obtain ⟨n, hn⟩ : ∃ n : ℕ, y < κ + n := by
      rcases lt_or_ge y κ with q | q
      · exact ⟨0, by simpa using q⟩
      · obtain ⟨z, rfl⟩ := exists_add_of_le q
        obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ).mp hy)
        exact ⟨n+1, (add_lt_add_iff_left κ).mpr (by exact_mod_cast Nat.lt_succ_self n)⟩
    have := mono y _ hn ((add_lt_add_iff_left κ).mpr (natCast_lt_omega0 n))
    rw [(h1 κ κδ).2 n, h0] at this
    exact (l.trans this).trans ((add_lt_add_iff_left κ').mpr (natCast_lt_omega0 n))
  · rcases lt_or_ge x κ' with q | q
    · exact q.trans (h0 ▸ (h1 κ κδ).1)
    · obtain ⟨z, rfl⟩ := exists_add_of_le q
      obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ').mp hx)
      rw [← h0, ← (h1 κ κδ).2 n]; exact (h1 _ ((add_lt_add_iff_left κ).mpr (natCast_lt_omega0 n))).1
'''
doc='''import AleLos

/-!
# Well-founded iterates are levels, for each limit δ

`iterate_level`: **if the iterate of (L_δ[V], ∈, V) along I is well-founded, it is isomorphic to (L_δ'[V'], ∈, V')**, δ' ≥ δ, δ' is a limit and V' is normal on some κ' < δ' for the sets and
functions in L_δ'[V']. `iterate_map` gives also the map on ordinals: it is cofinal in δ' and keeps finite steps, and so δ = κ + ω gives δ' = κ' + ω (`length_add`).
The proofs are those of `CoitDirIter`, with `los` and `image_normal` for each limit δ.
-/

'''
open('AleIter.lean','w').write(doc+HEAD+m[:i]+m2+extra+TAIL)
# Theta
m=body('CldTheta',"section Below")
a=m.index("theorem regr_mem"); b=m.index("section Theta"); m=m[:a]+m[b:]
m=rep(m,"    (Q := fun _ v => v 0 ∈ (place c).toZFSet ∧ v 1 = v 0 ∨ ¬ v 0 ∈ (place c).toZFSet ∧ v 1 = (place x₀.1).toZFSet) (fun b hb _ => ?_) fun b _ _ t y _ => ?_","    (Q := fun v => v 0 ∈ (place c).toZFSet ∧ v 1 = v 0 ∨ ¬ v 0 ∈ (place c).toZFSet ∧ v 1 = (place x₀.1).toZFSet) ?_ fun t y _ => ?_")
a=m.index("  · have m : (place c).toZFSet ∈ Lev V b"); b=m.index("  · change f t ∈ (place c).toZFSet ∧ y = f t")
m=m[:a]+'''  · haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
    have m1 : (place c).toZFSet ∈ Lev V (typeLT A) := kap_mem
    have m2 : (place x₀.1).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ x₀.1)
    bq
'''+m[b:]
m=rep(m,"hf.re hE _⟩) (Q := fun v => v 0 ∈ v 1) fun b => Dl.mem 0 1","SFun.re hE hf _⟩) (Q := fun v => v 0 ∈ v 1) (haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hE⟩; bq_mem vb vb)")
m=rep(m,"⟨δ', κ', V', e, h1, h2, h3, hV, h4, h5, h6, h7⟩ := iterate_map","⟨δ', κ', V', e, h1, h2, h3, hV, h4, h5, h6, h7, f₀, f1, f2, f3⟩ := iterate_map")
m=rep(m,"have LE := h1.limit","have LE := h1")
m=rep(m,"RL.sec hE hR","RL.sec hE hR")
m=rep(m,"NormalAt (clubZ θ) θ.ord δ' ∧ Nonempty (Str.Iso (dS hE H (Stage θ)) (levZ (clubZ θ) δ')) := by","NormalAt (clubZ θ) θ.ord δ' ∧ Nonempty (Str.Iso (dS hE H (Stage θ)) (levZ (clubZ θ) δ')) ∧\n      (typeLT A = place c + ω → δ' = θ.ord + ω) := by")
m=rep(m,"fun p => (h6 p).trans (agree _ (e p).2)⟩⟩⟩","fun p => (h6 p).trans (agree _ (e p).2)⟩⟩, fun q => ?_⟩\n  rotate_left\n  · refine length_add q f1 (fun x hx => ⟨(f2 x hx).1, (f2 x hx).2.2⟩) f3 fun x y l hy => ?_\n    have := (h5 _ _).mp (show mem hE H (Stage θ) (cst hE H _ (od V (l.trans hy))) (cst hE H _ (od V hy)) from ae_of_forall _ fun _ => zmem.mpr l)\n    rw [(f2 x (l.trans hy)).2.1, (f2 y hy).2.1] at this\n    exact zmem.mp this")
m=rep(m,"⟨E, -, -, -, -, ⟨i⟩⟩","⟨E, -, -, -, -, ⟨i⟩, -⟩"); m=rep(m,"⟨E', -, -, -, -, ⟨i'⟩⟩","⟨E', -, -, -, -, ⟨i'⟩, -⟩")
m=rep(m,"h4.normal f","h4.normal f"); m=rep(m,"regr_mem","Cld.regr_mem")
doc='''import AleIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp

/-!
# Comparison of two structures L_δ[V], for each limit δ

`theta_level`: **θ is regular and uncountable, the structure has fewer than θ functions on κ (for example |δ| < θ), and the iterate along θ is well-founded. Then it is isomorphic to
(L_δ'[C_θ], ∈, C_θ)**, δ' > θ a limit, where C_θ is the family of the subsets of θ that contain a club; if δ = κ + ω then δ' = θ + ω. `theta_compare`: so of two such iterates along the same θ one
is an initial part of the other one. The proofs are those of `CoitDirTheta`.
-/

'''
open('AleTheta.lean','w').write(doc+SK.replace("open Rel Str Cert","open Rel Cert")+m+TAIL)
# Step
m=body('CldStep',"section Step")
fun='''/-! ### Functions -/

section Functions
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ} (hL : Order.IsSuccLimit (typeLT A))
include hL

theorem kap_lev : (place c).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ c)

/-- **Separation.** -/
theorem sep_fun {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {B : (Fin n → Iio c) → ZFSet.{u}} (hB : SFun V B)
    {R : ∀ S : Str.{u+1}, (Fin (k+1) → S.M) → Prop} (hR : Bd (k+1) R) :
    ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧ ∀ s z, z ∈ g s ↔ z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  refine ⟨fun s => ZFSet.sep (fun z => R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u})) (B s), ?_, fun s z => ZFSet.mem_sep⟩
  have hG : ∀ i, SFun V ((Fin.snoc F B : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u}) i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact hB
    · rw [Fin.snoc_castSucc]; exact hF i
  have h := sfun_bf hL hG (g := fun v => ZFSet.sep (fun z => R (ZV V) (Fin.snoc (fun i : Fin k => v i.castSucc) z : Fin (k+1) → ZFSet.{u})) (v (Fin.last k)))
    (.sep (Q := fun v z => R (ZV V) (Fin.snoc (fun i : Fin k => v i.castSucc) z : Fin (k+1) → ZFSet.{u})) (.vr _) ((Bq.bd hR).sn (F := fun i v => v i.castSucc.castSucc) (fun i => .vr _) (.vr _)))
  simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h

/-- **The graph in the last coordinate.** -/
theorem graph_fun {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧
    ∀ t z, z ∈ g t ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn t x)) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨g, hg, e⟩ := (sfun_iff hL).mp hf
  let h (y x : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair x (g (ztup (Fin.snoc (fun i => cd n i y) x : Fin (n+1) → ZFSet.{u})))
  have hh : BF V (typeLT A) 2 fun v => h (v 0) (v 1) := .pair vb (hg.one (bf_sn hL))
  refine ⟨fun t => im (h (otup (pl c t))) (place c).toZFSet, ?_, fun t z => ?_⟩
  · exact sfun_bf hL (k := 1) (F := fun _ s => otup (pl c s)) (fun _ => sfun_tupl hL n) (g := fun v => im (h (v 0)) (place c).toZFSet) (.im (h := fun v => h (v 0)) (.cst kap_mem) hh)
  · rw [mem_im]
    have k (x : Iio c) : h (otup (pl c t)) (place x.1).toZFSet = ZFSet.pair (place x.1).toZFSet (f (sn t x)) := by
      change ZFSet.pair _ (g _) = _
      rw [otup_sn hL, e]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      exact ⟨x, k x⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, mem_kap.mpr ⟨x, rfl⟩, (k x).symm⟩
end Functions

'''
import re
m=m.replace("hf.re hE","SFun.re hE hf").replace("(hf i).re hE","SFun.re hE (hf i)").replace("SFun.re hE hf Fin.castSucc","SFun.re hE hf Fin.castSucc")
m=rep(m,"fun b => φ.dl b","(haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hE⟩; Bq.fm φ)")
m=rep(m,"⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -⟩","⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -, -⟩")
m=rep(m,"⟨E, -, -, -, -, ⟨i⟩⟩","⟨E, -, -, -, -, ⟨i⟩, -⟩"); m=rep(m,"⟨E', -, -, -, -, ⟨i'⟩⟩","⟨E', -, -, -, -, ⟨i'⟩, -⟩")
m=rep(m,"⟨δ', h1, h2, h3, h4, ⟨k⟩⟩ := theta_level","⟨δ', h1, h2, h3, h4, ⟨k⟩, h5⟩ := theta_level")
m=rep(m,"exact ⟨δ', h1, h2, h3, h4, ⟨i.symm.trans k⟩⟩","exact ⟨δ', h1, h2, h3, h4, ⟨i.symm.trans k⟩, h5⟩")
m=rep(m,"Nonempty (Iso N (levZ (clubZ θ) δ')) := by","Nonempty (Iso N (levZ (clubZ θ) δ')) ∧\n      (typeLT A = place c + ω → δ' = θ.ord + ω) := by")
doc='''import AleTheta

/-!
# The iterates are iterated ultrapowers, for each limit δ

`iter_iterOf`: the iterate along W is the iterated ultrapower of (L_δ[V], ∈, V) along W with functions in L_δ[V], in the sense of `IterOf`. `ultrapower_level`: **a well-founded iterated
ultrapower is a level (L_δ'[V'], ∈, V')** with δ' a limit. `ultrapower_theta`: along a regular θ > |δ| it is (L_δ'[C_θ], ∈, C_θ); for δ = κ + ω it is L_{θ+ω}[C_θ]. `compare_theta`: **two iterated
ultrapowers along the same θ are comparable.** The proofs are those of `CoitDirStep`; `sep_fun` and `graph_fun` come from `BF`.
-/

'''
open('AleStep.lean','w').write(doc+SK+fun+m+TAIL)

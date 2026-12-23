import re
s=open('raw.lean').read()
hdr='''import BasesZeta
import LogicUnity.CrossRepo.RoadCrossRootComposeRPlace
import LogicUnity.CrossRepo.DotCrossRootGapAll
set_option linter.unusedSectionVars false
/-!
# Terms over any strictly increasing family of epsilon numbers, and their literal blocks

The terms of `ComposeRTerm`, `ComposeRTape` and `ComposeRPlace` have the epsilon numbers `ε_f`, f a note, as
atoms. Here the atoms are any linearly ordered family `κ f` of indices, with blocks `π f` of rank `ε_(κ f)`.
No completeness of the family is used. The arithmetic part follows the old modules line by line.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial PointerCover.Stack
open scoped Ordinal
private abbrev O := Ordinal.{0}

'''
# explicit parameters of definitions
def sig(name,par):
    global s
    s=re.sub(r'(?m)^((?:noncomputable )?(?:def|structure) '+name+r')(?= )',r'\1 '+par,s)
K='(κ : ι → O)'; Pp='(π : ι → Pat)'
for n in ['val','Nf','Zone','bv','tv','Loc']: sig(n,K)
for n in ['tow','pT','pTape','sT']: sig(n,Pp)
sig('Lib',K+' '+Pp)
s=s.replace('namespace Te\n','''namespace Te
export LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head climb layer_nil lift4 product_assoc copies_step)
variable {ι : Type} [LinearOrder ι] {κ : ι → O} {π : ι → Pat}
''',1)
# drop lemmas exported from Tm
def drop(start):
    global s
    i=s.index(start); j=s.index('\n\n',i); s=s[:i]+s[j+2:]
for t in ['theorem eps_fix','theorem lt_by_head','theorem climb','theorem layer_nil']: drop(t)
# monotone
s=s.replace('theorem eps_lt','variable [hm : Fact (StrictMono κ)]\n\ntheorem eps_lt',1)
s=s.replace('  base_step.normal.strictMono.lt_iff_lt\n\ntheorem vsEps','  base_step.normal.strictMono.lt_iff_lt.trans hm.out.lt_iff_lt\n\ntheorem vsEps',1)
s=s.replace('(show f ≤ k from one p.1 q.2) (show k ≤ f from one q.1 p.2)','(hm.out.le_iff_le.mp (one p.1 q.2)) (hm.out.le_iff_le.mp (one q.1 p.2))')
s=s.replace('noncomputable def bv','''def bot (π : ι → Pat) : Option ι → Pat
  | none => atomRows
  | some f => π f

/-- The blocks of the atoms. -/
def Good (κ : ι → O) (π : ι → Pat) : Prop := ∀ f, Block (π f) (ε_ (κ f))

noncomputable def bv''',1)
s=s.replace('(h : Low g) :','(h : Good κ π) :')
s=s.replace('exact (eps_base h).1','exact h f')
s=s.replace('(l : val κ e < powerLimit)','(l : Good κ π)').replace('(low_top h l)','l')
s=s.replace('  rw [eT,(add_spec a c).2,d,b]\n\ntheorem tv_pos (g : Option ι) (n : ℕ) : 0 < tv κ g n := by\n  rw [←(eT_spec g n).2]','  rw [eT,(add_spec a c).2,d,b]\n\ntheorem tv_pos (g : Option ι) (n : ℕ) : 0 < tv κ g n := by\n  rw [←(eT_spec (κ:=κ) g n).2]')
s=s.replace('rw [←(eT_spec g n).2]; exact opow_pos','rw [←(eT_spec (κ:=κ) g n).2]; exact opow_pos')
s=s.replace('theorem bot_front (g : Option ι)','theorem bot_front (ok : Good κ π) (g : Option ι)').replace('exact epsilonBody_front _','exact DotCrossRootGapEmit.block_fronted (ok f) (pos_of_eps (ok f))')
s=s.replace('theorem tow_pos (g : Option ι)','theorem tow_pos (ok : Good κ π) (g : Option ι)').replace('List.IsPrefix.length_le (bot_front g)','List.IsPrefix.length_le (bot_front ok g)')
s=s.replace('(tow_pos g n)','(tow_pos h g n)').replace('(findN (top e) e (sz e) 0)).opow b (tow_pos _ _)','(findN (top e) e (sz e) 0)).opow b (tow_pos l (top e) _)').replace('(tow_block l (findN','(tow_block (g:=top e) l (findN')
s=s.replace('theorem bot_front','''theorem pos_of_eps {U : Pat} {o : O} (h : Block U (ε_ o)) : 0 < U.length := by
  by_contra! bad
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
  exact (one_lt_omega0.trans (omega0_lt_epsilon o)).ne' (hasRankRaw_unique h.rank unit.rank)

theorem bot_front''',1)
s=s.replace('theorem sT_atom (f : ι) :','theorem sT_atom (κ : ι → O) [Fact (StrictMono κ)] (f : ι) :').replace('rw [sT_atom]','rw [sT_atom κ]')
i=s.index('theorem pTape_block'); j=s.index('structure Lib')
s=s[:i]+'''theorem pTape_block (l : Good κ π) : ∀ {t : Te ι}, Nf κ t → Block (pTape π t) (ω^val κ t) := by
  suffices ∀ k {t : Te ι}, sz t ≤ k → Nf κ t → Block (pTape π t) (ω^val κ t) from
    fun {_} h => this _ le_rfl h
  intro k
  induction k with
  | zero =>
    intro t s h
    cases t with
    | z => rw [val,opow_zero]; exact unit
    | pw e r => simp [sz] at s
    | ep f r => simp [sz] at s
  | succ k ih =>
    intro t s h
    cases t with
    | z => rw [val,opow_zero]; exact unit
    | ep f r =>
      simp only [sz] at s
      have b := ih (by omega) h.1
      have c := (bot_block (g:=some f) l).mul b
      rw [bv,←opow_add] at c
      have e := pTape_cons (π:=π) (e:=ep f z) (r:=r) h (nf_atom f)
      rw [sT_atom κ] at e
      rw [show ep f r = cons (ep f z) r from rfl,e]
      exact c
    | pw e r =>
      simp only [sz] at s
      have b := ih (by omega) h.2.1
      have w := loc_find h.1
      obtain ⟨n₀,v⟩ := sub_spec h.1 (eT_spec _ _).1 w.1
      have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
      have c := (sT_block h.1 l (ih (by omega) n₀)).mul b
      rw [←opow_add] at c
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      rw [←q,pTape_cons (q ▸ h) h.1,val_cons]
      exact c

'''+s[j:]
s=s.rstrip()+'''

/-- Cuts below a layer over a base. -/
theorem layer_cuts (ok : Good κ π) {g : Option ι} {n : ℕ} (lib : Lib κ π (tow π g n) (tv κ g n))
    {s : Te ι} (ns : Nf κ s) (hy : val κ s ≤ tv κ g n) {V : Pat} (q : Lib κ π V (val κ s)) :
    ∀ ⦃t⦄, Nf κ t → val κ t < tv κ g n*ω^val κ s →
      InPlace (layer 1 (tow π g n) V) (Calc.initial (pTape π t)) := by
  have l := tow_pos ok g n
  generalize hv : val κ s = y at *
  induction y using WellFoundedLT.induction generalizing V s with
  | ind y ih =>
    intro t h v
    rcases eq_or_ne y 0 with rfl|nz
    · have a := q.block
      rw [opow_zero] at a
      have e : V = [] := by
        by_contra c
        exact lt_irrefl _ (a.large (List.length_pos_iff.mpr c))
      rw [e,layer_nil]
      exact lib.cuts h (by simpa using v)
    -- a smaller exponent whose finite multiples exceed `t`
    obtain ⟨nT,vT⟩ := eT_spec (κ:=κ) g n
    have pick : ∃ r, Nf κ r ∧ val κ r < y ∧ ∃ k : ℕ, val κ t < tv κ g n*ω^val κ r*(k:O) := by
      rcases eq_or_ne (val κ t) 0 with tz|tz
      · refine ⟨z,trivial,pos_iff_ne_zero.mpr nz,1,?_⟩
        rw [tz]; simpa [val] using tv_pos (κ:=κ) g n
      obtain ⟨nl,lo,hi⟩ := lead_spec h (pos_iff_ne_zero.mpr tz)
      rw [←vT,←opow_add] at v
      have le := (opow_lt_opow_iff_right one_lt_omega0).mp (lo.trans_lt v)
      rcases lt_or_ge (val κ (lead t)) (val κ (eT g n)) with c|c
      · refine ⟨z,trivial,pos_iff_ne_zero.mpr nz,1,?_⟩
        have w := hi.trans_le (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr c))
        rw [vT] at w
        simpa [val] using w
      · obtain ⟨nr,er⟩ := sub_spec nl nT c
        refine ⟨_,nr,?_,?_⟩
        · rw [←er] at le; exact lt_of_add_lt_add_left le
        · rw [←er,opow_add_one,opow_add,vT,←iSup_mul_natCast] at hi
          exact Ordinal.lt_iSup_iff.mp hi
    obtain ⟨r,nr,lr,k,m⟩ := pick
    have d := q.cuts nr lr
    have bs := pTape_block ok nr
    have qs : Lib κ π (pTape π r) (val κ r) := ⟨bs,fun u nu lu => initial_below q.block bs
      (pTape_block ok nu) d.forget (q.cuts nu (lu.trans lr))
      ((opow_lt_opow_iff_right one_lt_omega0).mpr lu)⟩
    obtain ⟨ne,ve⟩ := add_spec nT nr
    have loc : Loc κ g n (add (eT g n) r) := by
      refine ⟨ve ▸ le_self_add,?_⟩
      rw [ve,eT_next]
      exact add_lt_add_right (lr.trans_le hy) _
    have es := sT_eq (π:=π) ne nr loc ve
    have pw : (ω:O)^val κ (add (eT g n) r) = tv κ g n*ω^val κ r := by rw [ve,opow_add,vT]
    have bl : Block (layer 1 (tow π g n) (pTape π r)) (ω^(tv κ g n*ω^val κ r)) := by
      have := lib.block.opow bs l
      rwa [←opow_mul] at this
    have cc := copies_cuts ne (by rw [es,pw]; exact bl)
      (by rw [es,pw]; exact ih _ lr nr rfl (lr.le.trans hy) qs) k h (by rw [pw]; exact m)
    rw [es] at cc
    have w := InPlace.layered (pivot:=1) lib.block d q.block
    rw [pow_initial l] at w
    exact w.trans ((fourth_copy bl (by simp only [layer,List.length_append]; omega) k).trans cc)

theorem tow_lib (ok : Good κ π) {g : Option ι} (b : Lib κ π (bot π g) (bv κ g)) :
    ∀ n, Lib κ π (tow π g n) (tv κ g n)
  | 0 => b
  | n+1 => ⟨tow_block ok (n+1),fun _ nt lt => by
      obtain ⟨a,e⟩ := pow_spec (eT_spec (κ:=κ) g n).1
      rw [(eT_spec g n).2] at e
      refine inplace_stub (tow_block ok n) (tow_pos ok g n)
        (layer_cuts ok (tow_lib ok b n) a e.le (e ▸ tow_lib ok b n) nt ?_)
      rw [e]; exact lt⟩

theorem lib_omega (ok : Good κ π) : Lib κ π (bot π none) (bv κ none) := by
  refine ⟨bot_block ok,fun t _ l => ?_⟩
  obtain rfl := val_eq_zero (Order.lt_one_iff.mp l)
  exact .refl _

theorem tow_none (n : ℕ) : tow π none n = smallTower n := by
  induction n with
  | zero => rw [smallTower,sequence_zero]; rfl
  | succ n ih => rw [smallTower_step,←ih]; rfl

theorem tow_run (ok : Good κ π) (g : Option ι) (n : ℕ) : tow π g n = diagonalRun (bot π g) n := by
  induction n with
  | zero => rw [diagonalRun,sequence_zero]; rfl
  | succ n ih => rw [diagonalRun_step (show 0 < (bot π g).length from tow_pos ok g 0),←ih]; rfl

/-- **In place.** If the advance of every atom is in place under a block, the literal block of every normal
term, with its initial node, is. -/
theorem pTape_place (ok : Good κ π) {B : Pat} {b : O} (hB : Block B b) (fB : InPlace B factorRows)
    (pl : ∀ f, InPlace B (Product.advance (π f))) {t : Te ι} (h : Nf κ t) :
    InPlace B (Calc.initial (pTape π t)) := by
  have one : ∀ {t : Te ι}, Nf κ t → top t = none → InPlace B (Calc.initial (pTape π t)) := by
    intro t h e
    have b := below_tow h
    rw [e] at b
    exact fB.trans ((tow_none (π:=π) _ ▸ tower_in_factor _).trans
      ((tow_lib ok (g:=none) (lib_omega ok) (sz t)).cuts h b))
  have main : ∀ (o : O) (f : ι), κ f = o → ∀ {t : Te ι}, Nf κ t → top t = some f →
      InPlace B (Calc.initial (pTape π t)) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      rintro f rfl t h e
      have bU := ok f
      have pU : 0 < (bot π (some f)).length := tow_pos ok (some f) 0
      have inU : InPlace B (π f) := (pl f).trans (.pre (by
        unfold Product.advance closeAt
        rw [List.append_assoc]
        exact List.prefix_append ..) (.refl _))
      have lib : Lib κ π (bot π (some f)) (bv κ (some f)) := by
        refine ⟨bot_block ok,fun s ns ls => ?_⟩
        have ps : InPlace B (Calc.initial (pTape π s)) := by
          cases q : top s with
          | none => exact one ns q
          | some k =>
            have w := top_spec ns
            rw [q] at w
            exact ih _ (base_step.normal.strictMono.lt_iff_lt.mp (w.1.trans_lt ls)) k rfl ns q
        exact initial_below hB bU (pTape_block ok ns) inU ps
          (((opow_lt_opow_iff_right one_lt_omega0).mpr ls).trans_eq (eps_fix _))
      have b := below_tow h
      rw [e] at b
      have w := (tow_lib ok lib (sz t)).cuts h b
      rw [tow_run ok] at w
      exact (pl f).trans (inplace_close (bU.diagonal_rank pU) (by simp) pU (sz t)
        (.pre (sequence_mono ((Nat.le_succ _).trans (Nat.lt_two_pow_self (n:=sz t+1)).le)) w))
  cases e : top t with
  | none => exact one h e
  | some f => exact main _ f rfl h e

end Te
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.cmp_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.mulPow_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.pTape_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.pTape_place
'''
open('BasesTerm.lean','w').write(hdr+s)

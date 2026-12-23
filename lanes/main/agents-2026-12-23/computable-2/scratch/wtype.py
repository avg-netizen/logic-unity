# wtype.py: writes RoadCrossRootMainCompWideType.lean (types At, Tm, It of the wide blocks as Primcodable types)
exec(open('gen.py').read())
NEST.update({'At':'motive_1','Tm':'motive_2'})
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
A='Calc.Gen.Wide.At'; M='Calc.Gen.Wide.Tm'; I_='Calc.Gen.Wide.It'
T='''import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootWqoYall
/-!
# The types of the wide blocks as `Primcodable` types

The mutual types `Wide.At` (epsilon numbers) and `Wide.Tm` (terms), each with a bijective code, and the notes `Wide.It` of the reader. Written by `computable-2/scratch/wtype.py`.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw Encodable
open Calc.Gen.Wide (At Tm)
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

mutual
noncomputable def watCode : At → ℕ
  | .sd => 0
  | .ix c => 2*wtmCode c+1
  | .mv i p q c => 2*Nat.pair i (Nat.pair (watCode p) (Nat.pair (watCode q) (wtmCode c)))+2
noncomputable def wtmCode : Tm → ℕ
  | .z => 0
  | .pw e r => 2*Nat.pair (wtmCode e) (wtmCode r)+1
  | .at a r => 2*Nat.pair (watCode a) (wtmCode r)+2
end
mutual
theorem wat_inj' : ∀ a b, watCode a = watCode b → a = b
  | .sd,.sd,_ => rfl
  | .sd,.ix _,h => by simp only [watCode] at h; omega
  | .sd,.mv _ _ _ _,h => by simp only [watCode] at h; omega
  | .ix _,.sd,h => by simp only [watCode] at h; omega
  | .mv _ _ _ _,.sd,h => by simp only [watCode] at h; omega
  | .ix _,.mv _ _ _ _,h => by simp only [watCode] at h; omega
  | .mv _ _ _ _,.ix _,h => by simp only [watCode] at h; omega
  | .ix c,.ix d,h => by
    simp only [watCode] at h
    rw [wtm_inj' c d (by omega)]
  | .mv i p q c,.mv i2 p2 q2 c2,h => by
    simp only [watCode] at h
    have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    simp only [Nat.pair_eq_pair] at h
    rw [h.1,wat_inj' p p2 h.2.1,wat_inj' q q2 h.2.2.1,wtm_inj' c c2 h.2.2.2]
theorem wtm_inj' : ∀ a b, wtmCode a = wtmCode b → a = b
  | .z,.z,_ => rfl
  | .z,.pw _ _,h => by simp only [wtmCode] at h; omega
  | .z,.at _ _,h => by simp only [wtmCode] at h; omega
  | .pw _ _,.z,h => by simp only [wtmCode] at h; omega
  | .at _ _,.z,h => by simp only [wtmCode] at h; omega
  | .pw _ _,.at _ _,h => by simp only [wtmCode] at h; omega
  | .at _ _,.pw _ _,h => by simp only [wtmCode] at h; omega
  | .pw e r,.pw e2 r2,h => by
    simp only [wtmCode] at h
    have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    simp only [Nat.pair_eq_pair] at h
    rw [wtm_inj' e e2 h.1,wtm_inj' r r2 h.2]
  | .at a r,.at a2 r2,h => by
    simp only [wtmCode] at h
    have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    simp only [Nat.pair_eq_pair] at h
    rw [wat_inj' a a2 h.1,wtm_inj' r r2 h.2]
end
theorem wat_inj : Function.Injective watCode := fun a b => wat_inj' a b
theorem wtm_inj : Function.Injective wtmCode := fun a b => wtm_inj' a b
theorem wat_all (n : ℕ) : (∃ a, watCode a = n) ∧ ∃ t, wtmCode t = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · subst q0; exact ⟨⟨.sd,by rw [watCode]⟩,⟨.z,by rw [wtmCode]⟩⟩
    obtain ⟨t,j,rfl,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    obtain ⟨a,b,rfl,ha,hb⟩ := ups t
    by_cases p0 : j = 0
    · subst p0
      obtain ⟨c,hc⟩ := (ih (Nat.pair a b) (by omega)).2
      obtain ⟨e,he⟩ := (ih a (by omega)).2
      obtain ⟨r,hr⟩ := (ih b (by omega)).2
      exact ⟨⟨.ix c,by rw [watCode,hc]⟩,⟨.pw e r,by rw [wtmCode,he,hr]⟩⟩
    · obtain rfl : j = 1 := by omega
      obtain ⟨x,y,rfl,hx,hy⟩ := ups b
      obtain ⟨u,v,rfl,hu,hv⟩ := ups y
      obtain ⟨p,hp⟩ := (ih x (by omega)).1
      obtain ⟨q,hq⟩ := (ih u (by omega)).1
      obtain ⟨c,hc⟩ := (ih v (by omega)).2
      obtain ⟨e,he⟩ := (ih a (by omega)).1
      obtain ⟨r,hr⟩ := (ih (Nat.pair x (Nat.pair u v)) (by omega)).2
      exact ⟨⟨.mv a p q c,by rw [watCode,hp,hq,hc]⟩,⟨.at e r,by rw [wtmCode,he,hr]⟩⟩
noncomputable instance : Primcodable At := ofCode watCode ⟨wat_inj,fun n => (wat_all n).1⟩
instance : Full At := ofCode_full ⟨wat_inj,fun n => (wat_all n).1⟩
noncomputable instance : Primcodable Tm := ofCode wtmCode ⟨wtm_inj,fun n => (wat_all n).2⟩
instance : Full Tm := ofCode_full ⟨wtm_inj,fun n => (wat_all n).2⟩
theorem wat_eix (c : Tm) : encode (At.ix c) = 2*encode c+1 := by show watCode _ = _; rw [watCode]; rfl
theorem wat_emv (i p q c) : encode (At.mv i p q c) = 2*Nat.pair i (Nat.pair (encode p) (Nat.pair (encode q) (encode c)))+2 := by show watCode _ = _; rw [watCode]; rfl
theorem wtm_epw (e r : Tm) : encode (Tm.pw e r) = 2*Nat.pair (encode e) (encode r)+1 := by show wtmCode _ = _; rw [wtmCode]; rfl
theorem wtm_eat (a : At) (r : Tm) : encode (Tm.at a r) = 2*Nat.pair (encode a) (encode r)+2 := by show wtmCode _ = _; rw [wtmCode]; rfl
'''
def fix(t,short,new):
    i=t.index(f'theorem {short}_mk_comp'); old='<;> rfl'
    assert old in t[i:]
    return t[:i]+t[i:].replace(old,new,1)
t=gen('At','wat',[('sd',[]),('ix',['Tm']),('mv',['ℕ','At','At','Tm'])],kind='match v with | .inl _ => 0 | .inr (.inl c) => 2*encode c+1 | .inr (.inr p) => 2*Nat.pair p.1 (Nat.pair (encode p.2.1) (Nat.pair (encode p.2.2.1) (encode p.2.2.2)))+2')
T+=fix(t,'wat','\n    · show watCode .sd = _; rw [watCode]\n    · exact wat_eix _\n    · exact wat_emv _ _ _ _')
t=gen('Tm','wtm',[('z',[]),('pw',['Tm','Tm']),('at',['At','Tm'])],kind='match v with | .inl _ => 0 | .inr (.inl p) => 2*Nat.pair (encode p.1) (encode p.2)+1 | .inr (.inr p) => 2*Nat.pair (encode p.1) (encode p.2)+2')
T+=fix(t,'wtm','\n    · show wtmCode .z = _; rw [wtmCode]\n    · exact wtm_epw _ _\n    · exact wtm_eat _ _')
T+=gen(I_,'wit',[('has',['Pat']),('hit',['Pat']),('ent',['ℕ','Option ℕ','Option ℕ','Option (ℕ × ℕ)','Option Pat'])])
T+='''
mutual
def watSz : At → ℕ
  | .sd => 1
  | .ix c => wtmSz c+1
  | .mv _ p q c => watSz p+watSz q+wtmSz c+1
def wtmSz : Tm → ℕ
  | .z => 1
  | .pw e r => wtmSz e+wtmSz r+1
  | .at a r => watSz a+wtmSz r+1
end
instance : Sz At := ⟨watSz⟩
instance : Sz Tm := ⟨wtmSz⟩
@[simp] theorem watSz_sd : tsz At.sd = 1 := by show watSz _ = _; rw [watSz]
@[simp] theorem watSz_ix (c : Tm) : tsz (At.ix c) = tsz c+1 := by show watSz _ = _; rw [watSz]; rfl
@[simp] theorem watSz_mv (i p q c) : tsz (At.mv i p q c) = tsz p+tsz q+tsz c+1 := by show watSz _ = _; rw [watSz]; rfl
@[simp] theorem wtmSz_z : tsz Tm.z = 1 := by show wtmSz _ = _; rw [wtmSz]
@[simp] theorem wtmSz_pw (e r : Tm) : tsz (Tm.pw e r) = tsz e+tsz r+1 := by show wtmSz _ = _; rw [wtmSz]; rfl
@[simp] theorem wtmSz_at (a : At) (r : Tm) : tsz (Tm.at a r) = tsz a+tsz r+1 := by show wtmSz _ = _; rw [wtmSz]; rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
'''
open(L+'RoadCrossRootMainCompWideType.lean','w').write(T)

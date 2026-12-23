# wblock.py: writes the block w1.lean (types Co, St of the word parser; rules for lists)
exec(open('gen.py').read())
src=open('../../computable/scratch/rec.py').read()
for n in ('code','simple','kind','both'):
    a=src.index('def '+n+'(')
    if n=='code': e=src.index("\nT",a)
    elif n=='simple': e=src.index("def kind(")
    elif n=='kind': e=src.index("def both(")
    else: e=src.index("T+=both(")
    exec(src[a:e])
C='Calc.Gen.Co'
t='''section
open Encodable
variable {σ : Type} [Primcodable σ] {ρ : Type} [Primcodable ρ]
'''
t+=both(C,'co',[('st',[('T','Pat')]),('cat',[('a','r'),('b','r')]),('ov',[('a','r'),('X','Pat')]),('mk',[('a','r'),('x','ℕ'),('v','ℕ')])],None)
t+='''
def coSz : Calc.Gen.Co → ℕ
  | .st _ => 1
  | .cat a b => coSz a+coSz b+1
  | .ov a _ => coSz a+1
  | .mk a _ _ => coSz a+1
instance : Sz Calc.Gen.Co := ⟨coSz⟩
@[simp] theorem coSz_st (T) : tsz (Calc.Gen.Co.st T) = 1 := rfl
@[simp] theorem coSz_cat (a b : Calc.Gen.Co) : tsz (Calc.Gen.Co.cat a b) = tsz a+tsz b+1 := rfl
@[simp] theorem coSz_ov (a : Calc.Gen.Co) (X) : tsz (Calc.Gen.Co.ov a X) = tsz a+1 := rfl
@[simp] theorem coSz_mk (a : Calc.Gen.Co) (x v) : tsz (Calc.Gen.Co.mk a x v) = tsz a+1 := rfl
'''
t+=gen('Calc.Gen.St','mst',[('mk',['List ℕ','Option (ℕ × Bool)'])])
t+='''@[rcomp] theorem c_mst_st : Computable fun s : Calc.Gen.St => s.st := (Computable.fst.comp mst_view_comp).of_eq fun s => by cases s; rfl
@[rcomp] theorem c_mst_md : Computable fun s : Calc.Gen.St => s.md := (Computable.snd.comp mst_view_comp).of_eq fun s => by cases s; rfl
'''
t+='''
/-! ### Lists -/
@[rcomb] theorem RC.listContains {l : γ → List σ} {a : γ → σ} {i : BEq σ} [h : @LawfulBEq σ i] (hl : RC F I R l) (ha : RC F I R a) : RC F I R fun c => (l c).contains (a c) := by
  classical
  exact (RC.dec_mem (i:=fun c => Classical.propDecidable _) ha hl).congr fun c _ => by rw [Bool.eq_iff_iff]; simp
@[rcomb] theorem RC.listElem {l : γ → List σ} {a : γ → σ} {i : BEq σ} [h : @LawfulBEq σ i] (hl : RC F I R l) (ha : RC F I R a) : RC F I R fun c => List.elem (a c) (l c) := RC.listContains hl ha
@[rcomb] theorem RC.listCountP {l : γ → List σ} {g : γ → σ → Bool} (hl : RC F I R l) (hg : RC F (fun p : γ × σ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).countP (g c) := ((RC.filter hl hg).app c_length).congr fun c _ => List.countP_eq_length_filter
def ersB {α : Type} [DecidableEq α] : List α → List α → List α
  | [],bs => bs.reverse
  | a::as,bs => if a ∈ bs then ersB as bs else ersB as (a::bs)
theorem ersB_eq {α : Type} [DecidableEq α] {i : BEq α} [LawfulBEq α] : ∀ as bs : List α, List.eraseDupsBy.loop (· == ·) as bs = ersB as bs
  | [],_ => rfl
  | a::as,bs => by
    rw [List.eraseDupsBy.loop,ersB,ersB_eq as,ersB_eq as]
    by_cases h : a ∈ bs
    · rw [if_pos h,show bs.any (fun x => a == x) = true from List.any_eq_true.mpr ⟨a,h,by simp⟩]
    · rw [if_neg h,show bs.any (fun x => a == x) = false from List.any_eq_false.mpr fun x m e => h (by rw [beq_iff_eq.mp e]; exact m)]
theorem c_ersB [DecidableEq σ] : Computable fun p : List σ × List σ => ersB p.1 p.2 := by comp_rec fun p => p.1.length
@[rcomb] theorem RC.listErase {l : γ → List σ} {i : BEq σ} [h : @LawfulBEq σ i] (hl : RC F I R l) : RC F I R fun c => (l c).eraseDups := by
  classical
  exact ((hl.pair (.const [])).app c_ersB).congr fun c _ => ersB_eq _ _
@[rcomb] theorem RC.listZip {a : γ → List σ} {b : γ → List ρ} {τ' : Type} [Primcodable τ'] {f : γ → σ → ρ → τ'} (hf : RC F (fun p : γ × σ × ρ => I p.1) (fun p => R p.1) fun p => f p.1 p.2.1 p.2.2)
    (ha : RC F I R a) (hb : RC F I R b) : RC F I R fun c => List.zipWith (f c) (a c) (b c) := by
  have k : RC F (fun p : γ × (List σ × List ρ) => I p.1) (fun p => R p.1) fun p => List.zipWith (f p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1.length
  exact k.sub (RC.id.pair (ha.pair hb)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_put [DecidableEq σ] [DecidableEq ρ] : Computable fun p : σ × List ρ × List (σ × List ρ) => Calc.Gen.Wide.put p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.2.length
@[rcomp] theorem c_grp [DecidableEq σ] [DecidableEq ρ] : Computable fun p : List (σ × List ρ) => Calc.Gen.Wide.grp p := by comp
end
'''
open('w1.lean','w').write(t)

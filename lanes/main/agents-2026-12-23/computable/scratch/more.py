exec(open('gen.py').read())
s=open('more.lean').read()
st=gen('Walk.Step','st',[('call',['ℕ']),('cut',['ℕ'])])
st=st.replace("def stEquiv : Walk.Step ≃ stV := ⟨stView,stMk,st_mkview,st_viewmk⟩\n","")
i=st.index("noncomputable instance"); j=st.index("@[rcomp]")
st=st[:i]+"""theorem st_view_comp : Computable (stView : Walk.Step → stV) := (Primrec.of_equiv (e:=Open.stepSum)).to_comp.of_eq fun t => by cases t <;> rfl
theorem st_mk_comp : Computable (stMk : stV → Walk.Step) := (Primrec.of_equiv_symm (e:=Open.stepSum)).to_comp.of_eq fun t => by cases t <;> rfl
"""+st[j:]
hand="""
/-- `largeRows T k` uses the family `T` only at `k`. -/
def larK (U : Pat) (k : ℕ) : Pat := largeRows (fun _ => U) k
theorem larK_eq (T : ℕ → Pat) (k : ℕ) : largeRows T k = larK (T k) k := rfl
@[rcomp] theorem c_attK {V : ρ → ℕ → ℕ → Pat} (h : Computable fun p : ρ × ℕ × ℕ => V p.1 p.2.1 p.2.2) : Computable fun p : ρ × Pat × ℕ => attach (V p.1) (fun _ => p.2.1) p.2.2 := by comp
@[rcomp] theorem c_atBlock : Computable fun p : Pat × ℕ × ℕ => atBlock p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_pairAt : Computable fun p : ℕ × ℕ => pairAt p.1 p.2 := by comp
@[rcomp] theorem c_larK : Computable fun p : Pat × ℕ => larK p.1 p.2 := by comp
/-- `largeRows^[d] T` by recursion on `d`. -/
def lft (T : ℕ → Pat) : ℕ → ℕ → Pat
  | 0,k => T k
  | d+1,k => larK (lft T d k) k
theorem lft_eq (T : ℕ → Pat) : ∀ d, lft T d = largeRows^[d] T
  | 0 => by funext k; rw [lft]; rfl
  | d+1 => by funext k; rw [lft,Function.iterate_succ_apply',← lft_eq T d]; rfl
theorem r_lft {T : γ → ℕ → Pat} {d k : γ → ℕ} (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) (hd : RC F I R d) (hk : RC F I R k) : RC F I R fun c => lft (T c) (d c) (k c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => lft (T p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (hd.pair hk)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem RC.iter {T : γ → ℕ → Pat} {d k : γ → ℕ} (hd : RC F I R d) (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) (hk : RC F I R k) :
    RC F I R fun c => Nat.iterate largeRows (d c) (T c) (k c) := (r_lft h hd hk).congr fun c _ => by rw [lft_eq]
"""
st+=gen("PointerCover.Stack.Mixed.Parse.Event","evt",[("kid",["PointerCover.Stack.Mixed"]),("link",["ℕ"])])
k=s.index("def ordIns")
s=s[:k]+st+s[k:]
s=s.replace("end LogicUnity.CrossRepo.RoadCrossRoot.Comp\n",hand+"end LogicUnity.CrossRepo.RoadCrossRoot.Comp\n").replace("set_option linter.unusedVariables false\n","set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\nset_option linter.unnecessarySeqFocus false\nset_option linter.unreachableTactic false\nset_option linter.unusedTactic false\n",1)
open('/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootMainCompMore.lean','w').write(s)

R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootFast'
mv=open(R+'Move.lean').read(); tp=open(R+'Tape.lean').read()
def th(s,name):
    a=s.index('theorem '+name+' '); 
    ends=[s.find(x,a+5) for x in ('\n\ntheorem','\n\n/--','\n\n/-!','\n\nend','\ntheorem')]
    return s[a:min(e for e in ends if e>0)]
out='''
/-! ## The step by rule 5 on lawful tapes, with its result

`step_F`, `step_S`, `step_V`, `step_K`, `step_KF` of `FastMove` say that the result is lawful. Here the same proofs also give the shapes of the result. -/

/-- The result of the step at row `n+1`: the rows `st .. en-1` are copied behind row `n`; `h` has the shapes of the result. -/
def Out (g h : ℕ → Kd) (st en n : ℕ) : Prop :=
  Copy g h st en (n+1) (n+1-st) ∧ TrackA.Raw.M (tape g (n+1)) = some (tape h (n+(en-st))) ∧ Good h (n+(en-st)+1)

'''
c=th(tp,'copy_step').replace('theorem copy_step','theorem copy_out')
i=c.index('    ∃ Q, copied'); j=c.index(':= by',i)
c=c[:i]+'    (∃ Q, copied (tape g (n+1)) = some Q) ∧ TrackA.Raw.M (tape g (n+1)) = some (tape (glue g st d (n+1) k) (n+(en-st))) ∧\n      Good (glue g st d (n+1) k) (n+(en-st)+1) '+c[j:]
c=c.replace('exact ⟨_,c,M_eq H\' c,_,_,rfl,H\'⟩','exact ⟨⟨_,c⟩,M_eq H\' c,H\'⟩')
out+=c+'\n\n'
f=th(mv,'step_FS').replace('theorem step_FS','theorem out_FS')
i=f.index('    ∃ Q, copied'); j=f.index(':= by',i)
f=f[:i]+'''    ∃ st k', g en = K st ∧ (∀ x, g st ≠ F x) ∧ 4 ≤ st ∧ st < en ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g st (n+1-st) (n+1) k') st en n '''+f[j:]
f=f.replace('  refine copy_step n2 G e len e1 e2 se\n    ⟨s3','  have C : Copy g (glue g st (n+1-st) (n+1) k\') st en (n+1) (n+1-st) :=\n    ⟨s3')
f=f.replace('H.1.law,fun _ => H.1⟩\n    ⟨x3','H.1.law,fun _ => H.1⟩\n  have R := copy_out n2 G e len e1 e2 se C\n    ⟨x3')
f=f.rstrip()+'\n  exact ⟨st,k\',k,nf,by omega,se,hk,R.1,C,R.2⟩'
out+=f+'\n\n'
for n in 'F','S':
    f=th(mv,'step_'+n).replace('theorem step_'+n,'theorem out_'+n).replace('step_FS','out_FS')
    i=f.index('    ∃ Q, copied'); j=f.index(':= by',i)
    en={'F':'z','S':'t'}[n]
    f=f[:i]+f'''    ∃ st k', g {en} = K st ∧ (∀ x, g st ≠ F x) ∧ 4 ≤ st ∧ st < {en} ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g st (n+1-st) (n+1) k') st {en} n '''+f[j:]
    out+=f+'\n\n'
f=th(mv,'step_V').replace('theorem step_V','theorem out_V')
i=f.index('    ∃ Q, copied'); j=f.index(':= by',i)
f=f[:i]+'''    ∃ t y, g n = S t (n-1) ∧ g (n-1) = F t ∧ g t = K y ∧ (∀ x, g y ≠ F x) ∧ 5 ≤ t ∧ t < n-1 ∧ y < t ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g t (n+1-t) (n+1) (K n)) t (n-1) n '''+f[j:]
f=f.replace('  refine copy_step (st := t) (en := z) (d := z+1+1-t) (x := pt g y) (k := K (z+1)) n2 G\' er\n    (by simp) rfl rfl tz\n    ⟨t3',
 '  have C : Copy g (glue g t (z+1+1-t) (z+1+1) (K (z+1))) t z (z+1+1) (z+1+1-t) :=\n    ⟨t3')
f=f.replace('fun _ f => ?_,L,fun _ => H⟩\n    ⟨x3','fun _ f => by\n      obtain ⟨_,t\',f1,_⟩ := (law_V f).mp (G\' (t+1) (by omega) (by omega))\n      rw [Nat.add_sub_cancel,k] at f1; cases f1,L,fun _ => H⟩\n  refine ⟨t,y,es,ef,k,nf,by omega,tz,yt,?_⟩\n  have R := copy_out (st := t) (en := z) (d := z+1+1-t) (x := pt g y) (k := K (z+1)) n2 G\' er\n    (by simp) rfl rfl tz C\n    ⟨x3')
a=f.index("  · obtain ⟨_,t',f1,_⟩"); b=f.index("  · rw [pt_K k,one,pt_K A]")
f=f[:a]+f[b:]
f=f.replace("  have R := copy_out","  refine (fun R => ⟨R.1,C,R.2⟩) (copy_out").replace("(by simp) rfl rfl tz C\n    ⟨x3,low,high,?_,fun _ _ => ?_,fun u _ T => ?_⟩ ?_","(by simp) rfl rfl tz C\n    ⟨x3,low,high,?_,fun _ _ => ?_,fun u _ T => ?_⟩ ?_)")
out+=f+'\n\n'
f=th(mv,'step_KF').replace('theorem step_KF','theorem out_KF')
i=f.index('    (∃ Q, copied'); j=f.index(':= by',i)
f=f[:i]+'''    b = n ∧ 5 ≤ a ∧ a < n ∧ (∃ Q, copied (tape g (n+1)) = some Q) ∧ ∃ h, (∀ i < n+1, h i = g i) ∧ h (n+1) = S a n ∧ h (n+2) = V ∧
      TrackA.Raw.M (tape g (n+1)) = some (tape h (n+2)) ∧ Good h (n+2+1) '''+f[j:]
f=f.replace('  refine ⟨⟨_,c⟩,?_⟩','  refine ⟨rfl,by omega,ab,⟨_,c⟩,?_⟩').replace('  refine ⟨tape h (b+2),?_,_,_,rfl,H⟩','  refine ⟨h,E,h1,h2,?_,H⟩')
out+=f+'\n\n'
f=th(mv,'step_K').replace('theorem step_K','theorem out_K').replace('(e : g (n+1) = K b)','(e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a)')
i=f.index('    (∃ Q, copied'); j=f.index(':= by',i)
f=f[:i]+'''    ∃ k', 4 ≤ b ∧ b < n+1 ∧ ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ t a, g b = S t a ∧ k' = S t b) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g b (n+1-b) (n+1) k') b (n+1) n '''+f[j:]
a=f.index("  by_cases hF : ∃"); b=f.index("  have x3 := nfs_ge")
f=f[:a]+f[b:]
a=f.index("  obtain ⟨Q,q1,q2,q3⟩ := copy_step"); b=f.index("    ⟨x3,low,high,by rw [one,lk]",a)
f=f[:a]+'''  have C : Copy g (glue g b (n+1-b) (n+1) k') b (n+1) (n+1) (n+1-b) :=
    ⟨b3,bn,le_rfl,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o,fun _ => hF,nv,
      H.1.law,fun _ => H.1⟩
  have R := copy_out (st := b) (en := n+1) (d := n+1-b) (k := k') (x := pt g b) n2 G'
    (row_K e) (by simp) rfl rfl bn C
'''+f[b:]
f=f.replace("  exact ⟨⟨Q,q1⟩,Q,q2,q3⟩","  exact ⟨k',by omega,bn,hk,R.1,C,R.2⟩")
out+=f+'\n'
hdr='''import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
import LogicUnity.CrossRepo.RoadCrossRootFastMove
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en x l j : ℕ}
'''
open('hS.txt','w').write(hdr); open('s1.txt','w').write(out)

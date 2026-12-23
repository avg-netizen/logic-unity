import re
s=open('Ex4.lean').read()
s=s.replace('(by simp [GoodE])','(by first | exact .seed | decide | (constructor <;> trivial) | exact ⟨trivial,trivial⟩)')
open('Ex4.lean','w').write(s)

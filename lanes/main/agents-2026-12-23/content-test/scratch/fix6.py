z=open('MainBenchCttZero.lean').read(); d=open('MainBenchCttDef.lean').read(); t=open('MainBenchCttTab.lean').read()
i=z.index("/-- Order alone has least copies along well-orders. -/"); j=z.index("/-- **Conditions 1 and 2 for stage 0**")
b=z[i:j]; z=z[:i]+z[j:]
b=b.replace("{L : MainBench.Level.{u+1, u}}","{L : Level.{a, b}}")
e="end LogicUnity.CrossRepo.MainBenchCtt"
assert d.count(e)==1; d=d.replace(e,b+e)
m="/-! ### Levels of movers -/"; assert t.count(m)==1
t=t.replace(m,"""/-- So condition 1 holds over order alone too. -/
theorem mrp_own_ord {α : Ordinal.{u}} (h : ω < α) : Own (ordPart mrp.{u}) α := (mrp_news h).own (@ord_least mrp.{u} α (inferInstanceAs (WellFoundedLT (Iio α))))

theorem mmp_own_ord {α : Ordinal.{u}} (h : ω < α) : Own (ordPart mmp.{u}) α := (mmp_news_ord h).own (@ord_least mmp.{u} α (inferInstanceAs (WellFoundedLT (Iio α))))

"""+m)
for n,s in (('Zero',z),('Def',d),('Tab',t)): open('MainBenchCtt%s.lean'%n,'w').write(s)

# a stack machine: 2 becomes any number of pairs 10, a 1 above a 1 becomes any number of 0, a 1 elsewhere falls away
LETTERS=3
RULES=[('0',''),('2','(10)*'),('(0|1|2)*1','1','0*'),('((0|1|2)*(0|2))?','1','')]

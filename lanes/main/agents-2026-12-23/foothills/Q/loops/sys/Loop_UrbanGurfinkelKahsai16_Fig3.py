# UrbanGurfinkelKahsai16-Fig3  3pieces
from loopdsl import loop
VARS,step,elements,order = loop('x:Z',['x<10,(x>0)|(x<0): x=x+1', 'x>=10: x=-x'],['x<=0: -x', 'x>0,x<10: 21-x', 'x>=10: x+1'])

"""End-to-end and exact analytic tests of the coordinate utility."""
from fractions import Fraction as F
from pathlib import Path
from measure import measure,read_points
from exact import A0,A1

def refusal(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("Ambiguous or ill-conditioned case accepted.")

def main():
    path=Path(__file__).resolve().parents[2]/'experiments'/'positions.csv'
    refusal(read_points,path)
    refusal(read_points,path,37)
    refusal(read_points,path,38,'tilt_30')
    refusal(measure,[(F(0),F(0))]*2)
    refusal(measure,[(F(0),F(0))],F(1),F(-1))
    p=[(F(10**33),F('0.1')),(F(10**33)+1,F('0.1'))]
    e,l,g,lo,hi=measure(p)
    assert e[0]<=-1<=e[1] and e[1]-e[0]<F(1,10**19)
    assert l>F('.99999') and g==1 and lo is None and hi is None
    e,*_=measure(p,F(1))
    for r in [A0,A1]:
        assert e[0]<=r**(-12)-2*r**(-6)<=e[1]
    e,l,g,lo,hi=measure([(F(0),F(0))])
    assert e==(0,0) and l==g==0 and lo is None and hi is None
    e,l,g,lo,hi=measure(p,None,F('.2'))
    assert e[0]<=-1<=e[1] and 0<=l<=g<=1
    for tag in ('tilt_30','offset_30'):
        pts=read_points(path,37,tag)
        e,l,g,lo,hi=measure(pts,None,F('.04'))
        assert hi is not None and hi<=10 if tag=='tilt_30' else lo is not None and lo>=17
        e2,*_=measure(pts)
        assert e[0]<e2[0]<=e2[1]<e[1]
    pts=read_points(path,397,'tilt_30')
    e,l,g,lo,hi=measure(pts,None,F('.04'))
    assert l>F('.8298') and g<F('.4672') and lo>=19
    print('PASS measured coordinates, calibration, isolated sites, error bounds and entry checks')

if __name__=='__main__':
    main()

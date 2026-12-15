"""Audit of the two released certificates including a second finite-block solve.
Usage: python audit.py shifted224.json shifted320.json
Recheck signs on the supplied partition using a separate 384-bit solve.
Regeneration with shifted.py also checks the choice of subdivisions.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from flint import arb, fmpq, ctx
import json, sys
from finite_check import check_finite
from leaf_check import replay
from verify_surface_bound import verify as surface
if not __debug__: raise SystemExit("Assertions must be enabled")
ctx.prec=200
RELEASE = {
    224:"76b37bda5d311261073f03935bf41eed922a667f53ead084eea16fd827385a0f",
    320:"e0ed553aa8394de4eed8ac051598146ef35898c01187b1c10d9a0082904a071b",
}
def ball(x):
    x=Q(x)
    return arb(fmpq(x.numerator,x.denominator))
def check(name):
    raw = Path(name).read_bytes()
    data = json.loads(raw)
    check_record(data)
    assert sha256(raw).hexdigest()==RELEASE[data["bits"]], "unexpected file bytes"
    print("PASS",name, "release SHA-256, 384-bit solve, 2129 terminal intervals, origin and both tails")

def check_record(data):
    check_estimates(data)
    raw=(json.dumps(data,indent=2)+"\n").encode()
    assert sha256(raw).hexdigest()==RELEASE[data["bits"]], "unrecognized record"

def check_estimates(data):
    assert type(data["bits"]) is int and data["bits"] in RELEASE
    assert data["passed"] is True
    check_finite(data)
    assert arb(data["near_sine"])>3 and arb(data["full_sine"])>ball(".054")
    assert arb(data["fourier_origin"])>ball(".58")
    for row in data["profiles"]:
        assert type(row["side"]) is int and row["side"] in (0,1), "unexpected profile side"
        assert type(row["order"]) is int and row["order"] in (0,2)
        assert arb(row["lowest"])>0
        assert row["leaves"] == len(row["cover"]) > 0, "invalid profile leaf count"
    assert [sum(len(x["cover"]) for x in data["profiles"] if x["side"]==side) for side in [0,1]]==[130,142]
    for side in [0,1]:
        edge=Q("1.31")**2 if not side else Q(".001")
        nodes=[1,3,4,7,9,12,13] if side else [3,4,7,9,12,13]
        for row in data["profiles"]:
            if row["side"]!=side: continue
            assert Q(row["left"])==edge
            if row["order"]==2:
                node=nodes.pop(0)
                assert edge==node-Q(1,16) and Q(row["right"])==node+Q(1,16)
            else: assert row["order"]==0
            for x in row["cover"]:
                assert edge==Q(x["a"])<Q(x["b"]) and arb(x["lower"])>0
                edge=Q(x["b"])
            assert Q(row["right"])==edge
        assert edge==Q("14.5") and not nodes
    arr=data["margins"]
    assert [len(a["cover"]) for a in arr]==[1163,3,577,114]
    domain=[("left",".855",".999"),("jet",".999","1.001"),
            ("right","1.001","1.31"),("outer","1.2091","1.31")]
    for row,(kind,l,h) in zip(arr,domain,strict=True):
        assert row["kind"]==kind and Q(row["left"])==Q(l)**2 and Q(row["right"])==Q(h)**2
        edge=Q(l)**2
        for a,b,m in row["cover"]:
            assert edge==Q(a)<Q(b) and arb(m)>0
            edge=Q(b)
        assert edge==Q(h)**2
    cells=arr[1]["cover"]
    # On the left of 1, a single certified box covers the entire segment up to 1.
    assert Q(cells[0][0])==Q(".999")**2 and Q(cells[0][1])>=1
    assert all(arb(m)>ball("0.15") for _,_,m in cells)
    # Above 1 the comparison weight D(s)=s^4 (1+sqrt(s))^2 exp(-pi*sigma*s)
    # increases. Each curvature bound controls the whole subsegment to its right.
    assert 4/Q("1.001")**2>Q(22,7)*Q(".34")
    # Each start has two bounds, one for each side. Never accept a partial cover.
    expected=[(Q(29,2),".00115",".00430"), (Q(23),".0000058",".0000775")]
    tails=data["tails"]
    assert len(tails)==len(expected), "expected exactly two tail records"
    for row,(start,cap,lo) in zip(tails,expected,strict=True):
        assert Q(row["from_s"])==start, "unexpected tail start"
        assert isinstance(row["half"],list) and len(row["half"])==2, "expected both tail bounds"
        assert all(0<arb(x)<ball(cap) for x in row["half"])
        barrier=arb(row["barrier"])
        assert barrier>ball(lo)
        factor=Q(3) if start==Q(29,2) else Q(".054")
        assert barrier.overlaps(ball(Q(".0014365")*factor))
    replay(data)

if __name__=="__main__":
    for name in sys.argv[1:] or ["shifted224.json","shifted320.json"]:check(name)
    surface()

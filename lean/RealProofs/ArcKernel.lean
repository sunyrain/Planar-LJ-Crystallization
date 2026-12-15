import Std

/-!
Integer verifier for the circular packing argument. A radius is an integer
in units of 10⁻⁵. The three nonconstant Chebyshev coefficients are rounded
downwards. Three units are subtracted from the constant coefficient.
-/
namespace PlanarLJ.RealCheck

structure Cubic where
  a : Int
  b : Int
  c : Int
  d : Int

def Cubic.add (p q : Cubic) : Cubic := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def Cubic.zeros : Cubic := ⟨0,0,0,0⟩

def polInt (p : Cubic) (D x y z : Int) : Int :=
  3*D^3*(p.a-p.c) + D^2*(p.b-3*p.d)*(x+y+z) +
    2*D*p.c*(x*y+y*z+z*x) + 12*p.d*x*y*z

def cubOK (p : Cubic) (D l h : Int) : Nat → Bool
  | 0 => decide (0 ≤ polInt p D l l l) && decide (0 ≤ polInt p D l l h) &&
      decide (0 ≤ polInt p D l h h) && decide (0 ≤ polInt p D h h h)
  | k+1 => cubOK p (2*D) (2*l) (l+h) k && cubOK p (2*D) (l+h) (2*h) k

structure RingData where
  rad : Int
  poly : Cubic

def radialUnit : Int := 100000
def widthUnit : Int := 100000
def ampUnit : Int := 100000000000

def circleOK (C : RingData) : Bool :=
  decide (0 < C.rad) && decide (0 ≤ C.poly.a) && cubOK C.poly 1 (-1) 1 4

/-- Membership at an endpoint, in the rational half-angle chart. -/
def fits (r t q : Int) : Bool :=
  decide (q^2*((r+t)^2-50000^2) ≤ widthUnit^2*(50000^2-(r-t)^2))

def tinyArc (q : Int) (p : Cubic) : Cubic :=
  let Q := widthUnit
  let S := 2*q*Q
  let T := Q^2-q^2
  let D := Q^2+q^2
  ⟨p.a*(2*q*(3*Q^2-q^2))/(3*Q^3)-3, p.b*S/D, p.c*S*T/D^2,
    p.d*S*(4*T^2-D^2)/(3*D^3)⟩

def arcMinor (l h : Int) (C : RingData) (q : Nat) : Cubic :=
  if q > 0 ∧ (q:Int) ≤ widthUnit ∧ fits l C.rad q ∧ fits h C.rad q
  then tinyArc q C.poly else Cubic.zeros

def credits (l h : Int) : List RingData → List Nat → Cubic
  | C::cs, q::qs => (arcMinor l h C q).add (credits l h cs qs)
  | _,_ => Cubic.zeros

def bill : List RingData → List Nat → Int
  | [], _ => 0
  | C::cs, qs =>
    let v := arcMinor radialUnit radialUnit C (qs.headD 0)
    3141593*C.poly.a - 1000000*(v.a+v.b+v.c+v.d) + bill cs qs.tail

/-- At β = 107/40 multiply by 25·40·R¹³. The tangent for r¹³ is taken at l. -/
def residual (p : Cubic) (l r : Int) : Cubic :=
  let R := radialUnit
  let F := 25*40*l^12*(13*r-12*l)
  ⟨F*p.a + ampUnit*(25*107*r*R^12 - 50*40*r^7*R^6),
   F*p.b + ampUnit*(18*107*R^13 - 18*40*r^6*R^7), F*p.c, F*p.d⟩

def bandOK (cs : List RingData) (l h : Int) (qs : List Nat) : Bool :=
  let p := credits l h cs qs
  let D := 2*radialUnit
  let U := min h D
  decide (l ≤ h) && cubOK (residual p l l) D (-D) U 2 &&
    cubOK (residual p l h) D (-D) U 2

def bandsOK (cs : List RingData) (l u : Int) : List (Int × List Nat) → Bool
  | [] => decide (u = l)
  | (h,qs)::bs => bandOK cs l h qs && bandsOK cs h u bs

theorem join_bands {cs : List RingData} {l m u : Int} {v w : List (Int × List Nat)}
    (h : bandsOK cs l m v = true) (g : bandsOK cs m u w = true) :
    bandsOK cs l u (v ++ w) = true := by
  induction v generalizing l with
  | nil =>
    simp only [bandsOK,decide_eq_true_eq] at h
    rw [List.nil_append,← h]
    exact g
  | cons e v ih =>
    obtain ⟨a,b⟩ := e
    rw [bandsOK,Bool.and_eq_true] at h
    rw [List.cons_append,bandsOK,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

def arcCheck (cs : List RingData) (east : List Nat) (B : List (Int × List Nat)) : Bool :=
  cs.all circleOK && decide (50 * bill cs east ≤ 157*1000000*ampUnit) &&
    bandsOK cs radialUnit (11*radialUnit) B

end PlanarLJ.RealCheck

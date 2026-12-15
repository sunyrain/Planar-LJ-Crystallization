import LJ.Extraction
import LJ.Rectangle

/-!
Core-only specification of the free planar 12–6 LJ problem. No imports from
Mathlib are needed. The coefficient field is an arbitrary Dedekind complete,
Archimedean ordered field. Every limiting operation below is spelled out.
This is a statement module. It does not assert the truth of MainTarget.
-/
namespace PlanarLJ.Model
open Std Lean.Grind Classical
open PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

abbrev P (R : Type) := R × R
abbrev Config (R : Type) := List (P R)
def natR {K : Type} [Field K] (n : Nat) : K := Window.embed n
def origin : P R := (0,0)
def csub (x y : P R) : P R := (x.1-y.1, x.2-y.2)
def scale (t : R) (x : P R) : P R := (t*x.1,t*x.2)
def rot (u x : P R) : P R := (u.1*x.1-u.2*x.2,u.2*x.1+u.1*x.2)
def dot (x y : P R) : R := x.1*y.1 + x.2*y.2
def cross (x y : P R) : R := x.1*y.2 - x.2*y.1
def norm2 (x : P R) : R := dot x x
def d2 (x y : P R) : R := norm2 (csub x y)
def unit (x : P R) : Prop := norm2 x = 1
def modR (x : R) : R := if x < 0 then -x else x
def close (a b d : R) : Prop := modR (a-b) < d

def RealField (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (root : R → R) : Prop :=
  (∀ S : R → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
     ∃ u, (∀ x, S x → x ≤ u) ∧ ∀ b, (∀ x, S x → x ≤ b) → u ≤ b) ∧
  (∀ a : R, ∃ n : Nat, a < natR n) ∧
  (∀ a : R, 0 ≤ a → 0 ≤ root a ∧ (root a)*(root a) = a) ∧
  (∀ a : R, a < 0 → root a = 0)

def limit (f : Nat → R) (v : R) : Prop :=
  ∀ d, 0 < d → Eventually (fun n => close (f n) v d)

def realInf (S : R → Prop) (v : R) : Prop :=
  (∀ a, S a → v ≤ a) ∧ (∀ d, 0 < d → ∃ a, S a ∧ a < v+d)

def lowerLimit (f : R → R) (v : R) : Prop :=
  (∀ d, 0 < d → ∃ L, ∀ l, L ≤ l → v-d ≤ f l) ∧
  (∀ d, 0 < d → ∀ L, ∃ l, L ≤ l ∧ f l < v+d)

def vsum {I : Type} (w : List I) (f : I → R) : R :=
  w.foldr (fun x t => f x + t) 0

-- Symmetric cutoff in the two integer coordinates of the triangular lattice.
def latticePoint (b x y : R) : P R := (x + y/2, b*y)

def axis : Nat → List R
  | 0 => [0]
  | k+1 => natR (k+1) :: (-natR (k+1)) :: axis k

-- The four sides of a square in coefficient coordinates. The first
-- two sides contain the corners. The other two omit both endpoints.
def shell (b : R) (k : Nat) : Config R :=
  let t : R := natR (k+1)
  ((axis (k+1)).map (latticePoint b t)) ++
  ((axis (k+1)).map (latticePoint b (-t))) ++
  ((axis k).map fun x => latticePoint b x t) ++
  ((axis k).map fun x => latticePoint b x (-t))

def latticeBox (b : R) : Nat → Config R
  | 0 => [origin]
  | k+1 => shell b k ++ latticeBox b k

def latticeMember (b : R) (x : P R) : Prop := ∃ k, x ∈ latticeBox b k

-- q is half the exponent (3 or 6), so that no square root is needed.
def zterm (q : Nat) (p : P R) : R := if p = origin then 0 else 1/(norm2 p)^q

def Zsum (b : R) (q k : Nat) : R := vsum (latticeBox b k) (zterm q)

structure Bulk (R : Type) where
  b : R
  z6 : R
  z12 : R

def Bulk.correct (B : Bulk R) : Prop :=
  0 < B.b ∧ 4*B.b*B.b = 3 ∧ 0 < B.z6 ∧ 0 < B.z12 ∧
  limit (Zsum B.b 3) B.z6 ∧ limit (Zsum B.b 6) B.z12

def alpha (B : Bulk R) : R := B.z6/B.z12
def eStar (B : Bulk R) : R := -(B.z6^2)/(2*B.z12)
def lj (a t : R) : R := (a/t^3)^2 - 2*(a/t^3)

-- t is the squared distance. Diagonal entries are explicitly excluded.
def pair (B : Bulk R) (x y : P R) : R :=
  if x = y then 0 else lj (alpha B) (d2 x y)

def energy (B : Bulk R) (X : Config R) : R :=
  (vsum X fun x => vsum X (pair B x))/2

def admissible (n : Nat) (X : Config R) : Prop := X.Nodup ∧ X.length = n

def minimum (B : Bulk R) (n : Nat) (v : R) : Prop :=
  (∃ X, admissible n X ∧ energy B X = v) ∧
  ∀ X, admissible n X → v ≤ energy B X

def inInterval (l t : R) : Prop := -l ≤ 2*t ∧ 2*t < l

def inSquare (ν : P R) (l : R) (x : P R) : Prop :=
  inInterval l (dot x ν) ∧ inInterval l (cross ν x)

def interiorBox (root : R → R) (ν : P R) (l : R) (x : P R) : Prop :=
  2 * modR (dot x ν) + 2 * root l < l ∧
  2 * modR (cross ν x) + 2 * root l < l

def referenceSite (B : Bulk R) (ν x : P R) : Prop :=
  latticeMember B.b x ∧ dot x ν < 0

def admissibleCell (B : Bulk R) (root : R → R) (ν : P R) (l : R) (X : Config R) : Prop :=
  let member := fun x => x ∈ X ∨ (referenceSite B ν x ∧ ¬ inSquare ν l x)
  X.Nodup ∧ (∀ x ∈ X, inSquare ν l x) ∧
  (∀ x, inSquare ν l x → ¬ interiorBox root ν l x → (x ∈ X ↔ referenceSite B ν x)) ∧
  ∀ x y, member x → member y → x ≠ y → 855^2 ≤ (1000:R)^2 * d2 x y

def cellPartial (B : Bulk R) (ν : P R) (l : R) (X : Config R) (k : Nat) : R :=
  vsum X fun x =>
    let ext := vsum (latticeBox B.b k) fun y =>
      if dot y ν < 0 ∧ ¬ inSquare ν l y then pair B x y else 0
    (vsum X (pair B x) + ext)/2 - eStar B

def cellInf (B : Bulk R) (root : R → R) (ν : P R) (l v : R) : Prop :=
  (∀ X, admissibleCell B root ν l X → ∃ q, limit (cellPartial B ν l X) q) ∧
  realInf (fun q => ∃ X, admissibleCell B root ν l X ∧ limit (cellPartial B ν l X) q) v

def tension (B : Bulk R) (root : R → R) (ν : P R) (c : R) : Prop :=
  ∃ f : R → R, (∃ L, 0 < L ∧ ∀ l, L ≤ l → cellInf B root ν l (f l)) ∧
    lowerLimit (fun l => f l / l) c

def wulff (c : P R → R) (x : P R) : Prop :=
  ∀ ν, unit ν → dot x ν ≤ c ν

def crystal (B : Bulk R) (root : R → R) (c : P R → R) (A : R) (u x : P R) : Prop :=
  ∃ w, wulff c w ∧ x = scale (root (B.b / A)) (rot u w)

-- Riemann sums of mesh 1/k on [-k,k)². These are used on bounded convex
-- sets and finite unions of triangles, with bounded continuous test functions.
def quad (f : P R → R) (k : Nat) : R :=
  let s : R := natR k
  let xs := List.range (2*k*k)
  let atIndex := fun i => (natR i : R)/s - s
  (vsum xs fun i => vsum xs fun j => f (atIndex i, atIndex j))/(s*s)

def weighted (S : P R → Prop) (φ : P R → R) (x : P R) : R :=
  if S x then φ x else 0

structure Surface (R : Type) where
  c : P R → R
  A : R

def Surface.correct (S : Surface R) (B : Bulk R) (root : R → R) : Prop :=
  (∀ ν, unit ν → tension B root ν (S.c ν)) ∧
  0 < S.A ∧ (∃ r : R, ∀ x, wulff S.c x → norm2 x < r) ∧
  limit (quad (weighted (wulff S.c) (fun _ => 1))) S.A

def relocate (root : R → R) (n : Nat) (p x : P R) : P R :=
  csub (scale (1 / root (natR n)) x) p

def closeSets (X : Config R) (K : P R → Prop) (d : R) : Prop :=
  (∀ x ∈ X, ∃ y, K y ∧ d2 x y < d*d) ∧
  (∀ y, K y → ∃ x ∈ X, d2 x y < d*d)

def lex (a b : P R) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
def bond (a b : P R) : Prop :=
  98^2 ≤ (100:R)^2 * d2 a b ∧ (100:R)^2 * d2 a b ≤ 102^2

def sixth (v : P R) : P R :=
  let q := rot (rot v v) v
  scale (1 / (norm2 v)^3) (rot q q)

def leftOf (a b x : P R) : Prop := 0 < cross (csub b a) (csub x a)

-- On the strictly 0.82-separated configurations required below all good
-- triangles must be Delaunay faces. Only open interiors are used.
def labelWitness (root : R → R) (n : Nat) (p : P R) (X : Config R) (x z : P R) : Prop :=
  let T := relocate root n p
  ∃ a ∈ X, ∃ d ∈ X, ∃ c ∈ X, lex a d ∧ lex a c ∧ leftOf a d c ∧
    bond a d ∧ bond d c ∧ bond c a ∧
    leftOf (T a) (T d) x ∧ leftOf (T d) (T c) x ∧ leftOf (T c) (T a) x ∧
    z = sixth (csub d a)

def label (root : R → R) (n : Nat) (p : P R) (X : Config R) (x : P R) : P R :=
  if h : ∃ z, labelWitness root n p X x z then Classical.choose h else origin

def test (φ : P R → R) : Prop :=
  (∃ B, ∀ x, modR (φ x) ≤ B) ∧
  ∀ x e, 0 < e → ∃ d : R, 0 < d ∧ ∀ y, d2 x y < d*d → close (φ y) (φ x) e

def jointAlong (B : Bulk R) (root : R → R) (S : Surface R) (X : Nat → Config R)
    (h : Nat → Nat) (p : Nat → P R) (u : P R) : Prop :=
      let K := crystal B root S.c S.A u
      (∀ φ, test φ → ∃ w, limit (quad (weighted K φ)) w ∧
        limit (fun j =>
          let n := h j
          (vsum (X n) (fun x => φ (relocate root n (p j) x))) / natR n) (w / B.b)) ∧
      ∃ err : Nat → R, limit err 0 ∧ ∀ j,
        let n := h j
        limit (quad (fun x =>
          root (d2 (label root n (p j) (X n) x)
                   (if K x then rot (rot u u) (rot (rot u u) (rot u u)) else origin)))) (err j)
def joint (B : Bulk R) (root : R → R) (S : Surface R) (X : Nat → Config R) : Prop :=
  ∀ f : Nat → Nat, Increasing f →
    ∃ (g : Nat → Nat) (p : Nat → P R) (u : P R), Increasing g ∧ unit u ∧
      jointAlong B root S X (fun j => f (g j)) p u

def shape (B : Bulk R) (root : R → R) (S : Surface R) (X : Nat → Config R) : Prop :=
  ∀ d : R, 0 < d → Eventually (fun n =>
    ∃ p u : P R, unit u ∧
      closeSets ((X n).map (relocate root n p)) (crystal B root S.c S.A u) d)

def expansion (B : Bulk R) (root : R → R) (S : Surface R) (F : Nat → R) : Prop :=
  limit (fun n => (F n - natR n * eStar B) / root (natR n)) (2 * root (S.A * B.b))

def GroundSequence (B : Bulk R) (F : Nat → R) (X : Nat → Config R) : Prop :=
  ∀ n, admissible n (X n) ∧ energy B (X n) = F n

def Conclusions (B : Bulk R) (root : R → R) (S : Surface R) (F : Nat → R) : Prop :=
  expansion B root S F ∧ ∀ X, GroundSequence B F X →
    shape B root S X ∧ joint B root S X

-- No assumption of minimizer existence, positive area, separation,
-- summability or the paper's major estimates in the premise of the target.
def MainTarget : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (root : K → K), RealField K root →
    ∃ (B : Bulk K) (S : Surface K) (F : Nat → K), B.correct ∧ S.correct B root ∧
      (∀ n, minimum B n (F n)) ∧
      (∀ n X, admissible n X → energy B X = F n →
        ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 82^2 < (100:K)^2 * d2 x y) ∧
      Conclusions B root S F

end
end PlanarLJ.Model

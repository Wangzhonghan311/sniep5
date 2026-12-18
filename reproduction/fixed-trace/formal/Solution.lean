module
public import Persistent
@[expose] public section
namespace Test5
noncomputable section

abbrev Spec := Fin 5 → ℝ
def Ordered (l : Spec) := l 1 ≤ l 0 ∧ l 2 ≤ l 1 ∧ l 3 ≤ l 2 ∧ l 4 ≤ l 3
def Realizable (l : Spec) : Prop :=
  ∃ M : Matrix (Fin 5) (Fin 5) ℝ, M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧
    M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i))

abbrev Assignment := Bool × Bool × Bool
def eq14 (U b c d : ℝ) (i : Assignment) (R : ℝ) : ℝ :=
  let f : ℝ := if i.1 then 1 else 0
  let j : ℝ := (1-f)/2
  let s := if i.2.1 then U-R else b
  let s' := if i.2.1 then b else U-R
  let t := if i.2.2 then c else d
  let t' := if i.2.2 then d else c
  let v := t-s+j
  let Y := s*t-j*v
  let X := f*(j+v)+j*v-Y-R*s'+(R+s')*t'
  f*(j*v-Y)-v*X+R*s'*t'

def candidates (U b c d : ℝ) : Set ℝ :=
  {R | ∃ i, eq14 U b c d i R = 0}

def pair (r a b c d z H : ℝ) : Prop :=
  let U := r+a
  let Q := c*d-b*(c+d)
  let C := b*c*d
  let K := U*(U-1)-Q-H
  let J := (U-1)*H-U*Q-C
  let L := U*C+Q*H
  let N := C*H
  let s := 6*z-2
  let D := -4*z^3+3*z^2+2*K*z-J
  let n := -z^2+2*z+2*K-3*J
  let B := s*(z^2-z)+n
  let W := (D+B)/2
  let Z := 2*W*(2*D+s*z^2)-2*n*D-L*s^2
  let Y := (W+D)*Z-2*W*D*B
  1/2 < z ∧ r*a ≤ H ∧ H ≤ d*(U-d) ∧
  n*Y^2=s*W*D*Z*(Z-D*B) ∧ N*s^3*B=8*D*n*W*B+(D*s+2*W*z*s-4*n*(W+D))*Z ∧
  0<D ∧ 0<B ∧ 0<Z ∧ 0<4*n ∧ 4*n≤s ∧ 0≤Y ∧ Y<D*Z

def criterion (l : Spec) : Prop :=
  let S := ∑ i, l i
  let r := l 0 / S
  let a := l 1 / S
  let b := l 2 / S
  let c := -l 3 / S
  let d := -l 4 / S
  0 ≤ l 0 + l 4 ∧ 0 ≤ S ∧ l 1 + l 4 ≤ S ∧
    (l 2 ≤ S ∨ (S = 0 ∧ 0 ≤ ∑ i, l i ^ 3) ∨
     (0 < S ∧ ((∃ R ∈ candidates (r+a) b c d, d ≤ R ∧ R ≤ r) ∨
       ∃ z H, pair r a b c d z H)))

def target : Prop :=
  (∀ l, Ordered l → (Realizable l ↔ criterion l)) ∧
  (∀ U b c d, 2 < U → U = c+d-b+1 →
    (candidates U b c d).Finite ∧ (candidates U b c d).ncard ≤ 16) ∧
  (∀ r a b c d, 2 < r+a →
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.Finite ∧
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.ncard ≤ 45)
end
end Test5

namespace Test5
theorem criterion_iff (l : Spec) (ho : Ordered l) : Realizable l ↔ criterion l :=
  Persistent.criterion_iff l ho
theorem reflection16 (U b c d : ℝ) (hu : 2 < U) (he : U=c+d-b+1) :
    (candidates U b c d).Finite ∧ (candidates U b c d).ncard ≤ 16 :=
  Persistent.reflection16 U b c d hu he

theorem pair45 (r a b c d : ℝ) (hu : 2 < r+a) :
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.Finite ∧
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.ncard ≤ 45 :=
  Persistent.pair45 r a b c d hu

theorem sniep5 : target := Persistent.sniep5
end Test5

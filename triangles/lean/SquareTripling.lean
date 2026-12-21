import SquareRecurrence

/-!
# Tripling and the recurrence

The first pair of identities is the addition formula with denominators
cleared on v² = u(u-a)(u+b), where s is the abscissa of twice the point.
The second calculation substitutes the Pythagorean coordinates into the
three factors of the tripling formula. No group law is assumed in Lean.
-/

namespace TriangleArticle.Recurrence

section
variable {K : Type*} [CommRing K]

/-- With d = s-u and g = v², the slope from P to 2P is -l/(2vd).
The identities clear the two coordinates of the third multiple,
p²/(u d²) and -p r t/(v d³), respectively. -/
theorem triple_chord (a b u s : K)
    (hs : 4 * (u*(u-a)*(u+b)) * s = (u^2+a*b)^2) :
    let g := u*(u-a)*(u+b)
    let d := s-u
    let l := 4*g + (3*u^2+2*(b-a)*u-a*b)*d
    let p := u*s+a*b
    let r := u*s-a*(u+s+b)
    let t := u*s+b*(u+s-a)
    u*(l^2-4*g*d^2*(b-a+s+u)) = 4*g*p^2 ∧
    l*(u^2*d^2-p^2)+2*g*u*d^3 = 2*u*p*r*t := by
  dsimp only
  constructor
  · linear_combination u*(-4*a*b-4*a*u+4*b*u+3*u^2+2*u*s-s^2)*hs
  · linear_combination (-a*b*u-a*b*s+u^3-3*u^2*s)*hs

end

/-- Set u = w/y² and s = D²/H. The last three equations identify
the three numerator factors of the signed tripling formula. -/
theorem triple_coordinates (A B x y : ℤ) :
    let M := f A B x y
    let D := d A B x y
    let H := 4*x^2*y^2*(x^2-y^2)
    let a := A*M
    let b := B*M
    let w := a*x^2
    let C := w*(w-a*y^2)*(w+b*y^2)
    C = (A*M^2*x)^2*(x^2-y^2) ∧
    H*(w^2+a*b*y^4)^2 = 4*y^2*C*D^2 ∧
    D^2*y^2-w*H = y^2*q A B x y ∧
    w*D^2+a*b*y^2*H = w*p A B x y ∧
    w*D^2-a*(w*H+D^2*y^2+b*y^2*H) = (w-a*y^2)*r A B x y ∧
    w*D^2+b*(w*H+D^2*y^2-a*y^2*H) = (w+b*y^2)*t A B x y := by
  dsimp only [p, q, r, t, f, d]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

end TriangleArticle.Recurrence

#print axioms TriangleArticle.Recurrence.triple_chord
#print axioms TriangleArticle.Recurrence.triple_coordinates

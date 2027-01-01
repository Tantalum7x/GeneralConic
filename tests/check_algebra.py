"""Independent exact-algebra checks of the identities in the paper and the proofs. Not a substitute for the Lean kernel."""
from pathlib import Path
from sympy import Matrix, Poly, Rational as R, S, cancel, expand, sign, simplify, sqrt, symbols
import re
import unittest


A, B, C, D, E, F, x, y, k, a, b, c, u, v, t = symbols("A B C D E F x y k a b c u v t", real=True)
coeff = (A, B, C, D, E, F)
matrix = Matrix([[A, B/2, D/2], [B/2, C, E/2], [D/2, E/2, F]])
delta = B**2 - 4*A*C
eta = A + C
alpha = B*D*E - A*E**2 - C*D**2
det = (alpha - F*delta)/4
rad = delta + eta**2
shifted = F - alpha/delta
poly = delta*t**2 - 4*rad*t + 4*rad
small = D**2 + E**2 - 4*F*eta
quad = A*x**2 + B*x*y + C*y**2
curve = quad + D*x + E*y + F
dx, dy = curve.diff(x), curve.diff(y)
normal = a*a + b*b
line = a*x + b*y + c
locus = normal*((x-u)**2+(y-v)**2) - t*line**2
basis = [x*x, x*y, y*y, x, y, 1]
matched = dict(zip(coeff, [Poly(locus, x, y).coeff_monomial(m) for m in basis]))


def data(numbers):
    return dict(zip(coeff, map(S, numbers)))


def kind(q):
    if q[A] == q[B] == q[C] == 0:
        return None
    d, z, r = (i.subs(q) for i in (delta, alpha, small))
    if d == 0:
        if z != 0:
            return 'parabola'
        return {1: 'parallel', 0: 'coincident', -1: 'imaginaryParallel'}[sign(r)]
    f = shifted.subs(q)
    if d > 0:
        return 'intersecting' if f == 0 else 'hyperbola'
    return {-1: 'ellipse', 0: 'point', 1: 'imaginaryEllipse'}[sign(q[A]*f)]


def eccentricity_sq(q):
    d = delta.subs(q)
    if d == 0:
        return S.One
    e = eta.subs(q)
    z = rad.subs(q)
    return simplify((2*z+2*sign(e*det.subs(q))*abs(e)*sqrt(z))/d)


def manuscript_pairs(q):
    """Evaluate the piecewise formulas of Theorems 4.1 and 4.2. Input: a nondegenerate noncircular conic with real points."""
    aa, bb, cc, dd, ee, ff = (q[i] for i in coeff)
    disc, trace = delta.subs(q), eta.subs(q)
    lam = -sign(det.subs(q))
    t0 = eccentricity_sq(q)
    if disc == 0:
        # Equations (4.1)-(4.3), including both directions without a cross term.
        a0 = sqrt(abs(cc))
        b0 = sqrt(abs(aa)) if bb == 0 else -sign(trace*bb)*sqrt(abs(aa))
        n = a0**2+b0**2
        z = a0*dd+b0*ee
        c0 = ff*n/z-(dd**2+ee**2)/(4*sign(trace)*z)
        yield lam, (a0, b0, c0, -(lam*dd/2+a0*c0)/n, -(lam*ee/2+b0*c0)/n)
        return
    if bb == 0:
        # A unit normal changes the ratio of the six coefficients. The signs of the focus and the directrix must agree.
        h = (bb*ee-2*cc*dd)/(-disc)
        j = (bb*dd-2*aa*ee)/(-disc)
        f = shifted.subs(q)
        for s in (1, -1):
            if -f/aa > -f/cc:
                offset = sqrt((aa-cc)*f/(aa*cc))
                yield 1/cc, (1, 0, -h+s*f/(aa*offset), h+s*offset, j)
            else:
                offset = sqrt((cc-aa)*f/(aa*cc))
                yield 1/aa, (0, 1, -j+s*f/(cc*offset), h, j+s*offset)
        return
    if trace != 0:
        a0 = sqrt(abs(((t0-1)*aa+cc)/(t0*(2-t0))))
        b0 = -sign(lam*bb)*sqrt(abs(((t0-1)*cc+aa)/(t0*(2-t0))))
    elif aa == 0:
        a0, b0 = sqrt(abs(bb))/2, -lam*bb/(2*sqrt(abs(bb)))
    else:
        ratio = (2*aa-lam*sqrt(disc))/bb
        b0 = sqrt(lam*aa/(1-ratio**2))
        a0 = ratio*b0
    n = a0**2+b0**2
    linear = lam*t0*(a0*dd+b0*ee)/n
    constant = (dd**2+ee**2)/(4*n)-lam*ff
    for s in (1, -1):
        c0 = (-linear+s*sqrt(linear**2-4*(t0**2-t0)*constant))/(2*(t0**2-t0))
        yield lam, (a0, b0, c0, -(lam*dd/2+a0*c0*t0)/n, -(lam*ee/2+b0*c0*t0)/n)


class ExactChecks(unittest.TestCase):
    def equal(self, left, right):
        self.assertEqual(cancel(expand(left-right)), 0)

    def test_invariants(self):
        self.equal(matrix.det(), det)
        self.equal(rad, (A-C)**2+B**2)
        self.equal(det, -delta*shifted/4)
        scale = {i: k*i for i in coeff}
        self.equal((eta*det).xreplace(scale), k**4*eta*det)
        self.equal(poly.xreplace(scale), k**2*poly)

    def test_center(self):
        h = (B*E-2*C*D)/(-delta)
        j = (B*D-2*A*E)/(-delta)
        self.equal(dx.xreplace({x: h, y: j}), 0)
        self.equal(dy.xreplace({x: h, y: j}), 0)
        self.equal(curve.xreplace({x: x+h, y: y+j}), quad+shifted)
        self.equal(curve.xreplace({x: 2*u-x, y: 2*v-y})-curve,
                   dx.xreplace({x:u,y:v})*(2*u-2*x)+dy.xreplace({x:u,y:v})*(2*v-2*y))

    def test_matching(self):
        self.equal(curve.xreplace(matched), locus)
        self.equal(delta.xreplace(matched), 4*normal**2*(t-1))
        self.equal(eta.xreplace(matched), normal*(2-t))
        self.equal(rad.xreplace(matched), (normal*t)**2)
        self.equal(poly.xreplace(matched), 0)
        self.equal(det.xreplace(matched), -normal**2*t*(a*u+b*v+c)**2)

    def test_point_certificate(self):
        self.equal(-4*det - (A*dy**2-B*dx*dy+C*dx**2), delta*curve)
        self.equal(curve.xreplace({x: (2*C*D-B*E)*t, y: (2*A*E-B*D)*t}),
                   delta*alpha*t**2-2*alpha*t+F)
        self.equal(eta*(A*dy**2-B*dx*dy+C*dx**2),
                   (C*dx-B*dy/2)**2 + (A*dy-B*dx/2)**2 - delta/4*(dx**2+dy**2))

    def test_pair_recovery(self):
        H, L, U = 4*normal*(t**2-t), 4*t*(a*D+b*E), D**2+E**2-4*normal*F
        r = H*c**2 + L*c + U
        axes = {i: matched[i] for i in (A,B,C)}
        self.equal(L**2-4*H*U, -64*t*det.xreplace(axes))
        self.equal(alpha.xreplace(axes).subs(t,1), -(a*D+b*E)**2)
        center = {u: -(D/2+a*c*t)/normal, v: -(E/2+b*c*t)/normal}
        self.equal(locus.xreplace(center) - curve.xreplace(axes), r/(4*normal))
        c0 = F*normal/(a*D+b*E) - (D**2+E**2)/(4*(a*D+b*E))
        self.equal(r.subs({t: 1, c: c0}), 0)
        self.equal(4*H*r, (2*H*c+L)**2-(L**2-4*H*U))

    def test_angles(self):
        r = symbols('r', real=True)
        maps = {x: a-b*r, y: b+a*r}
        self.equal(quad.xreplace(matched), (a*y-b*x)**2-(t-1)*(a*x+b*y)**2)
        self.equal(quad.xreplace(matched).xreplace(maps).subs(t,1+r**2), 0)
        self.equal((a*x+b*y).xreplace(maps), normal)
        self.equal((x**2+y**2).xreplace(maps), normal*(1+r**2))
        self.equal((a-b*r)*(a+b*r)+(b+a*r)*(b-a*r), normal*(1-r**2))
        self.equal((1+(2-t)/t)/2, 1/t)

    def test_two_branches(self):
        H,L,U,z = symbols("H L U z", real=True)
        d = -L/H-c
        self.equal((H*z*z+L*z+U)-H*(z-c)*(z-d), H*c*c+L*c+U)
        self.equal((2*H*c+L)**2-4*H*(H*c*c+L*c+U), L*L-4*H*U)
        self.equal((-(D/2+a*c*t)/normal+(D/2+a*d*t)/normal)*a +
                   (-(E/2+b*c*t)/normal+(E/2+b*d*t)/normal)*b, -t*(c-d))

    def test_construction(self):
        # Normalize, construct the normal vector, solve for the constant term; check boundary branches and rescaling.
        cases = [(225,-240,64,986,-1836,-3179), (5,12,0,-13,-24,5),
                 (43,14*sqrt(3),57,-14*sqrt(3),-114,-519),
                 (0,0,1,1,0,0), (1,0,0,0,1,0),
                 (0,1,0,0,0,-1), (1,2,-1,0,0,-1),
                 (4,0,1,0,0,-4), (1,0,4,0,0,-4), (1,0,-1,0,0,1)]
        for vals in cases:
            q = data(vals)
            for k0 in [1,-1]:
                orig = {j:k0*q[j] for j in coeff}
                scale = -sign(det.subs(orig))
                q0 = {j:scale*orig[j] for j in coeff}
                s0 = sqrt(rad.subs(q0))
                N = (s0+eta.subs(q0))/2
                T = simplify(s0/N)
                self.assertEqual(simplify(T-eccentricity_sq(orig)), 0)
                a0 = sqrt(simplify((N-q0[A])/T))
                b0 = (-q0[B]/(2*T*a0)) if a0 != 0 else sqrt((N-q0[C])/T)
                H = 4*N*(T*T-T)
                L = 4*T*(a0*q0[D]+b0*q0[E])
                U = q0[D]**2+q0[E]**2-4*N*q0[F]
                self.assertGreater(simplify(L*L-4*H*U), 0)
                roots = [-U/L] if H==0 else [(-L+j*sqrt(simplify(L*L-4*H*U)))/(2*H)
                                              for j in [1,-1]]
                self.assertEqual(len(roots), 1 if delta.subs(orig)==0 else 2)
                for c0 in roots:
                    p = {a:a0,b:b0,t:T,c:c0,u:-(q0[D]/2+a0*c0*T)/N,v:-(q0[E]/2+b0*c0*T)/N}
                    for i in coeff:
                        self.assertEqual(simplify(matched[i].subs(p)-q0[i]), 0)

    def test_conjugate(self):
        other = {F: F-2*shifted}
        self.equal(det.xreplace(other), -det)
        self.equal(shifted.xreplace(other), -shifted)
        for d in (1,-1):
            e1 = (2*rad+2*d*eta*sqrt(rad))/delta
            e2 = (2*rad-2*d*eta*sqrt(rad))/delta
            self.equal(delta*(t-e1)*(t-e2), poly)
            self.equal(e1+e2, e1*e2)
        self.assertEqual(eccentricity_sq(data((1,0,-1,0,0,-1))), 2)
        self.assertEqual(eccentricity_sq(data((1,0,-1,0,0,1))), 2)

    def test_classification(self):
        for values in [(0,0,0,1,-2,3), (0,0,0,0,0,1), (0,0,0,0,0,0)]:
            self.assertIsNone(kind(data(values)))
        samples = {
            'ellipse': (4,0,1,0,0,-4), 'imaginaryEllipse': (4,0,1,0,0,4),
            'point': (1,0,1,0,0,0), 'hyperbola': (1,0,-1,0,0,-1),
            'intersecting': (0,1,0,0,0,0), 'parabola': (0,0,1,1,0,0),
            'parallel': (1,2,1,0,0,-1), 'coincident': (1,2,1,0,0,0),
            'imaginaryParallel': (1,2,1,0,0,1)
        }
        for wanted, values in samples.items():
            for scale in [1, -3]:
                q = data([scale*i for i in values])
                self.assertEqual(kind(q), wanted)
                self.assertEqual(det.subs(q)==0, wanted in
                    ('point','intersecting','parallel','coincident','imaginaryParallel'))
        self.equal(4*A*quad, (2*A*x+B*y)**2 - delta*y**2)
        self.equal((2*A*E-B*D)**2, D**2*delta-4*A*alpha)
        self.equal((2*C*D-B*E)**2, E**2*delta-4*C*alpha)
        self.equal(4*A*curve-(2*A*x+B*y+D)**2+D**2-4*A*F,
                   2*y*(2*A*E-B*D)-y**2*delta)
        self.equal(4*C*curve-(B*x+2*C*y+E)**2+E**2-4*C*F,
                   2*x*(2*C*D-B*E)-x**2*delta)
        self.equal(quad, C*(y+(B+sqrt(delta))*x/(2*C))*(y+(B-sqrt(delta))*x/(2*C)))

    def check_solution(self, q, target, expected, values, scale):
        self.assertEqual(kind(q), target)
        self.equal(eccentricity_sq(q), expected)
        values = dict(zip((a,b,c,u,v), values))
        values[t] = expected
        self.assertNotEqual(simplify((a*u+b*v+c).subs(values)), 0)
        self.assertGreater(normal.subs(values), 0)
        for i in coeff:
            self.equal(matched[i].subs(values), scale*q[i])
        self.equal(locus.subs(values), scale*curve.subs(q))

    def test_example_one(self):
        q = data((225,-240,64,986,-1836,-3179))
        self.equal(alpha.subs(q), -386201104)
        self.check_solution(q, 'parabola', 1, (8,15,102,-R(77,17),-R(36,17)), 1)

    def test_manuscript_branches(self):
        cases = [
            ('parabola', (0,0,1,1,0,3)), ('parabola', (1,0,0,0,1,-2)),
            ('parabola', (1,2,1,2,-2,3)),
            ('ellipse', (1,0,4,-2,-8,1)), ('ellipse', (4,0,1,-8,-2,1)),
            ('hyperbola', (1,0,-1,0,0,-1)), ('hyperbola', (1,0,-1,0,0,1)),
            ('ellipse', (5,6,5,0,0,-8)), ('hyperbola', (5,12,0,-13,-24,5)),
            ('hyperbola', (0,4,0,8,-4,-12)), ('hyperbola', (3,8,-3,0,0,-1)),
            ('hyperbola', (3,-8,-3,0,0,1))
        ]
        for target, values in cases:
            for factor in (1, -3):
                with self.subTest(values=values, factor=factor):
                    q = data([factor*i for i in values])
                    pairs = list(manuscript_pairs(q))
                    self.assertEqual(len(pairs), 1 if target == 'parabola' else 2)
                    if len(pairs) == 2:
                        self.assertNotEqual(simplify(pairs[0][1][2]-pairs[1][1][2]), 0)
                    for scale, solution in pairs:
                        self.assertEqual(sign(scale), -sign(det.subs(q)))
                        self.check_solution(q, target, eccentricity_sq(q), solution, scale)

    def test_example_two(self):
        q = data((5,12,0,-13,-24,5))
        self.equal(det.subs(q), 36)
        for solution in [(3,2,-R(25,6),R(3,2),-R(11,12)),(3,2,-R(11,2),R(5,2),-R(1,4))]:
            self.check_solution(q, 'hyperbola', R(13,4), solution, -R(13,4))
        q2 = {**q, F: q[F]-2*shifted.subs(q)}
        self.equal(eccentricity_sq(q2), R(13,9))

    def test_example_three(self):
        z = sqrt(3)
        q = data((43,14*z,57,-14*z,-114,-519))
        self.equal(det.subs(q), -1327104)
        for r in [sqrt(7), -sqrt(7)]:
            self.check_solution(q, 'ellipse', R(7,16),
                (z,-1,1+32*r/7,-z*r/2,(2+r)/2), R(1,16))

    def test_manuscript_issues(self):
        q = data((0,0,1,1,0,0))
        self.equal(alpha.subs(q), -1)
        self.equal(det.subs(q), -R(1,4))
        self.equal((-sign(eta)*(sqrt(abs(A))*E-sign(eta*B)*sqrt(abs(C))*D)**2).subs(q), 0)
        # Section 4.2 uses (aD+bE)^2 = -lambda*alpha; here a = 1, b = 0, lambda = 1.
        self.equal(((1*D+0*E)**2 + alpha).subs(q), 0)
        self.equal(expand((a*D+b*E)**2 + k*alpha
                          - D**2*(a*a-k*C) - E**2*(b*b-k*A) + D*E*(-2*a*b-k*B)), 0)
        self.equal(quad.subs({A:0,B:1,C:1,x:1,y:1}), 2)
        self.equal(((y-x)*y).subs({x:1,y:1}), 0)
        # Case 2 of Appendix A: m, n = (-B +- sqrt(Delta))/(2C), with minus signs in the factors.
        m, n = ((-B+sqrt(delta))/(2*C), (-B-sqrt(delta))/(2*C))
        self.equal(simplify(expand(C*(y-m*x)*(y-n*x)) - quad), 0)
        # Equation (A.2) of Case 1 of Appendix A and the identities that follow it.
        self.equal(expand(4*A*curve - ((2*A*x+B*y+D)**2 - delta*y**2
                          + 2*(2*A*E-B*D)*y - (D**2-4*A*F))), 0)
        self.equal(expand(4*A*alpha + (2*A*E-B*D)**2 - D**2*delta), 0)
        self.equal(expand(small - (D**2-4*A*F) - (E**2-4*C*F)), 0)
        # Example 2 with the subscripts of the paper: c1 is the plus root.
        for z, n, X, Y in [(-25*sqrt(13)/39,-R(25,6),R(3,2),-R(11,12)),
                           (-11*sqrt(13)/13,-R(11,2),R(5,2),-R(1,4))]:
            self.equal(z*sqrt(13)/2, n)
            self.equal(-(R(13,2)+6*sqrt(13)/13*z*R(13,4))/4, X)
            self.equal(-(12+4*sqrt(13)/13*z*R(13,4))/4, Y)

    def test_explicit_order(self):
        # Check each whole pair for the plus and the minus root; foci and directrices must not be ordered separately.
        cases = [
            ((225,-240,64,986,-1836,-3179), 1,
             [(8,15,102,-R(77,17),-R(36,17))]),
            ((5,12,0,-13,-24,5), sqrt(13)/2,
             [(3,2,-R(25,6),R(3,2),-R(11,12)), (3,2,-R(11,2),R(5,2),-R(1,4))]),
            ((43,14*sqrt(3),57,-14*sqrt(3),-114,-519), R(1,4),
             [(sqrt(3),-1,1+32*r/7,-sqrt(3)*r/2,(2+r)/2) for r in (-sqrt(7),sqrt(7))])
        ]
        for values, factor, wanted in cases:
            observed = list(manuscript_pairs(data(values)))
            self.assertEqual(len(observed), len(wanted))
            for (_, pair), expected in zip(observed, wanted):
                for i, value in enumerate(pair):
                    self.equal(value*(factor if i < 3 else 1), expected[i])

    def test_rotations(self):
        cases = [
            ((225,-240,64,986,-1836,-3179), R(15,17), -R(8,17), 289*((u+3)**2-4*(v+5))),
            ((5,12,0,-13,-24,5), 3/sqrt(13), 2/sqrt(13),
             9*(u-29/(6*sqrt(13)))**2-4*(v+23/(4*sqrt(13)))**2-1),
            ((43,14*sqrt(3),57,-14*sqrt(3),-114,-519), R(1,2), sqrt(3)/2,
             64*(u-sqrt(3)/2)**2+36*(v-R(1,2))**2-576)
        ]
        for values, co, si, target in cases:
            self.equal(co**2+si**2, 1)
            self.equal(curve.subs(data(values)).xreplace({x:co*u-si*v, y:si*u+co*v}), target)

    def test_radical_source(self):
        # Take the radical of Theorem 16(i) in the journal web page of reference [13] and compare the two components.
        q = data((43,14*sqrt(3),57,-14*sqrt(3),-114,-519))
        radical = sqrt(rad.subs(q))
        du = sqrt(2*(q[A]-q[C]-radical)*det.subs(q))/delta.subs(q)
        dv = -sqrt(2*(q[C]-q[A]-radical)*det.subs(q))/delta.subs(q)
        self.equal(du, -sqrt(21)/4)
        self.equal(dv, sqrt(7)/4)
        self.equal(du**2+dv**2, R(7,4))
        self.equal((2*du)**2+(2*dv)**2, 7)
        for z in (1,-1):
            correct = (sqrt(3),-1,1+z*32*sqrt(7)/7,2*z*du,1+2*z*dv)
            self.check_solution(q, 'ellipse', R(7,16), correct, R(1,16))
            wrong = dict(zip((a,b,c,u,v,t), (*correct[:3],z*du,1+z*dv,R(7,16))))
            self.assertNotEqual(simplify(matched[D].subs(wrong)-q[D]/16), 0)

    def test_sources(self):
        root = Path(__file__).resolve().parents[1]
        paths = [f for p in (root,root/'GeneralConic',root/'Examples',root/'tests')
                 for f in p.glob('*.lean')]
        modules = {'.'.join(f.relative_to(root).with_suffix('').parts) for f in paths}
        for path in paths:
            text = path.read_text(encoding='utf-8')
            self.assertNotRegex(text, r'\b(sorry|admit|axiom|native_decide|unsafe)\b')
            for mod in re.findall(r'^import (\S+)', text, re.MULTILINE):
                self.assertTrue(mod=='Mathlib' or mod in modules, mod)


if __name__ == '__main__':
    unittest.main()

"""Exact regression cases for the rational dispatcher and its branch tests."""
from itertools import product
from math import gcd, lcm
from operator import attrgetter
import subprocess
import sys

import sympy as s
from core_solver import IsolatedField, pol, projection, shift, solve as solve_core, spectrum_poly
from sniep5 import pol as reflect_poly, r as r_symbol, root_cells, sign_cell, solve
import weak_fixed_shift

def check_weak_endpoint():
    coefficients = [1, -3, -477, 859, 45720, -202500]
    parameters = (3, -477, -859, 45720, 202500)
    j = s.Rational(19, 2)
    H, K, guards = pol(j, *map(s.Integer, parameters))
    assert (H, K) == (0, 0)
    assert [s.sign(g) for g in guards] == [1, 1, 1, 1, 0, 0, 1]
    assert solve_core(coefficients)['status'] == 'UNSAT_TEMPLATE'
    weak = weak_fixed_shift.solve(*parameters)
    assert weak['status'] == 'SAT'
    witness, = [w for w in weak['witnesses'] if w['j_interval'] == [str(j)] * 2]
    assert (witness['h'], witness['k'], witness['L']) == ('1', '1', '10')
    assert witness['edges2'] == ['99', '90', '110', '90', '90']
    print('PASS u=0, j=19/2: strict C rejected; weak endpoint reconstructed', flush=True)


def evaluate_integer_polynomial(coefficients, x):
    value = 0
    for coefficient in coefficients:  # descending powers
        value = value*x + coefficient
    return value


def check_substitution(rows, factor, numerator, denominator):
    """Prove f divides T = D^m P(N/D,u) by exact polynomial interpolation.

    The integer polynomial T has degree at most b. At b+1 consecutive nodes
    its quotient values T(x)/f(x) must interpolate to degree <= b-deg(f).
    Vanishing forward differences prove the identity, including at the root.
    This avoids large rational intermediate coefficients in QQ[u]/(f).
    """
    coefficients = []
    for row in rows:  # ascending powers of j; core clears scalar denominators
        assert all(c.denominator == 1 for c in row.values())
        coefficients.append([int(row.get((k,), 0)) for k in range(row.degree(), -1, -1)]
                            if row else [])
    m = len(rows)-1
    bound = max(len(row)-1 + i*(len(numerator)-1) + (m-i)*(len(denominator)-1)
                for i, row in enumerate(coefficients) if row)
    values = []
    for x in range(bound+1):
        n = evaluate_integer_polynomial(numerator, x)
        d = evaluate_integer_polynomial(denominator, x)
        value = evaluate_integer_polynomial(coefficients[-1], x)
        power = 1
        for row in reversed(coefficients[:-1]):
            power *= d
            value = value*n + power*evaluate_integer_polynomial(row, x)
        quotient, remainder = divmod(value, evaluate_integer_polynomial(factor, x))
        assert remainder == 0
        values.append(quotient)
    for _ in range(bound-(len(factor)-1)+1):
        values = [b-a for a, b in zip(values, values[1:])]
    assert not any(values)


def check_c_witness(coefficients, result, j_scale):
    assert result['status'] == 'SAT'
    witness = result['records'][-1]
    assert witness['method'] == 'S1_exact_interval'
    ring, _, h, k, _, _, delta, active, C, D, mode = projection(coefficients)
    assert mode == 'quotient144_plus_delta'
    quotient = s.Poly(active.exquo(delta).as_expr(), domain=s.QQ)
    factors = quotient.factor_list()[1]
    assert sorted((p.degree(), m) for p, m in factors) == [(6, 2), (12, 2), (108, 1)]
    lo, hi = map(s.Rational, witness['u_interval'])
    assert 0 <= lo < hi < -s.Rational(coefficients[1], 5)
    square_free = quotient.sqf_part()
    assert len(square_free.intervals(inf=lo, sup=hi)) == 1
    f, = [p for p, _ in factors if p.degree() == 108]
    assert f.intervals(inf=lo, sup=hi)
    assert f.monic().all_coeffs() == s.Poly.from_list(
        list(map(s.Rational, witness['u_polynomial_desc'])), f.gen).monic().all_coeffs()
    modulus = ring.from_expr(f.as_expr())
    n, d = (-C) % modulus, D % modulus
    assert d and delta % modulus
    # Clear a common scalar in the exported N,D; check against S1 before use.
    exported = witness['j_rational_function']

    def descending(poly, key):
        entries = list(map(s.Rational, exported[key]))
        assert ring.from_dict({(i,): s.QQ.convert(v) for i, v in enumerate(entries)}) == poly
        return list(reversed(entries))

    num = descending(n, 'numerator_lowfirst')
    den = descending(d, 'denominator_lowfirst')
    scale = lcm(*(v.q for v in num+den))
    content = gcd(*(int(v*scale) for v in num+den))
    num, den = [[int(v*scale)//content for v in row] for row in (num, den)]
    factor = [int(v) for v in f.clear_denoms(convert=True)[1].primitive()[1].all_coeffs()]
    check_substitution(h, factor, num, den)
    check_substitution(k, factor, num, den)

    # Round the solver's certified 4096-bit enclosure out to a short rational
    # interval, then test the original seven expressions on the printed box.
    jmin, jmax = [s.Rational(v, 2**witness['precision']) for v in map(int, witness['j_dyadic'])]
    lower, upper = s.floor(jmin*j_scale), s.ceiling(jmax*j_scale)
    jbox = s.AccumBounds(lower/j_scale, upper/j_scale)
    _, _, guards = pol(jbox, *shift(coefficients, s.AccumBounds(lo, hi), s.QQ))
    signs = [s.sign(guard.min) for guard in guards]
    assert signs == witness['signs'] == [1]*7
    print(f'PASS C: square-free quotient degree {square_free.degree()}, factor {f.degree()}, '
          f'u=[{lo},{hi}], j=[{lower}/{j_scale},{upper}/{j_scale}], '
          f'H_n=K_n=0, strict guard signs {signs}', flush=True)


def reflection_terms(rho, mu, beta, q, k, tau, r):
    d = q-mu
    A = 2*(r+d)
    Y = k*(rho+beta)-rho*beta-mu*q+tau*d+2*(tau-d)*r-4*r**2
    B = Y+A*(tau-4*r-d)
    C = -(2*r+d)*Y-(tau-2*r)*mu*q+rho*beta*k
    U = A*r**2+B*r+C
    return Y, Y+A*r, B, B+2*A*r, B-2*Y, C, U, B**2-4*A*C


def minimum_may_be_nonpositive(terms, lower, upper):
    """Necessary sign alternatives for min F <= 0 on the feasible interval."""
    Y, _, B, derivative_right, derivative_left, C, U, discriminant = terms
    vertex = upper(derivative_right) >= 0 and upper(discriminant) >= 0
    if lower(U) <= 0:
        return True
    at_nonnegative_Y = lower(C) <= 0 or (lower(B) <= 0 and vertex)
    at_negative_Y = lower(derivative_left) <= 0 and vertex
    return ((upper(Y) >= 0 and at_nonnegative_Y)
            or (lower(Y) < 0 and at_negative_Y))


def check_rational_example(spectrum, result):
    values = list(map(s.Integer, spectrum))
    rho, a, b, ns, nl = values
    tau = sum(values)
    cubic_sum = sum((v-tau/5)**3 for v in values)
    coefficients = spectrum_poly(values).all_coeffs()
    assert coefficients == [1, -286, -1096441, 201565870, 245411448000, -64536318000000]
    assert cubic_sum == -s.Rational(725520708, 25)
    assert result['reflection']['status'] == 'UNSAT_R'
    cases = product([(a, b), (b, a)], [(-ns, -nl), (-nl, -ns)])
    counts = []
    records = result['reflection']['records']
    assert len(records) == 4
    for ((mu, beta), (q, k)), record in zip(cases, records):
        polys = list(map(reflect_poly, reflection_terms(rho, mu, beta, q, k, tau, r_symbol)))
        cells = root_cells(polys, tau/2)
        assert record == {'status': 'UNSAT_BRANCH', 'cells': len(cells)}
        for f, iv in cells:
            signs = [sign_cell(f, iv, p) for p in polys]
            assert signs[1] >= 0 and not minimum_may_be_nonpositive(signs, int, int)
        counts.append(len(cells))
    assert counts == [7, 11, 7, 11]
    print(f'PASS rational example: coefficients {coefficients}, Z cubic sum {cubic_sum}, '
          f'R sign cells {counts}, F>0 throughout each feasible interval', flush=True)
    check_c_witness(coefficients, result['core'], 10)


def exclude_integer_reflections(rho, mu, beta, q, k, tau):
    """Cover the closed r interval by boxes failing the necessary R inequalities."""
    d = q - mu
    assert d.min > 0
    pending = [(s.S.Zero, tau / 2, 0)]
    count = 0
    while pending:
        lo, hi, depth = pending.pop()
        r = s.AccumBounds(lo, hi)
        terms = reflection_terms(rho, mu, beta, q, k, tau, r)
        if not minimum_may_be_nonpositive(terms, attrgetter('min'), attrgetter('max')):
            count += 1
            continue
        if depth == 16:
            raise ValueError(f'R exclusion unresolved on [{lo}, {hi}]')
        mid = (lo+hi)/2
        pending.extend([(lo, mid, depth+1), (mid, hi, depth+1)])
    return count


def check_integer_example(x):
    matrix = s.Matrix([[5,12,0,0,13], [12,0,15,0,0], [0,15,0,12,0],
                       [0,0,12,3,14], [13,0,0,14,0]])
    coefficients = [1, -8, -863, 4439, 152046, -1120815]
    assert matrix.charpoly(x).all_coeffs() == coefficients
    poly = s.Poly.from_list(coefficients, x, domain=s.QQ)
    tau = -poly.nth(4)
    centered = poly.shift(tau/5)
    assert centered.nth(4) == 0
    cubic_sum = -3*centered.nth(2)  # Newton's identity at zero trace
    assert cubic_sum == -s.Rational(16101, 25)
    roots = poly.intervals(eps=s.Rational(1, 10**8))
    assert len(roots) == 5 and all(mult == 1 for _, mult in roots)
    rho, a, b, ns, nl = [s.AccumBounds(*iv) for iv, _ in reversed(roots)]
    assert b.min > tau > 0 and ns.max < 0 and rho.min >= -nl.min
    assert rho.min + b.min + ns.min > 0
    covers = [exclude_integer_reflections(rho, mu, beta, q, k, tau)
              for mu, beta in [(a, b), (b, a)]
              for q, k in [(-ns, -nl), (-nl, -ns)]]
    assert covers == [23, 178, 21, 74]
    print(f'PASS integer example: coefficients {coefficients}, Z cubic sum {cubic_sum}, '
          f'R closed boxes {covers}, F>0 throughout each feasible interval', flush=True)
    print('PASS isolating eigenvalue intervals (descending):',
          [tuple(map(str, iv)) for iv, _ in reversed(roots)], flush=True)
    check_c_witness(coefficients, solve_core(coefficients), 10000)


def run():
    if not __debug__:
        raise RuntimeError('Run solver regressions with Python assertions enabled')
    for name,l,st,br in [
        ('negative_basic',[1,1,1,-1,-2],'UNSAT','necessary_conditions'),
        ('exterior',[1,'1/9007199254740992','-1/36028797018963968','-1/36028797018963968',-1],'SAT','exterior'),
        ('zero_trace',[4,-1,-1,-1,-1],'SAT','zero_trace'),
        ('R_boundary',['1','2/5','2/5','-169/310','-9/10'],'SAT','R'),
        ('Z_shift',[101,31,21,-69,-79],'SAT','Z'),
        ('C_positive',[1000,363,350,-680,-747],'SAT','C'),
        ('global_negative',[100,49,49,-97,-98],'UNSAT','all_branches_rejected'),
        ('JKS_2026',[200,100,99,-154,-155],'UNSAT','all_branches_rejected'),
        ('Petkov_interior',[1000,350,350,-714,-714],'SAT','R'),
        ('Petkov_exact_boundary',[140,49,49,-100,-100],'SAT','R'),
        ('Petkov_exterior',[1000,350,350,-715,-715],'UNSAT','all_branches_rejected'),
        ('Petkov_exterior_scaled_1e21',[10**21*n for n in (1000,350,350,-715,-715)],'UNSAT','all_branches_rejected')]:
        res=solve(l);assert (res['status'],res['branch'])==(st,br),(name,res);print('PASS',name,st,br,flush=True)
        if name == 'JKS_2026':
            assert [r['cells'] for r in res['reflection']['records']] == [7, 9, 7, 9]
        if name == 'C_positive':
            check_rational_example(l, res)
    c=[1,-1,s.Rational('-170617261/17280000'),s.Rational('175417261/25920000'),s.Rational('811803656319311023/41654476800000000'),s.Rational('-661331008442099161/39988297728000000')]
    x=s.Symbol('x');p=s.Poly.from_list(c,x)
    for u in (s.S.Zero,s.Rational(1,100)):
        z=solve_core(p.shift(-u).all_coeffs());w=z['records'][-1];assert z['status']=='SAT' and w['j_exact']=='529/600' and w['u_interval']==[str(u),str(u)];print('PASS delta',u,flush=True)
    check_integer_example(x)
    check_weak_endpoint()
    f=s.Poly(x**3-4*x-8,x);iv=f.intervals(eps=s.Rational(1,10000))[0][0];F=IsolatedField(f,iv);assert F.sign(F.K.unit-2)==1 and F.sign(3-F.K.unit)==1;print('PASS scaled CRootOf',flush=True)
    subprocess.run(['node','exterior_exact.js'],check=True)
    subprocess.run([sys.executable,'source/hermite_fiber.py'],check=True)
if __name__=='__main__':run()

# The repository-level regression entry point also checks the new release.
# The unmodified v2 driver lives in reproduction/common-shift/solver.
if __name__ == '__main__':
    from pathlib import Path
    suite = Path(__file__).resolve().parents[1] / 'reproduction'
    for test in ('paired', 'fixed', 'reference'):
        print('Fixed-trace release checks', test, flush=True)
        subprocess.run(['bash', 'reproduce.sh', test], cwd=suite, check=True)

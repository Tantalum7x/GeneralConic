"""Test the companion program matlab/conic_analysis.m with GNU Octave. Requires octave-cli.

The source file is only read, never modified. The numerical part calls its local function
computeEccentricityAndElements directly and compares pair by pair, in the order of the subscripts in Section 5 of the paper.
The classification part runs the main program and checks the printed type.
"""
import argparse
import math
import os
from pathlib import Path
import subprocess
import tempfile

from sympy import N, Rational, sqrt

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'matlab' / 'conic_analysis.m'

# Keep figure windows hidden so that the test also runs without a display.
HEADER = "1;\nset(0,'DefaultFigureVisible','off');\n"


def octave(script, folder):
    path = folder / 'calculate.m'
    path.write_text(script, encoding='utf-8')
    result = subprocess.run(['octave-cli', '-qfH', '--no-site-file', str(path)],
                            cwd=folder, env=dict(os.environ, HOME=str(folder), TMPDIR=str(folder)),
                            text=True, capture_output=True, timeout=120)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return result.stdout


def numbers(values):
    return ','.join(f'{float(N(v, 30)):.17g}' for v in values)


def compute(source, values, folder):
    """Return a list of [e, a, b, c, x0, y0], in the order F1/L1, F2/L2 of the program."""
    script = HEADER + source + f"""
[e, F1, F2, L1, L2] = computeEccentricityAndElements({numbers(values)}, 1e-9);
Fs = {{F1, F2}}; Ls = {{L1, L2}};
for i = 1:2
    if isempty(Fs{{i}}) || isempty(Ls{{i}}), continue; end
    L = Ls{{i}}; c = L(0,0);
    fprintf('RESULT %.17g %.17g %.17g %.17g %.17g %.17g\\n', ...
            e, L(1,0)-c, L(0,1)-c, c, Fs{{i}}(1), Fs{{i}}(2));
end
"""
    rows = [list(map(float, line.split()[1:])) for line in octave(script, folder).splitlines()
            if line.startswith('RESULT ')]
    if not rows or any(len(r) != 6 for r in rows):
        raise ValueError('Incomplete numerical results')
    return rows


def classify(source, values, folder):
    text = octave(HEADER + source + f"\nconic_analysis({numbers(values)});\n", folder)
    return text


def deviation(actual, expected):
    # A directrix may be multiplied by any nonzero factor. Fix the larger normal component before comparing.
    idx = 1 if abs(expected[1]) >= abs(expected[2]) else 2
    if not all(map(math.isfinite, actual)) or actual[idx] == 0:
        return math.inf
    w = expected[idx] / Rational(actual[idx])
    values = [Rational(v)*w if 1 <= i <= 3 else Rational(v) for i, v in enumerate(actual)]
    return max(float(abs(N(x-y, 50))) for x, y in zip(values, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, nargs='?', default=SOURCE, help='source file of the companion program')
    source = parser.parse_args().source.read_text(encoding='utf-8')
    s3, s7, s6, s2 = sqrt(3), sqrt(7), sqrt(6), sqrt(2)
    # Each item is (e, a, b, c, x0, y0). The order of the two items is that of subscripts 1, 2 in (5.6), (5.7), (5.10), (5.11).
    cases = [
        ((225,-240,64,986,-1836,-3179),
         [(1,8,15,102,-Rational(77,17),-Rational(36,17))]),
        ((5,12,0,-13,-24,5),
         [(sqrt(13)/2,3,2,-Rational(25,6),Rational(3,2),-Rational(11,12)),
          (sqrt(13)/2,3,2,-Rational(11,2),Rational(5,2),-Rational(1,4))]),
        ((43,14*s3,57,-14*s3,-114,-519),
         [(s7/4,s3,-1,1+32*r/7,-s3*r/2,(2+r)/2) for r in (-s7,s7)]),
        # x^2+y=0, a parabola with B = 0: directrix y - 1/4 = 0, focus (0, -1/4).
        ((1,0,0,0,1,0), [(1,0,1,-Rational(1,4),0,-Rational(1,4))]),
    ]
    kinds = [
        ((1,0,1,-2,-4,1), 'circle'),
        ((1,0,2,0,0,1), 'imaginary ellipse'),
        ((1,0,1,0,0,0), 'a point'),
        ((1,0,-1,0,0,0), 'a pair of intersecting lines'),
        ((1,2,1,0,0,-1), 'a pair of parallel lines'),
        ((1,2,1,0,0,0), 'a pair of coincident lines'),
        ((1,2,1,0,0,1), 'a pair of imaginary parallel lines'),
        ((0,0,0,1,1,1), 'a single line'),
        # For the inputs below the discriminant quantities are not exactly zero in floating point; they test the tolerance.
        ((3,2*s6,2,s2,-1,5), 'Type: parabola'),
        ((2,2*s6,3,0,0,-1), 'a pair of parallel lines'),
        ((2,2*s6,3,2*s2*Rational(7,10),2*s3*Rational(7,10),Rational(49,100)),
         'a pair of coincident lines'),
        # (0.1x+0.2y+0.3)(0.3x−0.1y+0.7) = 0
        ((Rational(3,100),Rational(5,100),-Rational(2,100),Rational(16,100),
          Rational(11,100),Rational(21,100)), 'a pair of intersecting lines'),
        # A nondegenerate parabola with a very large constant term must not be classified as degenerate.
        ((1,0,0,0,1,10**6), 'Type: parabola'),
    ]
    with tempfile.TemporaryDirectory(dir=ROOT / '.lake') as tmp:
        folder = Path(tmp)
        for i, (values, expected) in enumerate(cases, 1):
            actual = compute(source, values, folder)
            if len(actual) != len(expected):
                raise ValueError('Unexpected number of solutions')
            error = max(deviation(a, e) for a, e in zip(actual, expected))
            print(f'Numerical case {i}: maximum absolute deviation {error:.4g}')
            if error > 1e-10:
                raise ArithmeticError('Example outside tolerance')
        for values, wanted in kinds:
            text = classify(source, values, folder)
            if wanted not in text:
                raise ValueError(f'Expected "{wanted}" for {values}, got:\n{text}')
        print(f'All {len(kinds)} classification inputs gave the expected type.')


if __name__ == '__main__':
    main()

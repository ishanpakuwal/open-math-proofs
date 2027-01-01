"""Coverage: every rank-deficient class (dep_canon.txt.gz, one representative per class, 6 measurement
indices) has a certificate line, or is one of the 36 classes with exact flexes
(last3.py: the 3 designs listed there; last33.py: f33.txt).
This only checks that certificates EXIST; check.py must be run on certificates.txt.gz separately to verify them."""
import gzip, sys
cls = set(tuple(sorted(map(int, l.split()[:6]))) for l in gzip.open('dep_canon.txt.gz', 'rt'))
cert = set(tuple(sorted(map(int, l.split('|')[0].split()))) for l in gzip.open('certificates.txt.gz', 'rt'))
exact = set(tuple(sorted(map(int, l.split('|')[0].split()))) for l in open('f33.txt'))
exact |= {(0, 2, 10, 11, 92, 109), (0, 2, 11, 14, 91, 108), (1, 2, 7, 8, 88, 117)}
print('classes', len(cls), 'certified', len(cls & cert), 'exact', len(cls & exact),
      'missing', len(cls - cert - exact))

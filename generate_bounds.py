#!/usr/bin/env python3
"""Generate root-level Data.lean for flat Pi10000Cert layout.
Integer computations only; Lean must still verify all certificate claims.
"""
from pathlib import Path
import sys
sys.set_int_max_str_digits(0)
M1, M2 = 3580, 1060
S = 10 ** 10000
G = 10 ** 10
scale = S * G * G

def term(x, k):
    return scale // ((2*k+1)*x**(2*k+1))

def lower(x, m):
    acc = 0
    for i in range(m-1, -1, -1):
        acc += max(0, term(x, 2*i)-term(x, 2*i+1)-1)
    return acc

def upper(x, m, low):
    return low + term(x, 2*m) + 2*m+1

l5, l239 = lower(5, M1), lower(239, M2)
u5, u239 = upper(5, M1, l5), upper(239, M2, l239)
lo = 16*l5 - 4*u239
hi = 16*u5 - 4*l239
assert lo > 0
NL = lo // G
NU = hi // G + 1
K = (25*NL) // G
assert K*G <= 25*NL
assert 25*NU < (K+1)*G
values = {'certM1':M1,'certM2':M2,'certS':S,'certNL':NL,'certNU':NU,'certK':K,'certTaylor5Lower':l5,'certTaylor239Lower':l239}
lines = ['import Mathlib', '', 'namespace Pi10000Cert', '']
for name,value in values.items():
    lines += [f'def {name} : ℕ :=', f'  {value}', '']
lines += ['end Pi10000Cert', '']
Path('Data.lean').write_text('\n'.join(lines), encoding='utf-8')
print('Generated root-level Data.lean; numerical inequalities checked in Python, not Lean.')

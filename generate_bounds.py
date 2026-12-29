import sys
from pathlib import Path

def horner(n):
    base = 10**100
    chunks = []
    while n:
        chunks.append(n % base)
        n //= base
    expr = str(chunks.pop()) if chunks else '0'
    for c in reversed(chunks):
        expr = f'({expr} * {base} + {c})'
    return expr

def lower(x, scale, m):
    acc = 0
    for i in range(m-1, -1, -1):
        even = scale // ((4*i+1)*x**(4*i+1))
        odd = scale // ((4*i+3)*x**(4*i+3))
        acc += max(0, even-odd-1)
    return acc

def upper(x,scale,m,lo):
    return lo + scale//((4*m+1)*x**(4*m+1)) + 2*m+1

def main():
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    digits=int(sys.argv[1]) if len(sys.argv)>1 else 10000
    if digits!=10000:raise ValueError('Dieses Zertifikat ist auf 10000 Stellen festgelegt')
    G=10**10; S=10**digits; scale=S*G*G
    m1=int((digits+25)/2.79)+5; m2=int((digits+25)/9.51)+5
    a=lower(5,scale,m1); b=lower(239,scale,m2)
    A=upper(5,scale,m1,a); B=upper(239,scale,m2,b)
    low=max(0,16*a-4*B); high=max(0,16*A-4*b)+G
    NL=low//G; NU=(high+G-1)//G; D=NL//G
    assert NU//G==D and NU<(D+1)*G
    pkg=Path(__file__).resolve().parent.parent/'Pi10000Cert'
    pkg.mkdir(exist_ok=True)
    (pkg/'Data.lean').write_text('namespace Pi10000Cert\n'+''.join(f'def {name} : ℕ := {horner(value)}\n' for name,value in [('certM1',m1),('certM2',m2),('certS',S),('certNL',NL),('certNU',NU),('certPiDigits',D)])+'end Pi10000Cert\n',encoding='utf-8')
    print('Data.lean erzeugt; Certificate.lean muss mit dem aktuellen MachinBounds.lean abgestimmt werden.')
if __name__=='__main__':main()

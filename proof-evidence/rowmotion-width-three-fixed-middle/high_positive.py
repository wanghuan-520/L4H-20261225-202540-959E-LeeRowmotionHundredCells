"""Prove fixed-middle separation for large heights on the positive Pell branch."""
from dataclasses import dataclass
from fractions import Fraction

from nearest_neighbor import numeric_trace


@dataclass(frozen=True)
class Affine:
    n: int
    d: int
    m: int
    c: int

    def __add__(self, other):
        if isinstance(other, int):
            return Affine(self.n,self.d,self.m,self.c+other)
        return Affine(self.n+other.n,self.d+other.d,self.m+other.m,self.c+other.c)

    def __neg__(self):
        return Affine(-self.n,-self.d,-self.m,-self.c)

    def __sub__(self, other):
        return self + (-other)

    def at(self,n,d,m):
        return self.n*n+self.d*d+self.m*m+self.c


ZERO = Affine(0,0,0,0)
N,D,M = Affine(1,0,0,0), Affine(0,1,0,0), Affine(0,0,1,0)


class Region:
    def __init__(self, seed_case=False):
        self.seed_case = seed_case
        self.sample = (10000,8,6) if seed_case else (10000,105,90)
        self.conditions = set()

    def decide(self, form):
        truth = form.at(*self.sample)>=0
        checked = form if truth else -form-1
        assert checked.n>=0,(form,checked)
        if self.seed_case:
            assert checked.at(63,8,6)>=0, (form,checked)
        else:
            endpoint = Fraction(6,7) if checked.m>=0 else Fraction(7,8)
            b = checked.d + 8*checked.n + checked.m*endpoint
            assert b>=0 and b*105+checked.c>=0, (form,checked,b)
        self.conditions.add(checked)
        return truth


def step(region,h,state):
    if len(state)==3:
        gaps = tuple(h[j]-row for row,j in state)
        length=gaps[0]
        for g in gaps[1:]:
            if region.decide(length-g-1):
                length=g
        assert region.decide(length-1)
        return length,tuple((row+length,j) for row,j in state
                            if region.decide(h[j]-row-length-1))
    rows=[ZERO,*(row+1 for row,_ in state)]
    cols=[*(j+1 for _,j in state),0]
    return ZERO+1, tuple((row,j) for row,j in zip(rows,cols)
                         if j<3 and region.decide(h[j]-row-1))


def orbit_prefix(region,h,limit):
    state=()
    coefficients=[ZERO]*4
    for i in range(limit):
        duration, after=step(region,h,state)
        coefficients[len(state)]+=duration
        if not after:
            return coefficients,i+1,True
        state=after
    return coefficients,limit,False


def main():
    for n in range(13,63):
        shapes = ((3*n+9,2*n+9,n-6),(3*n-4,2*n+9,n+7))
        polynomials = []
        for shape in shapes:
            counts = [0]*4
            for state,length in numeric_trace(shape):
                counts[len(state)] += length
            polynomials.append(tuple(counts))
        assert polynomials[0] != polynomials[1]
    print("All 50 small positive amplitude-13 parameters have distinct empty orbits.")
    left=(N+N+N+M+3,N+N+D+1,N-M)
    right=(N+N+N-M+2,N+N+D+1,N+M+1)
    for seed_case in (True,False):
        unshifted,shifted=Region(seed_case),Region(seed_case)
        a,steps,closed=orbit_prefix(unshifted,left,110)
        assert closed and steps==100 and a[2]==ZERO+57
        b,prefix,closed=orbit_prefix(shifted,right,90)
        assert not closed and prefix==90 and b[2]==ZERO+58
        print("seed parameters" if seed_case else "all larger positive Pell parameters",
              "left coefficients",a,"right through 90 compressed transitions",b,
              "inequalities",len(unshifted.conditions),len(shifted.conditions))


if __name__=="__main__":
    main()

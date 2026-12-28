"""Generate affine certificates for empty-orbit statistics in three columns."""
from fractions import Fraction
from dataclasses import dataclass


@dataclass(frozen=True)
class Affine:
    x: int = 0
    y: int = 0
    z: int = 0
    value: int = 0

    def __add__(self, other):
        if isinstance(other,int):
            other=Affine(value=other)
        return Affine(self.x+other.x,self.y+other.y,self.z+other.z,self.value+other.value)

    def __sub__(self, other):
        return self+Affine(-other.x,-other.y,-other.z,-other.value)

    def __neg__(self):
        return Affine(-self.x,-self.y,-self.z,-self.value)

    def at(self, xyz):
        x,y,z=xyz
        return self.x*x+self.y*y+self.z*z+self.value

    def __str__(self):
        terms=[]
        for amount,label in ((self.x,"X"),(self.y,"Y"),(self.z,"Z"),(self.value,"")):
            if amount:
                coefficient="" if label and abs(amount)==1 else str(abs(amount))
                terms.append(("+" if amount>0 else "-")+coefficient+label)
        return ("".join(terms).lstrip("+") or "0")


def orbit_trace(xyz, shifts):
    height=[Affine(1,0,0,shifts[0]),Affine(0,1,0,shifts[1]),Affine(0,0,1,shifts[2])]
    state=()
    conditions={}
    counts=[Affine() for _ in range(4)]
    events=[]
    while True:
        size=len(state)
        if size<3:
            counts[size]=counts[size]+1
            new_rows=[Affine(),*(i+1 for i,_ in state)]
            new_columns=[*(j+1 for _,j in state),0]
            state=[]
            for i,j in zip(new_rows,new_columns):
                if j==3:
                    continue
                nonnegative=height[j]-i
                if nonnegative.at(xyz)>0:
                    conditions[nonnegative]=1
                    state.append((i,j))
                else:
                    conditions[-nonnegative]=0
            events.append(("short",size,tuple((str(i),j) for i,j in state)))
        else:
            gaps=[height[j]-i for i,j in state]
            length=min(gaps,key=lambda g:g.at(xyz))
            conditions[length]=1
            counts[3]=counts[3]+length
            next_state=[]
            for i,j in state:
                shifted=i+length
                slack=height[j]-shifted
                if slack.at(xyz)>0:
                    conditions[slack]=1
                    next_state.append((shifted,j))
                else:
                    # The argument needs an exact boundary hit, not a negative
                    # slack. In both certified paths this is an affine identity.
                    assert slack == Affine()
            state=next_state
            events.append(("triple",str(length),tuple((str(i),j) for i,j in state)))
        if not state:
            break
    return counts,conditions,events


def regional_lower_bound(form):
    # Substitute X=3Y-3Z/2+13/2, and minimize the Y term
    # using the sign of its coefficient.
    cy=3*form.x+form.y
    cz=Fraction(-3*form.x,2)+form.z
    constant=Fraction(13*form.x,2)+form.value
    endpoint=Fraction(252 if cy>=0 else 254,100)
    slope=cy*endpoint+cz
    assert slope>=0
    return slope*375+constant


def global_coefficients(x,y,z):
    twice_pairs=2*x*(y+z)+2*y*z-y*y-2*z*z-y-2*z
    six_triples=z*(3*x*(2*y-z-1)+z*z+3*z+2-3*y*y-3*y)
    assert twice_pairs%2 == six_triples%6 == 0
    return 1,x+y+z,twice_pairs//2,six_triples//6


def main():
    sample=(2285,947,375)
    expected=[Affine(value=1),Affine(value=3),Affine(value=24),Affine(1,2,4,-17)]
    for shifts in ((0,0,0),(-2,3,-1)):
        counts,conditions,events=orbit_trace(sample,shifts)
        assert counts==expected
        assert len(events)==45 and sum(kind=="triple" for kind,_,_ in events)==17
        assert all(regional_lower_bound(form)>=minimum for form,minimum in conditions.items())
        print("height shifts",shifts,"orbit coefficients",tuple(map(str,counts)))
        group=[]
        for kind,value,successor in events:
            if kind=="short":
                group.append(str(value))
            else:
                print("  short sizes","".join(group),"then triple run",value)
                group=[]
        assert not group
        print("  affine checks",len(conditions),"all verified on the stated region")

    d,z=3115,375
    for _ in range(4):
        assert d*d-69*z*z==100
        assert d%10==z%10==5
        assert (17*z-20+d)%10==0
        y=(17*z-20+d)//10
        assert (6*y-3*z+13)%2==0
        x=(6*y-3*z+13)//2
        assert z>=375 and 252*z<=100*y<=254*z
        assert x>y>z>=3 and x-2>y+3>z-1>=3
        assert global_coefficients(x,y,z)==global_coefficients(x-2,y+3,z-1)
        print("area",x+y+z,"heights",(x,y,z),(x-2,y+3,z-1),
              "empty orbit coefficients",(1,3,24,x+2*y+4*z-17))
        d,z=7775*d+64584*z,936*d+7775*z


if __name__=="__main__":
    main()

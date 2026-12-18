#!/usr/bin/env python3
"""Two-step phase extraction and calibration controls for the clock companion."""
import os
for key in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import contextlib
import io
import itertools
import json
import math
from pathlib import Path
import numpy as np
import sympy as S
import walk
from controls import tensor_intensity_loop, PAULI, vacuum, tilted_symbol

REFERENCE = Path(__file__).resolve().parents[1] / 'data' / 'walk.json'

def compare(actual, expected, name="data"):
    if isinstance(expected, dict):
        assert actual.keys() == expected.keys(), name
        for key, value in expected.items():
            compare(actual[key], value, name+"."+key)
    elif isinstance(expected, list):
        assert len(actual) == len(expected), name
        for i, (a,b) in enumerate(zip(actual,expected)):
            compare(a, b, name+"["+str(i)+"]")
    elif isinstance(expected, float):
        assert math.isclose(actual, expected, abs_tol=1e-11, rel_tol=1e-10), (name,actual,expected)
    else:
        assert actual == expected, (name,actual,expected)

def exact_paths():
    # Two full ordered steps. At L=3 all of -2,0,+2 are distinct modulo L.
    X,Y,Z=walk.PLUS
    U=walk.I2
    A=S.simplify(Z*Y*(U-X)*Z*Y*X)
    B=S.simplify(Z*Y*X*Z*Y*(U-X))
    walk.same(8*A,S.Matrix([[1,1],[0,0]]))
    walk.same(8*B,S.Matrix([[1,-1],[0,0]]))
    sites,shifts=walk.lattice(3)
    n=len(sites)
    j=sites.index((0,2,2))
    links=[[U for _ in sites] for _ in range(3)]
    trivial=[U for _ in sites]
    # SU(2) diagonal subgroup, initial color 0. Only the first positive
    # x hop carries z. The second step uses all identity links.
    z=S.Rational(3,5)+S.I*S.Rational(4,5)
    full2=walk.assemble(shifts,links,trivial)[0]
    links[0][shifts[0][0]]=S.diag(z,S.conjugate(z))
    full1=walk.assemble(shifts,links,trivial)[0]
    test=walk.clean(full2*full1)
    for color,phase in enumerate([z,S.conjugate(z)]):
        block=S.Matrix(2,2,lambda row,col:test[2*j+color+2*n*row,color+2*n*col])
        walk.same(block,phase*A+B)
    # General relative phase, exact probabilities for the two spin preparations.
    c,d=S.symbols('c d',real=True)
    transfer=(c+S.I*d)*A+B
    for init,component in ((S.Matrix([1,0]),c),(S.Matrix([1,-S.I])/S.sqrt(2),d)):
        v=transfer*init
        error=S.expand(32*(v.H*v)[0]-1-component)
        assert S.simplify(error-(c*c+d*d-1)/2)==0
    # A side of length four aliases +2 and -2. Check a control including
    # every path to the port for the trivial field, exactly.
    periodic={}
    for L in range(2,10):
        block=S.zeros(2)
        count=0
        for signs in itertools.product((1,-1),repeat=6):
            if any((signs[j]+signs[j+3]-target)%L for j,target in enumerate((0,2,2))):
                continue
            count+=1
            term=U
            for d,sgn in enumerate(signs):
                P=walk.PLUS[d%3]
                term=(P if sgn==1 else U-P)*term
            block+=term
        walk.same(block,U if L==2 else U/2 if L==4 else A+B)
        assert count==(64 if L==2 else 8 if L==4 else 2)
        probs=[]
        for init in (S.Matrix([1,0]),S.Matrix([1,-S.I])/S.sqrt(2)):
            v=block*init
            probs.append(str(S.simplify((v.H*v)[0])))
        periodic[str(L)]=dict(paths=count,zero_field_probabilities=probs)
    return dict(size=3,spacetime_steps=2,matrix_dimension=4*n,colors=2,periodic=periodic,
                exact_link=str(z),destination=[0,2,2],path_blocks_times_eight=[
                [[1,1],[0,0]],[[1,-1],[0,0]]])


def flux_recovery(run,sites,L):
    """Four simultaneous detector ports. Integrate smooth linear fields on links."""
    I=walk.I2
    X,Y,Z=walk.PLUS
    signs=list(itertools.product((1,-1),repeat=2))
    A=np.array([[s,r,1,s*r] for s,r in signs])
    assert np.array_equal(A.T@A,4*np.eye(4))
    for s,r in signs:
        y,z=Y if s>0 else I-Y,Z if r>0 else I-Z
        for k in (1,-1):
            x=X if k>0 else I-X
            target=S.zeros(2,2)
            target[(1-r)//2,0]=1 if k>0 else r
            target[(1-r)//2,1]=k*target[(1-r)//2,0]
            walk.same(8*z*y*(I-x)*z*y*x,target)
    # Unit charge in turns with components alpha_j=x (c_j + G_j.(y,z,t)).
    # The extra term alpha_z=b*y has no x dependence. The seam at periodic
    # distance 2.5 lattice spacings is outside every route to the four ports.
    c=np.array([.17,-.255,.135])
    G=np.array([[.26,-.16,.22],[.08,-.32,.09],[-.05,.12,.2]])
    def estimate(h,C,H,b=0.):
        links=np.ones((2,4,len(sites)),complex)
        for step in (0,1):
            for i,site in enumerate(sites):
                x,y,z=h*np.array([j if 2*j<L else j-L for j in site])
                for a in range(3):
                    mid=np.array([y,z,step*h])
                    mid[a]+=h/2 if a==2 else -h/2
                    integral=h*(x*(C[a]+H[a]@mid)+(b*y if a==1 else 0.))
                    links[step,a+1,i]=np.exp(2j*np.pi*integral)
        signals=run(links,True)
        exact=C.tolist()+[0.]
        correction=np.array([H[2,0],H[2,1],np.trace(H)/2,H[1,0]])
        predict=A@(np.array(exact)+h*correction)*2*h*h
        assert max(abs(predict))<.5
        np.testing.assert_allclose(signals,np.exp(2j*np.pi*predict),atol=1.e-13,rtol=0)
        turns=np.angle(signals)/(2*np.pi)
        raw=A.T@turns/(8*h*h)
        np.testing.assert_allclose(raw,exact+h*correction,atol=5.e-12,rtol=0)
        return raw
    flat=estimate(.25,c,0*G)
    blind=estimate(.25,0*c,0*G,.7)
    rows=[]
    for h in (.25,.125,.0625,.03125,.015625):
        v=estimate(h,c,G)
        rows.append(dict(spacing=h,components=v[:3].tolist(),mixed=v[3],
                         max_error=float(max(abs(v[:3]-c)))))
    np.testing.assert_allclose([r['max_error'] for r in rows],[.12*r['spacing'] for r in rows],
                               rtol=0,atol=5.e-12)
    return dict(order=['xy','xz','xt'],constant=flat[:3].tolist(),target=c.tolist(),
                varying=rows,unseen_yz=.7,blind_max=float(max(abs(blind))),
                extra_spin_preparations=14)


def wave_phase():
    # Actual forward and adjoint spin controls. No path pruning for this run.
    rng=np.random.default_rng(48823)
    L=5
    sites,shifts=walk.lattice(L)
    n=len(sites)
    source=sites.index((0,0,0))
    destination=sites.index((0,2,2))
    inv=[np.argsort(s) for s in shifts]
    P=[np.asarray(x,complex) for x in walk.PLUS]
    probes=np.array([[1.,1/math.sqrt(2)],[0.,-1j/math.sqrt(2)]])
    def run(U,all_ports=False):
        state=np.zeros((n,2,2),complex)
        state[source]=probes
        for links in U:
            for axis,proj in enumerate(P):
                edge=links[axis,:,None,None]
                forward=edge*state[inv[axis]]
                backward=(edge.conjugate()*state)[shifts[axis]]
                state=proj@forward+(np.eye(2)-proj)@backward
            state*=links[3,:,None,None]
        np.testing.assert_allclose((abs(state)**2).sum(axis=(0,1)),1,atol=2.e-13,rtol=0)
        def read(j):
            p=(abs(state[j])**2).sum(axis=0)
            return complex(32*p[0]-1,32*p[1]-1)
        if all_ports:
            return np.array([r*read(sites.index((0,2*s%L,2*r%L)))
                             for s,r in itertools.product((1,-1),repeat=2)])
        return read(destination)
    def path(U,sign):
        site=source
        out=1.+0j
        for t in (0,1):
            for axis,step in enumerate([sign*(1-2*t),1,1]):
                if step==1:
                    site=shifts[axis][site]
                    out*=U[t,axis,site]
                else:
                    out*=U[t,axis,site].conjugate()
                    site=inv[axis][site]
            out*=U[t,3,site]
        assert site==destination
        return out
    def gauge(U):
        g=np.exp(2j*np.pi*rng.random((3,n)))
        result=U.copy()
        for t in (0,1):
            for j in range(3):
                result[t,j]*=g[t]*g[t,inv[j]].conjugate()
            result[t,3]*=g[t+1]*g[t].conjugate()
        return result
    count=0
    errors=dict(loop=0.,power=0.,gauge=0.,doubling=0.,primitive=0.)
    for _ in range(48):
        U=np.exp(2j*np.pi*rng.random((2,4,n)))
        gU=gauge(U)
        ref=path(U,+1)*path(U,-1).conjugate()
        reads={}
        for q in (-4,-3,-1,0,1,2,3,6):
            reads[q]=z=run(U**q)
            zg=run(gU**q)
            zz=run(U**(2*q))
            count+=3
            errors['power']=max(errors['power'],abs(z-ref**q))
            errors['gauge']=max(errors['gauge'],abs(zg-z))
            errors['doubling']=max(errors['doubling'],abs(zz-z*z))
        errors['loop']=max(errors['loop'],abs(reads[1]-ref))
        errors['primitive']=max(errors['primitive'],abs((reads[2]*reads[-3]).conjugate()-ref))
    assert max(errors.values())<3.e-12
    # Five angles illustrate the lost sign with one detector and the
    # passage from the dark setting back to the bright setting.
    rows=[]
    for turns in (0.,.125,.25,.5,.75):
        U=np.ones((2,4,n),complex)
        U[0,0,shifts[0][source]]=np.exp(2j*np.pi*turns)
        z=run(U)
        assert abs(z-np.exp(2j*np.pi*turns))<1.e-13
        rows.append(dict(turns=turns,p_z=(1+z.real)/32,p_minus_y=(1+z.imag)/32,
                         doubled_z=(1+run(U**2).real)/32))
    return dict(sites=n,independent_fields=48,paired_runs=count,
                probe_preparations=2*count,errors=errors,examples=rows,
                flux=flux_recovery(run,sites,L))


def color_clocks():
    # Extract relative U(2) data with the actual ordered walk.
    # A controlled matrix on one initial edge programs the relative
    # loop in this gauge. A power of that loop can be programmed here too.
    sites,shifts=walk.lattice(3)
    n=len(sites)
    j=sites.index((0,2,2))
    I=walk.I2
    links=[[I for _ in sites] for _ in range(3)]
    second=walk.assemble(shifts,links,[I]*n)[0]
    plus=walk.PLUS
    def read(M):
        links[0][shifts[0][0]]=M
        first=walk.assemble(shifts,links,[I]*n)[0]
        F=walk.clean(second*first)
        block=S.Matrix(4,4,lambda i,k:F[2*n*(i//2)+2*j+i%2,2*n*(k//2)+k%2])
        def signal(spin,color):
            rho=S.kronecker_product(spin,color)
            return S.expand(32*S.trace(block*rho*block.H)-1)
        observed=[]
        for P in plus:
            z=S.simplify(signal(plus[2],P)+S.I*signal(I-plus[1],P))
            assert S.simplify(z-S.trace(P*M))==0
            observed.append(z)
        return observed
    def axis(data):
        return S.Matrix([S.im(a) for a in data])
    def vis(data):
        return [S.simplify(S.Abs(x)**2) for x in data]
    X,Y=walk.ROT[:2]
    dx,dy=read(X),read(Y)
    dxx=read(X*X)
    q=S.Rational(4,5)
    assert vis(dx)==[1,1-q*q,1-q*q]
    assert all(S.simplify(S.Abs(y-x*x)-(1-S.Abs(x)**2))==0 for x,y in zip(dx,dxx))
    cross=axis(dx).cross(axis(dy))
    dxy,dyx=read(X*Y),read(Y*X)
    observed=axis(dxy)-axis(dyx)
    walk.same(observed,-2*cross)
    comm=X*Y*X.H*Y.H
    tr=S.simplify(S.trace(comm)/2)
    assert S.simplify(1-tr-2*cross.dot(cross))==0
    assert tr==S.Rational(113,625)
    # Link-by-link squaring can create a spurious signal from pure gauge.
    # A triangle of edge transports multiplies to the identity.
    A,B,C=X,Y,X.H*Y.H
    walk.same(C*B*A,I)
    fake=S.simplify(S.trace(C**2*B**2*A**2)/2)
    assert fake!=1
    return dict(matrix_dimension=4*n,probes=['+X','+Y','+Z'],X=[str(z) for z in dx],
                Y=[str(z) for z in dy],X_visibility_squared=[str(x) for x in vis(dx)],
                XY=[str(z) for z in dxy],YX=[str(z) for z in dyx],
                order_gap=str(S.sqrt(observed.dot(observed))),half_trace_commutator=str(tr),
                pure_gauge_half_trace_before=1,after_link_squaring=str(fake))


def integer_paths():
    # Two oriented routes through a diamond, then test the circle identities.
    B=np.array([[-1,0,-1,0],[1,-1,0,0],[0,0,1,-1],[0,1,0,1]])
    cases=0
    for a,b in itertools.product(range(-6,7),repeat=2):
        n=np.array([a,a,b,b])
        assert np.array_equal(B@n,[-a-b,0,0,a+b])
        assert (n[0]==n[2])==(a==b)
        if a==b:
            assert (a+b)%2==0
        cases+=1
    # Dyadic refinement aliases integer windings, including zero.
    grid=np.arange(64)/64
    assert np.max(abs(np.exp(2j*np.pi*65*grid)-np.exp(2j*np.pi*grid)))<1.e-12
    t=1/128
    assert abs(np.exp(2j*np.pi*65*t)+np.exp(2j*np.pi*t))<1.e-12
    # Nearest-neighbor translation-invariant linear doubling clocks on a ring.
    # A single, finitely invertible Laurent channel can only be a signed shift.
    accepted=[]
    for q in itertools.product(range(-4,5),repeat=2):
        if sum(q)!=1:
            continue
        if q==q[::-1]:
            accepted.append(q)
    assert not accepted
    # Two coupled outputs can mix reversibly with locality and uniform shifts.
    z=S.symbols('z',nonzero=True)
    upper=S.Matrix([[1,z-1],[0,1]])
    lower=S.Matrix([[1,0],[1-1/z,1]])
    M=S.simplify(upper*lower)
    assert S.simplify(M.det())==1 and M.subs(z,1)==S.eye(2)
    assert S.simplify(M.trace()-(z+1/z))==0
    # Opposite-moving wave degrees or shear? Distinguish the Jordan
    # obstruction at the edge of the Brillouin zone.
    N=M.subs(z,-1)+S.eye(2)
    assert N!=S.zeros(2) and N**2==S.zeros(2)
    return dict(diamond_cases=cases,dyadic_alias=[1,65],first_disagreement_turns=t,
                reversible_pair=str(M),nyquist_nilpotent=str(N))


def stretch_control():
    C=73/65
    v=C**(1/3)
    x=1/np.sqrt(v**4+v*v+1)
    y=np.sqrt(1-x*x)
    M=np.diag([C,1.,1.])
    def normalize(Q):
        return Q/np.linalg.norm(Q,axis=-1,keepdims=True)
    q=np.array([[x,y,0.],[x,-y,0.],[-x,y,0.],[-x,-y,0.]])
    rng=np.random.default_rng(137)
    u=np.concatenate([normalize(rng.normal(size=(10000,3))),q,np.eye(3)])
    target=normalize(u@M)
    optimum=(v*v-1)*x/2
    state=(np.eye(2)+np.einsum('ni,ijk->njk',u,PAULI))/2
    goal=(np.eye(2)+np.einsum('ni,ijk->njk',target,PAULI))/2
    def channel(a):
        return (1+a)/2*state+(1-a)/2*(PAULI[0]@state@PAULI[0])
    disguised=channel(1/C)
    measured=np.einsum('nij,kji->nk',disguised,PAULI).real
    np.testing.assert_allclose(normalize(measured),target,atol=2.e-14,rtol=0)
    purity=np.einsum('nij,nji->n',disguised,disguised).real
    assert abs(purity.min()-4777/5329)<1.e-13
    loss=np.linalg.eigvalsh(channel(1/v)-goal)[:,1]
    assert abs(loss.max()-optimum)<1.e-13
    np.testing.assert_allclose(loss[-7:-3],optimum,atol=3.e-14,rtol=0)
    # Each trial is a trace-preserving completely positive channel from
    # a random isometry. Test the four-probe lower bound, not just the grid.
    sample=[]
    for _ in range(128):
        A=rng.normal(size=(6,2))+1j*rng.normal(size=(6,2))
        K=np.linalg.qr(A)[0].reshape(3,2,2)
        rho=state[-7:-3]
        out=sum(k@rho@k.conj().T for k in K)
        sample.append(float(np.linalg.eigvalsh(out-goal[-7:-3])[:,1].max()))
    assert min(sample)>=optimum-2.e-13
    # The sharp rigid pair, using the actual equatorial Pauli readout.
    pair=normalize(np.array([[1.,np.sqrt(C),0.],[1.,-np.sqrt(C),0.]]))
    before,after=(math.degrees(math.acos(z[0]@z[1])) for z in (pair,normalize(pair@M)))
    R=math.degrees(math.asin(4/69))
    assert abs((before-after)/2-R)<1.e-12
    # Measure the independent band separation and polarized tilted
    # propagator. A relabeling of the sensor alone leaves band energies fixed.
    def band(frame):
        vals=[]
        for k in np.eye(3):
            H=np.einsum('j,jpq->pq',frame@np.sin(.31*k),PAULI)
            vals.append(float(np.linalg.eigvalsh(H)[1]/math.sin(.31)))
        return vals
    speeds=band(M)
    np.testing.assert_allclose(speeds,[C,1,1],atol=2.e-14,rtol=0)
    b=np.array([0.,.34,0.])
    # Compare true coframe to dephasing on the original tilted symbol.
    convergence=[]
    for a in (.08,.04,.02,.01,.005):
        H=tilted_symbol(a,np.array([.7,-.26,.36]),b,M)[0]
        H0=tilted_symbol(a,np.array([.7,-.26,.36]),b,np.eye(3))[0]
        noisy=(1+1/C)/2*H0+(1-1/C)/2*(PAULI[0]@H0@PAULI[0])
        def read(A):
            return float((np.trace(A@PAULI[1])/np.trace(A)).real)
        convergence.append(dict(a=a,coframe=read(H),detector=read(noisy)))
    assert abs(convergence[-1]['coframe']-.34)<1.e-5
    assert abs(convergence[-1]['detector']-.34/C)<1.e-5
    a=.8
    common=relative=0.
    for k in itertools.product(2*np.pi*np.arange(5)/5,repeat=3):
        p=np.sin(k)/a
        m=.9+.7*np.sum(1-np.cos(k))/a
        common+=vacuum(M@p,M@p,1.,1.,m)
        relative+=vacuum(p,M@p,1.,1.,m)
    assert abs(common)<1.e-11 and relative>0
    return dict(stretch=C,rigid_error_deg=R,before_deg=before,after_deg=after,
                mimicking_transverse=1/C,min_purity=float(purity.min()),
                trace_minimax=float(optimum),optimal_transverse=1/v,
                random_channels=len(sample),four_probe_sample_min=min(sample),
                worst_direction_only_mismatch=float(np.max(abs(normalize(measured)-target))),
                band_speeds=speeds,unperturbed_speeds=band(np.eye(3)),tilted=convergence,
                aligned_energy_per_site=float(common/125),relative_energy_per_site=float(relative/125))


def detours_and_time():
    # Equatorial pure-state angle and the straight chord disagree.
    u=np.linspace(0,1,37,endpoint=False)
    signals=np.exp(2j*np.pi*u)
    def dist(x):
        return np.abs(np.angle(x))/(2*np.pi)
    Z=dist(signals)
    assert np.max(abs(Z+dist(-signals)-.5))<2.e-14
    # Three arbitrary flags, using shortest arc. One pair must fit.
    d=dist(signals[:,None]*signals.conjugate()[None,:])
    detour=np.minimum(Z[:,None]+d+dist(-signals)[None,:],
                      Z[None,:]+d+dist(-signals)[:,None])-.5
    flags=0
    for i,j,k in itertools.combinations(range(len(u)),3):
        assert min(detour[i,j],detour[j,k],detour[k,i])<2.e-14
        flags+=1
    with contextlib.redirect_stdout(io.StringIO()) as capture:
        tensor_intensity_loop()
    assert 'exact polynomial identity' in capture.getvalue()
    # Flow on phase tori from the identity, not commuting with doubling.
    # Uniform drift gives a sharp example for the phase-time theorem.
    P,Q=np.meshgrid(u,u)
    drift=.03125
    samples=[]
    for weight in (0.,.01,.04):
        def flow(p,q):
            return p+drift+weight*np.sin(2*np.pi*(q-p))
        dev=dist(np.exp(2j*np.pi*(flow(P,Q)-P)))
        test=dist(np.exp(2j*np.pi*(flow(2*P,2*Q)-2*flow(P,Q))))
        assert np.max(dev)<=np.max(test)+1.e-14
        samples.append(dict(amplitude=weight,grid_deviation=float(np.max(dev)),
                            grid_defect=float(np.max(test))))
    return dict(triples=flags,chord_one_stop_excess=2*math.sqrt(2)-2,
                sphere_three_stop_excess_turns=1/3,
                original_rotor_polynomial_check=True,continuous_time_examples=samples)


def circulation_control():
    """Product cylinder control. Hopf circulation can occur without exotic topology."""
    x,y,z,w,b,t,r=S.symbols('x y z w b t r',real=True)
    J=S.Matrix([-y,x,-w,z])
    point=S.Matrix([x,y,z,w])
    assert point.dot(J)==0 and S.expand(J.dot(J)-point.dot(point))==0
    normsq=(1-b)**2+b**2
    assert S.expand(normsq-S.Rational(1,2)-2*(b-S.Rational(1,2))**2)==0
    # Middle slice. Contraction of a full Hopf fiber through ordinary latitudes.
    loop=S.Matrix([S.sin(r)*S.cos(t),S.sin(r)*S.sin(t),S.cos(r),0])
    assert S.trigsimp(loop.dot(loop))==1
    dual=J.subs(dict(zip(point,loop)))
    periods=S.integrate(S.trigsimp(dual.dot(loop.diff(t)))/(2*S.pi),(t,0,2*S.pi))
    assert S.trigsimp(periods-S.sin(r)**2)==0
    assert S.trigsimp(loop.subs(r,S.pi/2).diff(t)-dual.subs(r,S.pi/2))==S.zeros(4,1)
    phases=[]
    for angle,turns in [(0,0),(S.pi/6,S.Rational(1,4)),(S.pi/4,S.Rational(1,2)),(S.pi/2,1)]:
        assert S.simplify(periods.subs(r,angle)-turns)==0
        phases.append(dict(turns=str(turns),signal=str(S.exp(2*S.pi*S.I*turns))))
    return dict(model='standard S^3 x interval',min_norm='1/(2*pi*sqrt(2))',
                fiber_mean='1/(2*pi)',contracting_family_reversed=phases)


def main():
    data=dict(paths=exact_paths(),phase=wave_phase(),color=color_clocks(),
              winding=integer_paths(),detours=detours_and_time(),stretch=stretch_control(),
              circulation=circulation_control())
    def safe(x):
        if isinstance(x,dict):
            return {a:safe(b) for a,b in x.items()}
        if isinstance(x,list):
            return [safe(i) for i in x]
        if isinstance(x,(float,np.floating)):
            return float(format(x,'.13g'))
        return x
    record = safe(data)
    compare(record, json.loads(REFERENCE.read_text()))
    print("All symbolic and numerical controls passed. Recorded results matched.")
    print("Preparation pairs:", record['phase']['paired_runs'])
    print("Maximum loop reconstruction error:", record['phase']['errors']['loop'])
    print("Rigid fit error in degrees:", record['stretch']['rigid_error_deg'])
    print("Detector minimax error:",record['stretch']['trace_minimax'])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions remain enabled.")
    main()

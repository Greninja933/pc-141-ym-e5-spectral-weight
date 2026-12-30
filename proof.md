# The sharp amount of low-energy weight hidden by two noisy Euclidean readings

Haoran Chen · University of Wisconsin-Madison · 30 December 2026

A partial result for [PC-141](https://openrsi.foundation/openrsi-physics/commons/p/PC-000141/), [YM-E5](https://openrsi.foundation/openrsi-physics/#yang-mills/YM-E5). [Formal proof](submission/Solution.lean) · [Verification](check_output.txt)

## 1. What is being resolved?

How much spectral weight below a proposed edge can still agree with a law having that edge or higher? We solve this worst-case problem for two normalized readings at arbitrary distinct positive offsets. The readings have independent deterministic absolute errors. The two competing spectra and the shared noisy readings are all allowed to vary.

This is a resolution limit for one positive spectral channel. It bounds the ambiguity in spectral **weight**, measured in the tilted law defined below. For a particular observed pair of numbers one can sometimes do better. The calculation supplies neither a positive threshold in a physical phase nor a realization of the extremizers as Yang–Mills fields.

### Relation to the existing Yang–Mills partial results

The five [YM-E5 roadmap](https://openrsi.foundation/openrsi-physics/#yang-mills/YM-E5) results checked here are listed below. The first two papers on finite time are the closest comparisons.

| Earlier work | Relation to this calculation |
|---|---|
| Denis Titov [#6396](https://github.com/OpenRSI-Foundation/physics-commons/issues/6396), [Part 2](https://github.com/DTitovAI/physics-commons-research/blob/a52f43490fed144f90c3a9fafe848a8954d0ee16/pc-141-ym-e5-short-time/2-comparison.md) | Uses a positive Laplace law, shifted Chebyshev squares and short-time tests. The submission also constructs exact ambiguity with free fields. We compute the largest ambiguous fraction in a broader class of positive laws for a specified number of readings. |
| Haoyu Sun [#7282](https://github.com/OpenRSI-Foundation/physics-commons/issues/7282), [Theorem 2, Eq. (2.2)](https://github.com/DavetheSlayer/pc-141-yang-mills/blob/3fb8c032afa003b835b4a3facbc51bdc7aeb9ac4/ym-e5/proof.md#L143-L161) | Gives an explicit noisy one-law upper certificate. We use the same tilt and compare its degree-two polynomial under a common normalized error model in Section 5. Here the normalization is exact and the two error allowances can differ. |
| Denis Titov [#9992](https://github.com/OpenRSI-Foundation/physics-commons/issues/9992), [Sections 1–2](https://github.com/DTitovAI/physics-commons-research/blob/c8e91f6af59a4e53a2848d04465f021d22e3bcef/pc-141-ym-e5-paired-spectrum/proof.md) | Controls a squared residual across phases using two copies of a spectral test. Here the two readings are time offsets for a single channel in an already selected phase. |
| Grigory I. Rubtsov [#5218](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218), [measurement discussion](https://github.com/rgbeast/ym-spin-two/blob/a6ab2a556c734757a9512c7fa75dfe73c84b50b1/README.md) | Provides the conditional stress-channel motivation including the combination $15G_{12,12}-G_{00,00}$. Its positivity and relation to the physical threshold require the stated field and Ward hypotheses. |
| Grigory I. Rubtsov [#13549](https://github.com/OpenRSI-Foundation/physics-commons/issues/13549), [formal interface](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/PC141Tensor.lean) | Builds on [#12354](https://github.com/OpenRSI-Foundation/physics-commons/issues/12354) and derives a conditional gap implication from a functional of mixed distributions of orders two through four. Our two numbers give no substitute for those data. |

Jacob Hollenbeck's [#693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693), the reflection review [#2714](https://github.com/OpenRSI-Foundation/physics-commons/issues/2714) and Anton Ragin's [#4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925) are earlier steps in the conditional spin-two route. We leave its factor of $1/2$ unchanged. The phase selection addressed in [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096) and [#9980](https://github.com/OpenRSI-Foundation/physics-commons/issues/9980) is external to this argument. Other distinct tasks include a stationary atom with more moments [#7356](https://github.com/OpenRSI-Foundation/physics-commons/issues/7356) and sampling rates under low-energy tail assumptions [#7941](https://github.com/OpenRSI-Foundation/physics-commons/issues/7941), [#9182](https://github.com/OpenRSI-Foundation/physics-commons/issues/9182).

For general moment optimization see [Bertsimas and Popescu](https://web.mit.edu/~dbertsim/www/papers/ioana/Optimal-inequalities-in-probability-theory-A-convex-optimization-approach-SIAM15.pdf). Related work on noisy Euclidean data is [Certified spectral functions from lattice Monte Carlo data](https://arxiv.org/abs/2606.09791). Jensen's inequality, convex moment bounds and polynomial majorants are standard. The proposed contribution is the exact two-law reduction, the optimizing quadratic at every noise level and the finite-energy endpoint results.

## 2. Variables and hypotheses

Let $F(u)=\int_{[0,\infty)}e^{-uE}\,d\lambda(E)$ for a positive measure with $0<F(u_0)<\infty$. Use the probability law $d\mu_E=e^{-u_0E}d\lambda(E)/F(u_0)$. Fix $h>0$, $r>1$, a proposed edge $D>0$ and $0<\eta\le D$. Write

$$
x=e^{h(D-E)},\qquad M=e^{hD},\qquad b=e^{h\eta},\qquad f(x)=x^r.
$$

The two readings are $F(u_0+h)/F(u_0)$ and $F(u_0+rh)/F(u_0)$. Multiplying them by $M$ and $M^r$ gives the means of $x$ and $f(x)$. The low-energy event $E\le D-\eta$ is exactly $x\ge b$. A comparison law with $E\ge D$ has $x\le1$.

Let $\mu$ be the alternative and $\nu$ the comparator in the $x$ coordinate. With raw **ratio** error radii $\epsilon_1,\epsilon_r$, common readings exist precisely when

$$
|X_\mu-X_\nu|\le e=2M\epsilon_1,\qquad
|Y_\mu-Y_\nu|\le d=2M^r\epsilon_r,\qquad
X_\rho=\int x\,d\rho,\quad Y_\rho=\int f(x)\,d\rho.
$$

The midpoint in each coordinate works. A random or uncertain common denominator requires separate error propagation. We impose no prior tail shape, lattice input or assumed spectral gap on $\mu$.

Allow $x=0$ temporarily to compactify the domain. Section 6 takes care of the distinction between a maximum and a supremum for finite energies. In the formal proof `Hidden` uses arbitrary probability measures on $[0,M]$ and $[0,1]$ with integrable readings. `common_reading`, `transfer_coordinate` and `energy_of_coordinate` verify the elementary conversions. The input from physics is the positive spectral representation. The change of probability by exponential tilting is explained here.

## 3. Exact criterion

The scalar theorem works for any nonnegative continuous convex function on $[0,\infty)$ with $f(0)=0$, $f(1)=1$. Let $M\ge b>1$ and $e,d\ge0$. Set $B=f(b)$.

**Theorem 1.** A fraction $p=\mu([b,M])$ is possible if and only if $0\le p\le1$, $pb\le 1+e$, and there is a $t\in[0,1]$ satisfying

$$
pB+(1-p)f(t)\le 1+d,\qquad
p(B-b)\le e+d+(1-p)(t-f(t)). \tag{1}
$$

Two atoms in each law suffice. If $B>b$, the possible fractions form the closed interval $[0,A]$ where

$$
A=\max_{0\le t\le1} C(t),\qquad
C(t)=\min\left\{1,\frac{1+e}{b},
\frac{1+d-f(t)}{B-f(t)},
\frac{e+d+t-f(t)}{B-b+t-f(t)}\right\}. \tag{2}
$$

The denominators are positive because $f(t)\le t\le1$ and $B>b>1$. Continuity gives the maximum. Lean proves the criterion and the interval in `exact_test` and `exact_maximum`.

### Necessity

Convexity implies $f(x)\le x$ on $[0,1]$, $f(x)\ge x$ beyond 1, and $f(x)-x$ is nondecreasing there. The last fact follows by comparing slopes with the secant from zero. Consequently $Y_\nu\le X_\nu\le1$.

Split the alternative at $b$, putting equality in the upper part. If there is mass below $b$, take its conditional mean $t$. Jensen's inequality bounds its conditional mean of $f$ below by $f(t)$ and of $f(x)-x$ below by $f(t)-t$. If $t>1$ both lower bounds can be replaced by zero, so use $t=0$ in (1). Use zero also for an empty remainder. The upper part contributes at least $pb,pB,p(B-b)$ respectively to the means of $x,f(x),f(x)-x$. Thus

$$
pb\le X_\nu+e,\quad
pB+(1-p)f(t)\le Y_\nu+d,\quad
p(B-b)\le e+d+(1-p)(t-f(t))+Y_\nu-X_\nu.
\tag{3}
$$

This is the stronger form `balance`. Dropping the favorable terms gives (1).

### Construction

If $p(B-b)\le e+d$, use $\mu=p\delta_b+(1-p)\delta_0$ and $\nu=q\delta_1+(1-q)\delta_0$ with $q=\max(0,pb-e,pB-d)$. We have $q\le1$ by (1) and $pb\le1+e$. Also $q\le pb+e$ by the case assumption and $q\le pB+d$ by $B\ge b$. These are the required errors.

Otherwise the continuous function $(1-p)(s-f(s))$ starts at zero and reaches at least $p(B-b)-e-d$ at $t$. Choose $s\in[0,t]$ giving equality. Use

$$
\mu=p\delta_b+(1-p)\delta_s,\qquad
\nu=q\delta_1+(1-q)\delta_0,\qquad q=pb+(1-p)s+e.
$$

Then $q=pB+(1-p)f(s)-d\le1$ since nonnegative convex $f$ with $f(0)=0$ is nondecreasing. The signed errors are $-e,d$. This proves sufficiency and gives explicit witnesses in `two_weights` and `sufficient`. The formal utility `three` includes a third slot with zero weight in the alternative, and a redundant zero-weight term in the comparator.

## 4. Equal time increments

**Theorem 2.** For $r=2$ there is no optimization left. Put

$$
s=\max\left(0,\min\left(\frac12,\frac{b-1-be-d}{b-1+e}\right)\right).
\qquad A=C(s). \tag{4}
$$

To see this, let $Y(t),Z(t)$ be left minus right in the two inequalities (1) with $f(t)=t^2$. Direct expansion gives

$$
(b+s)Z(s)-(b+s-1)Y(s)=b-1-be-d-s(b-1+e).
$$

If a feasible $t$ is at least $s$, then $Y(s)\le Y(t)\le0$. For $s<1/2$ the identity has nonpositive right side, so $Z(s)\le0$. At $s=1/2$ this follows from maximality of $s-s^2$. If $t\le s$, then $Z(s)\le Z(t)\le0$. For $s>0$ the right side is nonnegative, giving $Y(s)\le0$. If $s=0$ then $t=0$. This proves `pivot_works` and `square_exact`.

At zero error the answer is $(2b-1)^{-2}$. As the errors increase, the optimal residual coordinate can move from $1/2$ through the interior to zero. Beyond that point the first moment, the second moment or the unit bound suffices.

## 5. Two finite-energy examples

Take $h=1$, $D=\log 4$, $\eta=\log 2$. Thus $M=4$, $b=2$, and the tested energies are $E\le\log 2$. The comparison measure is $\delta_1$ in both examples, at energy $\log 4$. The table uses the original ratios, before multiplication by $M$ and $M^r$.

| Offsets | Common first ratio and radius | Common later ratio and radius | Largest hidden weight | Alternative in the $x$ coordinate |
|---|---|---|---|---|
| $1,2$ | $7/32\pm1/32$ | $9/128\pm1/128$ | $11/36$ | $(11\delta_2+25\delta_{1/5})/36$ |
| $1,3$ | $15/64\pm1/64$ | $99/4096\pm35/4096$ | $1/4$ | $(\delta_2+3\delta_{1/2})/4$ |

In the quadratic example $e=d=1/4$ and $s=1/5$. The alternative has scaled moments $(3/4,5/4)$, and (4) gives $11/36$. To compare with the degree-two Chebyshev test of [#6396](https://github.com/OpenRSI-Foundation/physics-commons/issues/6396) and [#7282](https://github.com/OpenRSI-Foundation/physics-commons/issues/7282), take the same **pair** errors and exact normalization. On $[0,1]$ the polynomial $(2x-1)^2$ is bounded by one, and on $[b,M]$ it is at least $(2b-1)^2$. Comparing expectations therefore gives

$$
p\le\frac{1+4(e+d)}{(2b-1)^2}=\frac13.
$$

Here $11/36$ is strictly smaller by $1/36$. This compares two methods for this two-law question. It makes no claim about the different input errors or the higher orders in Sun's general theorem.

For the cubic example $e=1/8$, $d=35/32$. The alternative has scaled moments $(7/8,67/32)$. A direct upper certificate is $Q(x)=(x-1/2)^2(x+1)=x^3-3x/4+1/4$. On $[0,1]$, $0\le Q\le1/2$ by convexity and the endpoint values. For $x\ge2$, $Q\ge27/4$. Thus $p\le(1/2+d+3e/4)/(27/4)=1/4$.

Lean checks both sharp bounds and finite pairs in `quadratic_example` and `cubic_example`. The ratio conversions and a grid of exact rational regression tests are in [examples.py](examples.py). The grid supplies arithmetic checks only.

## 6. Finite energies and the missing endpoint

At $x>0$ the energy $D-(\log x)/h$ is finite and nonnegative for $x\le M$. At $x=0$ the inverse transformation fails.

**Theorem 3.** Suppose $B>b$. Every $0\le p'<A$ can be hidden with two **positive** coordinates in each law. This includes zero error in either or both readings. For $f(x)=x^r$, $r>1$, any comparator with no mass at zero attaining a maximum below one must be concentrated at 1. In particular, at zero errors no positive maximum is attained by finite-energy comparison laws.

**Proof of approximation.** Choose a feasible $p>p'$ and retain its $t$ in (1). The three nontrivial inequalities are strict at $p'$ because the coefficients of $p$ after rearrangement are $b,B-f(t),B-b+t-f(t)$, all positive. For $0<l<1$ put

$$
U_l(z)=l+(1-l)z,\qquad b_l=\frac{b-l}{1-l},\qquad
f_l(z)=\frac{f(U_l(z))-f(l)}{1-f(l)}.
$$

The new function has the same convexity, nonnegativity and endpoint properties. The denominator is positive since $f(l)\le l$. Strictness and continuity preserve the test at the same $p',t,e,d$ for all sufficiently small $l>0$. Apply the two-atom construction and undo the scaling. The support points become $b,U_l(s)$ and $1,l$. The errors shrink by factors $1-l$ and $1-f(l)$ respectively. Lean's `clip_test` and `finite_sharp` give these inequalities directly for the positive mass points, so there is no assumption of slack in the original reading errors.

**Proof of endpoint rigidity.** Assume $f(x)<x$ for $0<x<1$. If a comparator with $x>0$ almost surely has any probability below 1, then $Y_\nu<X_\nu<1$. Formula (3) now gives strict slack in all three nontrivial constraints at one $t$. If $p<1$ then $p<C(t)$, contradicting maximality. This is `endpoint_rigidity`.

**Noiseless consequence.** For a power with $r>1$ and zero errors, $pb\le1$ forces $p<1$. A finite-energy comparator attaining a positive maximum would have to be $\delta_1$, giving $X_\mu=Y_\mu=1$. Equality in strict Jensen forces $\mu=\delta_1$, contradicting $p>0$. The formal `exact_nonattainment` shows that any such positive fraction can be exceeded in the compactified problem. The approximation argument then gives a strictly larger finite-energy fraction as well. At exact readings the supremum is positive for every $b>1$, as seen by taking $t=1/2$ in (2).

## 7. Physical interpretation and boundary of the proof

The preceding bounds apply to a positive Laplace channel once its hypotheses have been justified. For a normalized diagonal transfer pairing the low-energy fraction is the tilted state weight. For a stress channel there can be further kinematic restrictions on its spectral law. Every finite positive-coordinate example gives an abstract positive Laplace law by the displayed inverse transformation and reversal of the tilt. A finite diagonal Hamiltonian realizes such a law. No claim of local stress-field realizability is made.

The distinction matters for [Jaffe and Witten's problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf). Two readings can rule out certain amounts of low-energy weight despite their errors. They cannot uniformly exclude every smaller amount. Establishing a positive continuum gap for all states in the vacuum complement still requires additional physical input.

# Proposed answers to Problems 1–3 of Boris Shapiro

This project proposes answers to the three problems in §§6–7, pp. 22–23 of Boris Shapiro’s [*Van Vleck spectra of high-order Heun operators: finite-band universality and exterior asymptotics*](https://doi.org/10.1007/s13324-026-01290-8), *Analysis and Mathematical Physics* **17**, article 6 (2027). All problem and equation numbers below follow that published edition.

**Working draft (s01), 31 December 2026.** Read the [paper](paper/main.pdf) or its [single-file TeX source](paper/main.tex). The finite arithmetic checks have been reproduced. Proof verification and Lean formalization are in progress. The manuscript awaits independent review.

Shapiro determined the limiting holomorphic moments of the spectral zeros and proved weak convergence when the leading roots are collinear. For noncollinear roots, a probability with a planar density can have the same moments as a measure on a tree. **Which measure do the spectral zeros select?**

The proposed answers below concern Heun operators of Fuchs index one and order $k\ge 3$. The monic leading polynomial $Q$ has degree $k+1$ and noncollinear roots, possibly repeated. The lower coefficients are arbitrary fixed polynomials with $\deg Q_j\le j+1$.

## Problem 1. A positive mother body

The normalized counting measures of the linear Van Vleck parameters converge weakly to a positive measure on a finite tree. Its logarithmic potential agrees with that of Shapiro’s averaged frozen Toeplitz measure on the unbounded component of the complement of the two supports. Every leaf is a root of $Q$. A root can also be a branch point, as at the center of the $k$-armed star for $Q(z)=z^{k+1}-z$. [Colbrook](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/research/solutions/1032-heun-star-counterexample/aim1032.pdf) reported the three-arm case with $k=3$ and $Q_1=Q_2=0$.

## Problem 2. Convergence and support

The spectra converge in Hausdorff distance to that same tree. Given $k$, the first $k+2$ Laurent coefficients of the exterior Cauchy transform recover $Q$. Include all its roots in the tree. Include any other parameter $t$ exactly when at least two shortest rays lead from $t$ to the cylindrical end at infinity in the metric

$$
ds_t=\left|\frac{z-t}{Q(z)}\right|^{1/k}|dz|.
$$

## Problem 3. Periods, jumps and uniqueness

Write $\omega=y\,dz$ on the curve $y^k=(z-t)/Q(z)$. The exterior Cauchy transform is the relative period $\frac{1}{k}\int_b\omega/(z-t)$ along the outgoing path from the point above $t$ to the end where $zy\to1$. When the shortest ray changes across an oriented edge, the jump is $C_i-C_j=-\Pi'(t)$. The WKB action period $\Pi$ integrates $\omega$ out along the ray selected on the left and back along the one selected on the right.

For quartic $Q$ ($k=3$), Shapiro’s equation (25) near infinity determines the spectral measure uniquely within the following class. A compactly supported finite positive measure $\rho$ is admissible if, for each $t$ in its support with $Q(t)\ne 0$, there exists a compactly supported probability $\sigma_t$ in the $z$-plane whose Cauchy transform satisfies

$$
C_{\sigma_t}(z)^3=\frac{z-t}{Q(z)}
\qquad\text{for planar almost every }z.
$$

The auxiliary probability may depend on $t$. Without the admissibility condition, even positive measures in the convex hull of the roots can share the same exterior transform.

## Reproducing the finite comparisons

Use Python 3.10 or later and a C++17 compiler with signed 128-bit integer support. Keep assertions enabled in both languages. From the project root, enter [the certificate directory](certificate/) and run both scripts.

~~~sh
cd certificate
python3 -B lowcheck.py
python3 -B verify.py
~~~

The first script checks orders three and four. The second checks higher-order bounds used in Appendix A. The draft gives alternative proofs of several bounds, including the angular averages and mass estimates. Their Lean sources are in [Phase](HeunSpectralTrees/Phase/) and [Spatial](HeunSpectralTrees/Spatial/). The analytic reductions, the finite comparisons and their connections to the main theorems remain under examination.

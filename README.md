# Van Vleck spectral trees for high-order Heun operators

**Proposed answers to Boris Shapiro’s Problems 1–3**

This project addresses the three problems in §§6–7, pp. 22–23 of Boris Shapiro’s [*Van Vleck spectra of high-order Heun operators: finite-band universality and exterior asymptotics*](https://doi.org/10.1007/s13324-026-01290-8), *Analysis and Mathematical Physics* **17**, article 6 (2027). All problem and equation numbers below follow that published edition.

**[Read the illustrated paper](paper/main.pdf)** · [Single-file TeX source](paper/main.tex)

**Preprint, 31 December 2026 (s06).** The manuscript has not been peer reviewed.

Shapiro determined the limiting holomorphic moments of the spectral zeros and proved weak convergence when the leading roots are collinear. For noncollinear roots, a probability with a planar density can have the same moments as a measure on a tree. **Which measure do the spectral zeros select?**

We prove that the normalized counting measures converge weakly to a probability measure whose support is a finite tree. We consider Heun operators of Fuchs index one and order $k\ge 3$. The monic leading polynomial $Q$ has degree $k+1$ and noncollinear roots, possibly repeated. The lower coefficients are arbitrary fixed polynomials with $\deg Q_j\le j+1$.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper is proved in Lean 4 under its stated hypotheses. The proofs cover the unnumbered results and the bounds obtained by finite comparisons. They assume no unproved external theorem. The [audit](checks/) shows that their transitive axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

Start with [Figure 1, p. 2](paper/main.pdf#page=2). The Dirichlet probability measure on the shaded triangle and the limiting spectral probability measure on the three arms have the same holomorphic moments.

[Figure 2, p. 4](paper/main.pdf#page=4) shows finite spectra for four asymmetric root configurations with $k=3,5,9,10$ and $n=30k$. The dots mark the computed eigenvalues of $B_n$ with all lower coefficients set to zero. These computations serve only as illustrations and lie outside the Lean verification. [Figure 3, p. 11](paper/main.pdf#page=11) shows how competing shortest rays select a branch, and [Figure 5, p. 25](paper/main.pdf#page=25) relates the switch to the mass on an edge.

## Problem 1. A positive mother body

The normalized counting measures of the linear Van Vleck parameters converge weakly to a positive measure on a finite tree. Its logarithmic potential agrees with that of Shapiro’s averaged frozen Toeplitz measure on the unbounded component of the complement of the union of the two supports. Every leaf is a root of $Q$. A root can also be a branch point, as at the center of the $k$-armed star for $Q(z)=z^{k+1}-z$. [Colbrook](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/research/solutions/1032-heun-star-counterexample/aim1032.pdf) gives the full-sequence limit for $k=3$ with zero lower coefficients. Section 6 of that manuscript (p. 5) also states the same star and probability law for all $k\ge3$ along $n=kq$, again with zero lower coefficients. Here the result holds along the full sequence for every $k\ge3$ and arbitrary fixed lower coefficients satisfying the degree bounds.

## Problem 2. Convergence and support

The spectra converge in Hausdorff distance to that same tree. Given $k$, the first $k+2$ Laurent coefficients of the exterior Cauchy transform recover $Q$. Include all its roots in the tree. Include any other parameter $t$ exactly when at least two shortest rays lead from $t$ to the cylindrical end at infinity in the metric

$$
ds_t=\left|\frac{z-t}{Q(z)}\right|^{1/k}|dz|.
$$

## Problem 3. Periods, jumps and uniqueness

Write $\omega=y\,dz$ on the curve $y^k=(z-t)/Q(z)$. The exterior Cauchy transform is the relative period $\frac{1}{k}\int_b\omega/(z-t)$ along the outgoing path from the point above $t$ to the end where $zy\to1$. When the shortest ray changes across an oriented ordinary edge, the jump is $C_i-C_j=-\Pi'(t)$. The WKB action period $\Pi$ integrates $\omega$ out along the ray selected on the left and back along the one selected on the right.

For quartic $Q$ ($k=3$), Shapiro’s equation (25) near infinity determines the spectral measure uniquely within the following class. A compactly supported finite positive measure $\rho$ is admissible if, for each $t$ in its support with $Q(t)\ne 0$, there exists a compactly supported probability $\sigma_t$ in the $z$-plane whose Cauchy transform satisfies

$$
C_{\sigma_t}(z)^3=\frac{z-t}{Q(z)}
\qquad\text{for planar almost every }z.
$$

The auxiliary probability may depend on $t$. Without the admissibility condition, even positive measures in the convex hull of the roots can share the same exterior transform.

## Reading and checking the Lean proofs

The [main theorems](HeunSpectralTrees/Main/ThreeProblems.lean) are `spectral_tree`, `connected_exterior` and `periods_on_tree` in the namespace `HeunSpectralTrees`. For the two branches and the signed density see [`spectral_jump`](HeunSpectralTrees/Main/ExteriorBranch.lean). The [quartic case and star family](HeunSpectralTrees/Main/Quartic.lean) give `quartic_characterization`, `star_selection` and `vertical_jump`.

The project uses Lean 4.35.0 and [mathlib at commit 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). From the project root, with the pinned dependencies available, run

~~~sh
lake build HeunSpectralTrees
for check in checks/Verify*.lean
do
  lake env lean "$check" || exit 1
done
~~~

The first command builds the library. Each of the nine [verification files](checks/) then prints the types, definitions or proofs, and axiom dependencies of 2,161 declarations.

## Palomar comparison

The [configuration](comparator.json) selects four statements in the namespace `PalomarHST`. Each starts with the polynomials of the operator. The conclusions use the full sequence of normalized spectral measures, including when the leading polynomial has repeated roots.

| Statement | Conclusions compared |
| --- | --- |
| `spectral_selection` | Weak convergence, Hausdorff convergence to the tree of roots and ties, the potential formula, vertex degrees, the mother body property and recovery of $Q$ from moments |
| `exterior_selection` | The pointwise test for the support, uniqueness among admissible measures and a distinct planar probability with the same exterior germ |
| `quartic_selection` | The characterization in order three with the coefficients of equation (25) |
| `period_jump` | The two branches at an ordinary point, their jump from an action period on a closed chain and the local mass formula |

The [Challenge](PalomarHST/Challenge.lean) imports only Mathlib and has one deliberate `sorry` for each statement. The [Solution](PalomarHST/Solution.lean) imports the proofs independently. Both modules define the same names, so inspect them in separate Lean sessions. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. To compile both modules, run

~~~sh
lake build PalomarHST.Challenge PalomarHST.Solution
~~~

The [metadata](formalization.yaml) links the statements to Theorems 1.1 and 1.3. The library also proves the separate relative integral along an outgoing ray, constructs the closed chain from the two rays, and treats the star family and the rotation result. These proofs lie outside the four selected statements.

## Reproducing the finite comparisons

Use Python 3.10 or later and a C++17 compiler with signed 128-bit integer support. Keep assertions enabled in both languages. From the project root, enter [the certificate directory](certificate/) and run both scripts.

~~~sh
cd certificate
python3 -B lowcheck.py
python3 -B verify.py
~~~

The first script checks orders three and four. The second checks higher-order bounds used in Appendix A. The paper gives alternative proofs of several bounds, including the angular averages and mass estimates. Their Lean sources are in [Phase](HeunSpectralTrees/Phase/) and [Spatial](HeunSpectralTrees/Spatial/). The four-variable comparison has a separate Lean verification using 1,114 subboxes, 211,357 leaves and 422,708 nodes. Each leaf inequality is recomputed in Lean. [HighOrientation.lean](HeunSpectralTrees/Finite/HighOrientation.lean) connects the bounds to the required orientation for orders at least five.

To compare the subdivision files with the outputs of both C++ search programs and regenerate the corresponding Lean source for comparison, run the following from the project root with `g++` available.

~~~sh
python3 -B certificate/check_lean_plans.py --cpp
~~~

Omit `--cpp` to check the generated source using the supplied subdivisions. Either command checks reproducibility. The mathematical verification requires Lean.

## Authorship and licenses

YURI ODAGIRI is the author and responsible maintainer of this formalization. AI systems generated most of the work. YURI ODAGIRI understands parts of it. Only AI agents reviewed the Lean code.

The original code is available under the [Apache License 2.0](LICENSE). The paper and its LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party dependencies retain their own licenses and notices.

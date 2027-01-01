module

public import Mathlib
import HeunSpectralTrees.Main.Quartic

/-!
# Limiting Van Vleck spectra

Fix the order k and polynomials P₁, ..., Pₖ. The leading polynomial is
monic of degree k + 1 and its roots are not collinear. Multiplicities
are allowed. The other coefficients need only satisfy the stated degree
bounds. Indices outside 1, ..., k play no role.
-/

@[expose] public noncomputable section

namespace PalomarHST

open Polynomial Filter MeasureTheory ProbabilityTheory Set Metric Bornology
open scoped Topology MeasureTheory ENNReal Sym2

/-- Coefficient matrix of X minus the differential operator divided by
the leading coefficient of its action on X^n, in degrees 0 through n.
A zero normalizing coefficient at a small n uses Lean's total inverse. -/
def matrix (k : ℕ) (P : ℕ → ℂ[X]) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  let c := ∑ j ∈ Finset.Icc 1 k, (P j).coeff (j + 1) * n.descFactorial j
  let D := fun p : ℂ[X] => ∑ j ∈ Finset.Icc 1 k, P j * derivative^[j] p
  Matrix.of fun i j => (X * X ^ (j : ℕ) - c⁻¹ • D (X ^ (j : ℕ))).coeff i

/-- Normalized eigenvalue counting measure, with algebraic multiplicities. -/
def empirical {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : Measure ℂ :=
  ((n : ℝ≥0∞) + 1)⁻¹ • (M.charpoly.roots.map Measure.dirac).sum

/-- Weak convergence of the normalized spectral measures to μ. -/
def limiting (k : ℕ) (P : ℕ → ℂ[X]) (μ : ProbabilityMeasure ℂ) : Prop :=
  ∃ ν : ℕ → ProbabilityMeasure ℂ, (∀ n, (ν n : Measure ℂ) = empirical (matrix k P n)) ∧
    Tendsto ν atTop (𝓝 μ)

/-- Toeplitz section at a frozen parameter x, with the origin translated to a. -/
def frozen (k : ℕ) (Q : ℂ[X]) (a : ℂ) (x : ℝ) (n : ℕ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j =>
    let d : ℤ := (i.val : ℤ) - j.val
    (if d = 1 then 1 else 0) -
      (if 0 ≤ d + k then (taylor a Q).coeff (d + k).toNat else 0) * (x:ℂ)^k

/-- Lebesgue probability on the mixing interval. -/
def mixing : Measure ℝ := volume.restrict (Ioc 0 1)

/-- The logarithmic potential with positive logarithm convention. -/
def potential (μ : Measure ℂ) (z : ℂ) := ∫ u, Real.log ‖z-u‖ ∂μ

/-- Average a measurable family of subsequential limits of the frozen
sections. The two potentials agree in the unbounded component outside
the union of their supports, in the translated coordinates. -/
def mother (k : ℕ) (Q : ℂ[X]) (μ : ProbabilityMeasure ℂ) : Prop :=
  ∀ a, Q.IsRoot a → ∃ κ : Kernel ℝ ℂ, ∃ _h : IsMarkovKernel κ,
    (∀ᵐ x ∂mixing, ∃ (φ : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure ℂ),
      (∀ n, (ν n : Measure ℂ) = empirical (frozen k Q a x n)) ∧
      Tendsto φ atTop atTop ∧ Tendsto (ν ∘ φ) atTop (𝓝 (⟨κ x, inferInstance⟩ : ProbabilityMeasure ℂ))) ∧
    IsCompact (κ ∘ₘ mixing).support ∧
    ∀ z : ℂ, ¬ IsBounded (connectedComponentIn
      ((μ.map (· - a) : Measure ℂ).support ∪ (κ ∘ₘ mixing).support)ᶜ z) →
      potential (μ.map (· - a)) z = potential (κ ∘ₘ mixing) z

/-- Distance from z to S in |(w-t)/Q(w)|^(1/k) |dw|. The velocity
parametrizes an absolutely continuous path on [0,L]. -/
def distance (k : ℕ) (Q : ℂ[X]) (t z : ℂ) (S : Set ℂ) : ℝ :=
  sInf {r | ∃ (L : ℝ) (v : ℝ → ℂ), 0 ≤ L ∧ IntervalIntegrable v volume 0 L ∧
    (z + ∫ x in (0 : ℝ)..L, v x) ∈ S ∧
    let f := fun x => let w := z + ∫ u in (0 : ℝ)..x, v u
                      ‖(w - t) / Q.eval w‖ ^ (1 / (k : ℝ)) * ‖v x‖
    IntervalIntegrable f volume 0 L ∧ r = ∫ x in (0 : ℝ)..L, f x}

/-- A high level of the radial primitive normalized by log |z| at infinity. -/
def level (k : ℕ) (Q : ℂ[X]) (t : ℂ) (L : ℝ) : Set ℂ :=
  {z | 1 + ‖t‖ + (Q.roots.map fun ξ => ‖ξ‖).sum ≤ ‖z‖ ∧
    Real.log ‖z‖ - (∫ u in Ioi (1 : ℝ),
      let w := (u : ℂ) * z
      (((w ^ k * (w - t) / Q.eval w) ^ (1 / (k : ℂ))).re - 1) / u) = L}

/-- A unit-speed shortest ray from t to the cylindrical end.
Negative times are fixed so that different rays differ at positive times. -/
def ray (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ : ℝ → ℂ) : Prop :=
  (∀ s ≤ 0, γ s = t) ∧ Continuous γ ∧
  (∀ r s : ℝ, 0 ≤ r → r ≤ s → distance k Q t (γ r) {γ s} = s - r) ∧
  ∀ᶠ L : ℝ in atTop, γ (distance k Q t t (level k Q t L)) ∈ level k Q t L

/-- Leading roots together with nonroots having at least two shortest rays. -/
def locus (k : ℕ) (Q : ℂ[X]) : Set ℂ :=
  (Q.roots.toFinset : Set ℂ) ∪ {t | Q.eval t ≠ 0 ∧
    ∃ γ δ, ray k Q t γ ∧ ray k Q t δ ∧ γ ≠ δ}

/-- An embedded finite tree presented by vertices and pairwise disjoint
open analytic arcs of positive mass. The graph has no parallel edges,
contains every root among its vertices and has only roots for leaves. -/
def onTree (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) : Prop :=
  ∃ (V : Set ℂ) (E : Set (Set ℂ)) (a b : E → V),
    V.Finite ∧ Finite E ∧ (Q.roots.toFinset : Set ℂ) ⊆ V ∧
    μ.support = V ∪ ⋃ e : E, e.val ∧
    (∀ e f : E, e ≠ f → Disjoint e.val f.val) ∧
    (∀ e : E, Disjoint e.val V ∧ 0 < μ.real e.val ∧
      ∃ (u v : ℝ) (z : ℝ → ℂ), u < v ∧ ContinuousOn z (Icc u v) ∧
        InjOn z (Icc u v) ∧ (∀ t ∈ Ioo u v, AnalyticAt ℝ z t) ∧
        z u = a e ∧ z v = b e ∧ e.val = z '' Ioo u v) ∧
    Function.Injective (fun e : E => s(a e,b e)) ∧
    let G := SimpleGraph.fromEdgeSet (Set.range fun e : E => s(a e,b e))
    G.IsTree ∧
    (∀ v : V, Nat.card (G.neighborSet v) = Nat.card {γ // ray k Q v γ}) ∧
    (∀ t ∈ locus k Q \ V, Q.eval t ≠ 0 ∧ Nat.card {γ // ray k Q t γ} = 2) ∧
    ∀ v : V, Nat.card (G.neighborSet v) = 1 → v.val ∈ Q.roots.toFinset

/-- Reconstruct a polynomial using only the first k+2 moments. -/
def recover (k : ℕ) (μ : Measure ℂ) : ℂ[X] :=
  let M := ∑ m ∈ Finset.range (k+2), monomial m
    ((ascPochhammer ℂ m).eval ((k:ℂ)⁻¹+1) / (m.factorial:ℂ) * ∫ z, z^m ∂μ)
  reflect (k+1) (PowerSeries.trunc (k+2) (((↑M : PowerSeries ℂ)^k)⁻¹))

/-- Cauchy transform. -/
def cauchy (ρ : Measure ℂ) (z : ℂ) : ℂ := ∫ x, 1 / (z-x) ∂ρ

/-- At each t the witness is a separate compactly supported probability.
The algebraic relation is required almost everywhere for planar area. -/
def admits (k : ℕ) (Q : ℂ[X]) (t : ℂ) : Prop :=
  ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
    ∀ᵐ z ∂volume, cauchy σ z ^ k = (z-t) / Q.eval z

/-- The order k differential equation for a germ at infinity. -/
def exterior (k : ℕ) (Q : ℂ[X]) (F : ℂ → ℂ) : Prop :=
  ∀ᶠ t in cobounded ℂ, (∑ j ∈ Finset.range (k+1),
    ((k:ℂ) + 1 - j) / ((j.factorial : ℂ) *
      (ascPochhammer ℂ (k-j)).eval (1 - (k : ℂ)⁻¹)) *
      (derivative^[j] Q).eval t * iteratedDeriv (k-j) F t) = -1 / ((k : ℂ) - 1)

/-- A period of y dz. The integer coefficients form a closed chain
on Q(z) y^k = z-t. For nearby s, the principal power near 1 transports
each lift from t to s along its fixed projection. -/
def period (k : ℕ) (Q : ℂ[X]) (t : ℂ) (A : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (z y : Fin m → ℝ → ℂ) (n : Fin m → ℤ),
    (∀ i, (∀ x ∈ Icc (0:ℝ) 1,
      z i x - t ≠ 0 ∧ Q.eval (z i x) * y i x ^ k = z i x - t) ∧
      (∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (z i) x) ∧
      ContinuousOn (deriv (z i)) (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ContinuousAt (y i) x) ∧
    (∀ f : ℂ → ℂ → ℂ, ∑ i, (n i : ℂ) * (f (z i 1) (y i 1) - f (z i 0) (y i 0)) = 0) ∧
    ∀ᶠ s in 𝓝 t, A s = ∑ i, (n i : ℂ) * ∫ x in Ioo (0:ℝ) 1,
      y i x * (1 - (s-t) * (z i x - t)⁻¹) ^ (k:ℂ)⁻¹ * deriv (z i) x

/-- Problems 1 and 2. Full weak and Hausdorff convergence to the
embedded tree, the mother body property and recovery from moments. -/
theorem spectral_selection {k : ℕ} (P : ℕ → ℂ[X]) (hk : 3 ≤ k)
    (hd : ∀ j ∈ Finset.Icc 1 k, (P j).natDegree ≤ j+1)
    (ht : (P k).natDegree = k+1) (hm : (P k).Monic)
    (hn : ¬ Collinear ℝ ((P k).roots.toFinset : Set ℂ)) :
    ∃ μ : ProbabilityMeasure ℂ, limiting k P μ ∧
      Tendsto (fun n => hausdorffDist ((matrix k P n).charpoly.roots.toFinset : Set ℂ)
        (locus k (P k))) atTop (𝓝 0) ∧
      (μ : Measure ℂ).support = locus k (P k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((P k).rootSet ℂ) ∧
      NullSingletonClass (μ : Measure ℂ) ∧ IsCompact (μ : Measure ℂ).support ∧
      volume (μ : Measure ℂ).support = 0 ∧ IsPreconnected (locus k (P k))ᶜ ∧
      Continuous (potential μ) ∧
      (∀ t, Integrable (fun x => Real.log ‖t-x‖) (μ : Measure ℂ)) ∧
      (∀ t, ∀ᶠ L : ℝ in atTop,
        potential μ t = L - distance k (P k) t t (level k (P k) t L) -
          ∫ u in (0:ℝ)..1, (1 - (1-u)^(1/(k:ℝ))) / u) ∧
      onTree k (P k) μ ∧
      mother k (P k) μ ∧ recover k μ = P k := by
  let A : HeunSpectralTrees.Operator k := ⟨P, by omega, hd, ht, hm⟩
  obtain ⟨μ,V,h,w,d,hH,hc₀,h0,hi,hs,hc,ht',_,hv,_,_,_,hr,hf,_⟩ :=
    HeunSpectralTrees.spectral_tree A hk hn
  refine ⟨μ,⟨A.spectralMeasure,fun _ => rfl,w⟩,d,hs,hc,h0,ht',hv,h.complement,hc₀,hi,?_,?_,?_,hr⟩
  · intro t
    have hp : 0 < k := by omega
    filter_upwards [HeunSpectralTrees.Geometry.eventually_regularLevel hp ht hm t] with L hL
    exact (congrFun hH t).trans (congrArg (· - HeunSpectralTrees.heightConstant k)
      (hL.height hp ht hm (HeunSpectralTrees.Geometry.multiplicity_lt_order ht hn)))
  · open HeunSpectralTrees.Planar in
      refine ⟨V,edgeSet k (A.Q k) μ V,edgeStart,edgeStop,h.subdivision.finite,h.finite,
        h.roots,hs.trans (by simpa only [Subtype.range_coe] using h.subdivision.covers),edge_disjoint,?_,h.simple,h.tree,h.degree,h.ordinary,h.leaves⟩
    intro e
    let p := HeunSpectralTrees.Planar.edge e
    refine ⟨p.avoid,h.positive e,p.a,p.b,p.g.z p.i,p.hab,p.continuous,?_,?_,rfl,rfl,p.arc⟩
    · apply (p.g.star.injective p.i).mono
      intro y hy
      have hx : y ∈ Icc p.a p.b := hy
      exact ⟨p.ha.1.1.trans hx.1, (hx.2.trans p.hb.1.2).trans_lt p.g.cut.2⟩
    · exact fun _ hx => p.g.star.analytic p.i _
        ⟨p.ha.1.1.trans_lt hx.1,hx.2.trans_le (p.hb.1.2.trans p.g.cut.2.le)⟩
  · intro a ha
    obtain ⟨κ,hκ,hf',hcomp,he⟩ := (hf a ha).2
    refine ⟨κ,hκ,?_,hcomp,he⟩
    filter_upwards [hf'] with x hx
    obtain ⟨φ,hφ,hx⟩ := hx
    exact ⟨φ,(A.translate a).frozenMeasure x,fun _ => rfl,hφ,hx⟩

/-- Problem 3. The pointwise test recovers the entire support.
The exterior equation determines the limit among all admissible finite
measures, but the same exterior germ occurs for a planar probability. -/
theorem exterior_selection {k : ℕ} (P : ℕ → ℂ[X]) (hk : 3 ≤ k)
    (hd : ∀ j ∈ Finset.Icc 1 k, (P j).natDegree ≤ j+1)
    (ht : (P k).natDegree = k+1) (hm : (P k).Monic)
    (hn : ¬ Collinear ℝ ((P k).roots.toFinset : Set ℂ)) :
    ∃ μ : ProbabilityMeasure ℂ, limiting k P μ ∧
      {t | (P k).eval t = 0 ∨ admits k (P k) t} = (μ : Measure ℂ).support ∧
      (∀ ρ : Measure ℂ, (IsFiniteMeasure ρ ∧ IsCompact ρ.support ∧
        ∀ t ∈ ρ.support, (P k).eval t ≠ 0 → admits k (P k) t) ∧
          exterior k (P k) (cauchy ρ) ↔ ρ = (μ : Measure ℂ)) ∧
      ∃ ν : ProbabilityMeasure ℂ, ν ≠ μ ∧
        (ν : Measure ℂ).support = convexHull ℝ ((P k).rootSet ℂ) ∧
        (ν : Measure ℂ) ≪ volume ∧ exterior k (P k) (cauchy ν) ∧
        ∀ᶠ z in cobounded ℂ, cauchy ν z = cauchy μ z := by
  let A : HeunSpectralTrees.Operator k := ⟨P, by omega, hd, ht, hm⟩
  obtain ⟨μ,_,_,w,_,_,_,_,_,_,_,_,_,_,_,_,hs,_,_,hu,_,hv⟩ :=
    HeunSpectralTrees.spectral_tree A hk hn
  exact ⟨μ,⟨A.spectralMeasure,fun _ => rfl,w⟩,hs,hu,hv⟩

/-- The quartic case in the normalization of Shapiro's equation (25). -/
theorem quartic_selection (P : ℕ → ℂ[X])
    (hd : ∀ j ∈ Finset.Icc 1 3, (P j).natDegree ≤ j+1)
    (ht : (P 3).natDegree = 4) (hm : (P 3).Monic)
    (hn : ¬ Collinear ℝ ((P 3).roots.toFinset : Set ℂ)) :
    let Q := P 3
    ∃ μ : ProbabilityMeasure ℂ, limiting 3 P μ ∧
      ∀ ρ : Measure ℂ, let F := cauchy ρ
        (IsFiniteMeasure ρ ∧ IsCompact ρ.support ∧
          (∀ t ∈ ρ.support, Q.eval t ≠ 0 → admits 3 Q t) ∧
          (∀ᶠ t in cobounded ℂ,
            81 * Q.eval t * iteratedDeriv 3 F t +
            162 * Q.derivative.eval t * iteratedDeriv 2 F t +
            90 * Q.derivative.derivative.eval t * deriv F t +
            10 * Q.derivative.derivative.derivative.eval t * F t + 30 = 0)) ↔
            ρ = (μ : Measure ℂ) := by
  let A : HeunSpectralTrees.Operator 3 := ⟨P, by decide, hd, ht, hm⟩
  obtain ⟨μ,w,h⟩ := HeunSpectralTrees.quartic_characterization A hn
  exact ⟨μ,⟨A.spectralMeasure, fun _ => rfl,w⟩,h⟩

/-- Problem 3. At a nonroot with exactly two shortest rays the
branches of the Cauchy transform differ by the negative derivative
of an action period. Its imaginary increment u gives mass du/(2π). -/
theorem period_jump {k : ℕ} (P : ℕ → ℂ[X]) (hk : 3 ≤ k)
    (hd : ∀ j ∈ Finset.Icc 1 k, (P j).natDegree ≤ j+1)
    (ht : (P k).natDegree = k+1) (hm : (P k).Monic)
    (hn : ¬ Collinear ℝ ((P k).roots.toFinset : Set ℂ)) :
    ∃ μ : ProbabilityMeasure ℂ, limiting k P μ ∧
    ∀ t : ℂ, (P k).eval t ≠ 0 →
      (∃ γ δ, ray k (P k) t γ ∧ ray k (P k) t δ ∧ γ ≠ δ) →
      (∀ γ δ η, ray k (P k) t γ → ray k (P k) t δ → ray k (P k) t η →
        γ ≠ δ → η = γ ∨ η = δ) →
    ∃ (B C : ℂ → ℂ) (n : ℤ), AnalyticAt ℂ B t ∧ AnalyticAt ℂ C t ∧
      period k (P k) t (fun s => B s - C s + n * (2 * Real.pi * Complex.I)) ∧
      deriv B t ≠ deriv C t ∧
      (∀ᶠ z in 𝓝 t, ((B z).re < (C z).re → cauchy μ z = -deriv B z) ∧
        ((C z).re < (B z).re → cauchy μ z = -deriv C z)) ∧
      ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
        AnalyticOnNhd ℂ w (ball 0 r) ∧
        let e := fun u : ℝ => w (u * Complex.I)
        (∀ u ∈ Ioo (-r) r, (B (e u)-C (e u)).re = 0 ∧
          (B (e u)-C (e u)).im = (B t-C t).im + u ∧
          (deriv B (e u)-deriv C (e u)) * deriv e u = Complex.I) ∧
        (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
          ((volume.restrict (Ioo (-r) r)).map e).restrict (ball t d) := by
  let A : HeunSpectralTrees.Operator k := ⟨P, by omega, hd, ht, hm⟩
  obtain ⟨μ,_,_,hw,_⟩ := HeunSpectralTrees.spectral_tree A hk hn
  refine ⟨μ,⟨A.spectralMeasure,fun _ => rfl,hw⟩,?_⟩
  intro t hq he htwo
  obtain ⟨γ,δ,B,C,_,hbc,_,_,⟨n,hp,_,hnz,_⟩,hs,w,r,d,hr,hd',hw',hw'',_,hu,hdens⟩ :=
    HeunSpectralTrees.spectral_jump A (by omega) hn hw (t := t) ⟨hq,he,htwo⟩
  refine ⟨B,C,n,hbc.left,hbc.right,?_,?_,hs,w,r,d,hr,hd',hw',hw'',?_,hdens⟩
  · obtain ⟨m,z,y,N,hreg,hc,hg⟩ := hp
    refine ⟨m,z,y,N,fun i => ⟨(hreg i).regular,(hreg i).diff,(hreg i).smooth,(hreg i).lift⟩,
      hc,?_⟩
    filter_upwards [hg] with s h
    have h' := h.1
    simp only [HeunSpectralTrees.Periods.action_integral] at h'
    exact h'
  · intro hh
    exact hnz (by simp [HeunSpectralTrees.Periods.jumpEta,hh])
  · intro u huh
    exact ⟨(hu u huh).1,(hu u huh).2.1,(hu u huh).2.2.1⟩

end PalomarHST

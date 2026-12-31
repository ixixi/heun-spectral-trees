module

public import HeunSpectralTrees.Periods.Cauchy
public import HeunSpectralTrees.Periods.Mass
public import HeunSpectralTrees.Periods.Unicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The pointwise support condition from Problem 3

The auxiliary probability may depend on the parameter. The competing
spectral measure need not be a probability. The common support set is
specified by an equation on the auxiliary plane, without any choice of cuts.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Polynomial Filter Bornology Set
open scoped Topology

/-- A probability witness on the z-plane at a single point t. -/
def admitsAuxiliary (k : ℕ) (Q : ℂ[X]) (t : ℂ) : Prop :=
  ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
    ∀ᵐ z ∂volume, (∫ x, 1 / (z - x) ∂(σ : Measure ℂ)) ^ k = (z - t) / Q.eval z

/-- Definition 1.2. -/
def admissible (k : ℕ) (Q : ℂ[X]) (ρ : Measure ℂ) : Prop :=
  IsFiniteMeasure ρ ∧ IsCompact ρ.support ∧
  ∀ t ∈ ρ.support, Q.eval t ≠ 0 → admitsAuxiliary k Q t

/-- The set selected by the pointwise test, including the leading roots. -/
def auxiliaryLocus (k : ℕ) (Q : ℂ[X]) :=
  {t | Q.eval t = 0 ∨ admitsAuxiliary k Q t}

variable {k : ℕ} {Q : ℂ[X]} {μ ν : Measure ℂ}

theorem admissible_iff :
    admissible k Q μ ↔ IsFiniteMeasure μ ∧ IsCompact μ.support ∧
      μ.support ⊆ auxiliaryLocus k Q := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h t ht
    exact or_iff_not_imp_left.mpr (h t ht)
  · intro h t ht hn
    exact (h ht).resolve_left hn

/-- Clearing Q does not change the plane-a.e. test, including when its
leading roots have multiplicities. -/
theorem auxiliary_iff_cleared (hQ : Q ≠ 0) (k : ℕ) (t : ℂ) :
    admitsAuxiliary k Q t ↔
    ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
      ∀ᵐ z ∂volume, Q.eval z * (∫ x, 1 / (z - x) ∂(σ : Measure ℂ)) ^ k = z - t := by
  have hn : ∀ᵐ z ∂volume, Q.eval z ≠ 0 := by
    filter_upwards [Q.roots.toFinset.finite_toSet.countable.ae_notMem volume] with z hz
    exact fun he => hz (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr he))
  unfold admitsAuxiliary
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  constructor
  · intro h
    filter_upwards [h, hn] with z he hz
    rw [he, mul_div_cancel₀ _ hz]
  · intro h
    filter_upwards [h, hn] with z he hz
    exact (eq_div_iff hz).mpr ((mul_comm _ _).trans he)

/-- The exterior condition in Theorem 1.3 uses only the differential
equation. It makes no assertion about the mass or the complement. -/
def solvesExterior (k : ℕ) (Q : ℂ[X]) (ρ : Measure ℂ) : Prop :=
  ∀ᶠ z in cobounded ℂ, pfOperator k Q (fun w => ∫ x, 1 / (w - x) ∂ρ) z =
    -1 / ((k : ℂ) - 1)

theorem solvesExterior_three (Q : ℂ[X]) (ρ : Measure ℂ) :
    solvesExterior 3 Q ρ ↔
    let F := fun z : ℂ => ∫ x, 1 / (z - x) ∂ρ
    ∀ᶠ t in cobounded ℂ,
      81 * Q.eval t * iteratedDeriv 3 F t +
      162 * Q.derivative.eval t * iteratedDeriv 2 F t +
      90 * Q.derivative.derivative.eval t * deriv F t +
      10 * Q.derivative.derivative.derivative.eval t * F t + 30 = 0 := by
  simp only [solvesExterior, Nat.cast_ofNat, quartic_iff]

theorem cauchy_exterior_eq (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : IsCompact μ.support)
    (hν : IsCompact ν.support) (eμ : solvesExterior k Q μ) (eν : solvesExterior k Q ν) :
    ∀ᶠ (z : ℂ) in cobounded ℂ, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν := by
  refine pf_unique hk hQ hm ?_ ?_ ((eμ.and eν).mono fun _ h => h.1.trans h.2.symm)
  · rw [Metric.cobounded_eq_cocompact]
    filter_upwards [hμ.compl_mem_cocompact] with z hz
    exact cauchy_analytic (Subset.refl μ.support) z hz
  · rw [Metric.cobounded_eq_cocompact]
    filter_upwards [hν.compl_mem_cocompact] with z hz
    exact cauchy_analytic (Subset.refl ν.support) z hz

/-- The total mass is determined even before applying the support
condition. -/
theorem exterior_mass_eq (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : IsCompact μ.support)
    (hν : IsCompact ν.support) (eμ : solvesExterior k Q μ) (eν : solvesExterior k Q ν) :
    μ univ = ν univ :=
  cauchy_mass_eq hμ hν (cauchy_exterior_eq hk hQ hm hμ hν eμ eν)

/-- A reduction for arbitrary common compact supports of zero area with
connected complement. This covers the transform comparison both on the
selected tree and on a closed segment once the corresponding geometric
facts have been established. -/
theorem cauchy_ae_eq_on_common_support (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1)
    (hm : Q.Monic) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : Set ℂ} (ht : IsCompact T) (hc : IsPreconnected Tᶜ) (hz : volume T = 0)
    (hμ : μ.support ⊆ T) (hν : ν.support ⊆ T)
    (eμ : solvesExterior k Q μ) (eν : solvesExterior k Q ν) :
    ∀ᵐ z ∂volume, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν := by
  have he := cauchy_exterior_eq hk hQ hm
    (ht.of_isClosed_subset μ.isClosed_support hμ)
    (ht.of_isClosed_subset ν.isClosed_support hν) eμ eν
  filter_upwards [show Tᶜ ∈ ae volume by rw [mem_ae_iff, compl_compl]; exact hz] with z hz'
  exact cauchy_eq_of_germ ht hc hμ hν he z hz'

end HeunSpectralTrees.Periods


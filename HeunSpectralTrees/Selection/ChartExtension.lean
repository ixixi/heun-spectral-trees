module

public import HeunSpectralTrees.Selection.ChartChord
public import HeunSpectralTrees.Selection.ChartRegular

/-!
# Continuous extension through the cone points and the global length bound
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {μ : ProbabilityMeasure ℂ}

/-- Extend from ordinary points by the punctured limit. -/
def auxiliaryPotential (μ : ProbabilityMeasure ℂ) (z : ℂ) : ℝ :=
  limUnder (𝓝[≠] z) (regularValue μ)

theorem auxiliaryPotential_eq (h : ContinuousAt (regularValue μ) z) :
    auxiliaryPotential μ z = regularValue μ z :=
  (h.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem auxiliaryPotential_off_support (hs : IsCompact (μ : Measure ℂ).support)
    (hz : z ∉ (μ : Measure ℂ).support) : auxiliaryPotential μ z = logKernel μ z := by
  have he : logKernel μ =ᶠ[𝓝 z] regularValue μ := by
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact (regularValue_off_support hs hy).symm
  exact (auxiliaryPotential_eq ((analyticAt_logKernel hs hz).continuousAt.congr he)).trans
    (regularValue_off_support hs hz)

theorem continuous_auxiliaryPotential (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    Continuous (auxiliaryPotential μ) := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  let T := insert t (Q.roots.toFinset : Set ℂ)
  have hT : T.Finite := Q.roots.toFinset.finite_toSet.insert t
  refine continuous_iff_continuousAt.mpr fun z ↦ continuousAt_iff_punctured_nhds.mpr ?_
  have hl : ∀ᶠ u in 𝓝[≠] z, ContinuousAt (regularValue μ) u ∧
      ∀ᶠ v in 𝓝 u, dist (regularValue μ u) (regularValue μ v) ≤ distanceTo k Q t u {v} := by
    filter_upwards [hT.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)] with u hu
    have ht : u ≠ t := fun h ↦ hu (Or.inl h)
    have hq : Q.eval u ≠ 0 := fun h ↦ hu (Or.inr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ).mpr h)))
    obtain ⟨hc,h⟩ := auxiliary_regular hk hd hm ht hq hs he
    have hmap : Tendsto (fun w ↦ (u,w)) (𝓝 u) (𝓝 (u,u)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ⟨hc,hmap.eventually h⟩
  refine (holder_at_mark hk hQ (hm z) hl).congr' ?_
  filter_upwards [hl] with u hu
  exact (auxiliaryPotential_eq hu.1).symm

theorem auxiliaryPotential_dist (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (x y : ℂ) :
    dist (auxiliaryPotential μ x) (auxiliaryPotential μ y) ≤ distanceTo k Q t x {y} := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  have hT := Q.roots.toFinset.finite_toSet.insert t
  have hc := continuous_auxiliaryPotential hk hd hm hs he
  apply le_csInf (pathCosts_nonempty hk hd hm t x y)
  rintro _ ⟨L,v,hL,hv,hend,hf,rfl⟩
  have hfin : position x v L = y := mem_singleton_iff.mp hend
  rw [← hfin]
  apply path_bound_except hL hv hf (fun _ _ ↦ hc.continuousAt) hT
  intro s _ hne
  let z := position x v s
  have ht : z ≠ t := fun h ↦ hne (Or.inl h)
  have hq : Q.eval z ≠ 0 := fun h ↦ hne (Or.inr (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hQ).mpr h)))
  obtain ⟨h₁,h₂⟩ := auxiliary_regular hk hd hm ht hq hs he
  have hmap : Tendsto (fun w ↦ (z,w)) (𝓝 z) (𝓝 (z,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hmap.eventually h₂,continuousAt_id.eventually_ne ht,
    Q.continuous.continuousAt.eventually_ne hq] with w hw hw' hw''
  change w ≠ t at hw'
  rw [auxiliaryPotential_eq h₁,auxiliaryPotential_eq
    (auxiliary_regular hk hd hm hw' hw'' hs he).1]
  exact hw

end HeunSpectralTrees.Selection

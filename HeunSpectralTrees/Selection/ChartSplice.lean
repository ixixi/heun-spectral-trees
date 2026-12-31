module

public import HeunSpectralTrees.Selection.ChartRay

/-!
# Extend a prescribed calibrated endpoint to a ray
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {μ : ProbabilityMeasure ℂ} {r : ℝ}

theorem auxiliary_ray_through (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (hr : 0 ≤ r) (hx : distanceTo k Q t t {x} = r)
    (hx' : auxiliaryPotential μ x = auxiliaryPotential μ t+r) :
    ∃ γ : ℝ → ℂ, γ r = x ∧ (∀ s ≤ 0, γ s = t) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → distanceTo k Q t (γ u) {γ v} = v-u) ∧
      ∀ s : ℝ, r ≤ s → auxiliaryPotential μ (γ s) = auxiliaryPotential μ t+s := by
  obtain ⟨p,_,h₀,h₁,hp⟩ := geodesic_between hk hd hQ hm t t x hx.symm hr
  obtain ⟨q,hq₀,hq,hq'⟩ := auxiliary_ray hk hd hQ hm hs he x
  let γ := fun s : ℝ ↦ if s ≤ r then p (projIcc 0 r hr s) else q (s-r)
  have hstart (s : ℝ) (hs : s ≤ 0) : γ s = t := by
    unfold γ
    rw [ite_eq_left (hs.trans hr),projIcc_of_le_left hr hs]
    exact h₀
  have hinit (s : ℝ) (hs : s ∈ Icc 0 r) : γ s = p ⟨s,hs⟩ := by
    simp only [γ,ite_eq_left hs.2,projIcc_of_mem hr hs]
  have htail (s : ℝ) (hs : r ≤ s) : γ s = q (s-r) := by
    rcases hs.eq_or_lt with h|h
    · subst s
      rw [hinit r (right_mem_Icc.mpr hr),h₁,sub_self,hq₀ 0 le_rfl]
    · exact ite_eq_right h.not_ge
  have hcal (s : ℝ) (hs : r ≤ s) : auxiliaryPotential μ (γ s) = auxiliaryPotential μ t+s := by
    rw [htail s hs,hq' _ (sub_nonneg.mpr hs),hx']
    ring
  refine ⟨γ,(hinit r (right_mem_Icc.mpr hr)).trans h₁,hstart,?_,hcal⟩
  intro u v hu huv
  by_cases hvr : v ≤ r
  · rw [hinit u ⟨hu,huv.trans hvr⟩,hinit v ⟨hu.trans huv,hvr⟩,hp]
    exact abs_of_nonneg (sub_nonneg.mpr huv)
  have hrv := le_of_not_ge hvr
  by_cases hru : r ≤ u
  · rw [htail u hru,htail v hrv,hq _ _ (sub_nonneg.mpr hru) (sub_le_sub_right huv r)]
    ring
  have hur := le_of_not_ge hru
  have htx : distanceTo k Q t t {γ u} = u := by
    have h := hp ⟨0,le_rfl,hr⟩ ⟨u,hu,hur⟩
    rw [h₀,← hinit u ⟨hu,hur⟩,sub_zero,abs_of_nonneg hu] at h
    exact h
  have hux : distanceTo k Q t (γ u) {x} = r-u := by
    have h := hp ⟨u,hu,hur⟩ ⟨r,hr,le_rfl⟩
    rw [h₁,← hinit u ⟨hu,hur⟩,abs_of_nonneg (sub_nonneg.mpr hur)] at h
    exact h
  have hxv : distanceTo k Q t x {γ v} = v-r := by
    have h := hq 0 (v-r) le_rfl (sub_nonneg.mpr hrv)
    rwa [hq₀ 0 le_rfl,← htail v hrv,sub_zero] at h
  have htv := auxiliaryPotential_diff hk hd hm hs he t (γ v)
  rw [hcal v hrv] at htv
  linarith [distanceTo_triangle hk hd hm t t (γ u) (γ v),
    distanceTo_triangle hk hd hm t (γ u) x (γ v)]

end HeunSpectralTrees.Selection

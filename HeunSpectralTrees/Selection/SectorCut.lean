module

public import HeunSpectralTrees.Selection.SectorAngle

/-!
# Polar description of the relative angular displacements
-/

@[expose] public section

open Polynomial Filter Topology Set Bornology
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z w : ℂ} {ι : Type*} {Γ : ι → ℝ → ℂ}
    {U : ℂ → ℂ} {R : ℝ}

theorem end_radial_limit (hu : Tendsto (fun z ↦ U z / z) (cobounded ℂ) (𝓝 1))
    (hz : z ≠ 0) :
    Tendsto (fun r ↦ U ((Real.exp r:ℂ)*z) / (Real.exp r:ℂ)) atTop (𝓝 z) := by
  have ht : Tendsto (fun r ↦ (Real.exp r:ℂ)*z) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.mpr hz)
  have h := (hu.comp ht).mul_const z
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [Function.comp_apply,← div_div,div_mul_cancel₀ _ hz]

theorem end_radial_component
    (hc : ∀ z, R < ‖z‖ → ContinuousAt U z)
    (he : ∀ z, R < ‖z‖ → (U z ∈ rayComplement Γ ↔ ∀ i,
      unitDirection z ≠ terminalDirection (Γ i)))
    (hz : R < ‖z‖) (hzw : U z ∈ connectedComponentIn (rayComplement Γ) w) :
    ∀ᶠ r in atTop, U ((Real.exp r:ℂ)*z) ∈ connectedComponentIn (rayComplement Γ) w := by
  let g := fun r ↦ (Real.exp r:ℂ)*z
  have hgc : Continuous g := by unfold g; fun_prop
  have hg (r) (hr : r ∈ Ici (0:ℝ)) : R < ‖g r‖ := by
    rw [show g r = (Real.exp r:ℂ)*z from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr hr))
  have hi : (U ∘ g) '' Ici 0 ⊆ rayComplement Γ := by
    rintro _ ⟨r,hr,rfl⟩
    rw [Function.comp_apply,(he _ (hg r hr)),show g r = (Real.exp r:ℂ)*z from rfl,
      direction_real_mul z (Real.exp_pos r)]
    exact (he z hz).mp (connectedComponentIn_subset _ _ hzw)
  have hcc := isPreconnected_Ici.image (U ∘ g)
    (fun r hr ↦ ((hc _ (hg r hr)).comp hgc.continuousAt).continuousWithinAt)
  rw [connectedComponentIn_eq hzw]
  have h₀ : U z ∈ (U ∘ g) '' Ici 0 := ⟨0,self_mem_Ici,by simp [g]⟩
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact hcc.subset_connectedComponentIn h₀ hi (mem_image_of_mem _ hr)

theorem end_cut (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hR : 0 < R)
    (hu : Tendsto (fun z ↦ U z / z) (cobounded ℂ) (𝓝 1))
    (hc : ∀ z, R < ‖z‖ → ContinuousAt U z)
    (he : ∀ z, R < ‖z‖ → (U z ∈ rayComplement Γ ↔ ∀ i,
      unitDirection z ≠ terminalDirection (Γ i)))
    (hw : w ∈ rayComplement Γ) (hz : R < ‖z‖)
    (hzw : U z ∈ connectedComponentIn (rayComplement Γ) w) (i j : ι) :
    turnValue (Γ i) w - turnValue (Γ j) w =
      cutAngle (terminalDirection (Γ i)) (unitDirection z) -
      cutAngle (terminalDirection (Γ j)) (unitDirection z) := by
  let f := fun r ↦ U ((Real.exp r:ℂ)*z)
  have hr := end_radial_component hc he hz hzw
  have hn := norm_pos_iff.mp (hR.trans hz)
  have ht (i : ι) := turnValue_tendsto (hγ i) hk hd hQ hm (f := f)
    (end_radial_limit hu hn) hn ((he z hz).mp (connectedComponentIn_subset _ _ hzw) i)
    (hr.mono fun _ h ↦ connectedComponentIn_subset _ _ h i)
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((ht i).sub (ht j))
    (hr.mono fun _ h ↦ (turnDifference_constant hγ hk hd hQ hm hw h i j).symm)

end HeunSpectralTrees.Selection

module

public import HeunSpectralTrees.Periods.TurnLimit
public import HeunSpectralTrees.Selection.SectorPair
public import HeunSpectralTrees.Main.FluxAngle
import Mathlib.Tactic.Linarith

/-! # The auxiliary mass of any sector equals its terminal angle in turns -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Metric Selection Planar
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

theorem sector_indicator (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hg : w ∉ range γ) (hf : w ∉ range δ) :
    (openSector γ δ).indicator (fun _ ↦ (1:ℝ)) w =
      rayGap δ γ - (turnValue δ w-turnValue γ w)/(2*π) := by
  classical
  obtain ⟨a,b,c,d,hA,hC,h⟩ := sector_pair hδ hγ hne.symm hk hd hQ hm ht
  have hgap := hA.order hC hδ hγ hk hd hQ hm h
  have hn := (hγ.terminal_directions hk hd hQ hm).1
  have hp := (hδ.terminal_directions hk hd hQ hm).1
  have hh : gapAngle (terminalDirection γ) (terminalDirection δ) = b-d := by
    apply phase_inj_of_Ioo (gapAngle_bounds hn hp
      (fun e ↦ hne (hγ.eq_of_terminal hδ hk hd hQ hm e))) hgap
    rw [gapAngle_phase hn hp,phase_sub,hA.terminal hδ hk hd hQ hm,hC.terminal hγ hk hd hQ hm]
  let Γ := fun i : Bool ↦ if i then γ else δ
  have hΓ : ∀ i, IsShortestRay k Q t (Γ i) := by
    rintro (_|_)
    · exact hδ
    · exact hγ
  have hinj : Function.Injective Γ := by
    rintro (_|_) (_|_) h' <;> first | rfl | exact (hne h').elim | exact (hne h'.symm).elim
  have hw : w ∈ rayComplement Γ := by
    rintro (_|_)
    · exact hf
    · exact hg
  have hu : turnValue δ w - turnValue γ w = b-d ∨ turnValue δ w - turnValue γ w = b-d-2*π :=
    turnDifference_cases hΓ hinj hk hd hQ hm hw (i := false) (j := true) hA hC h
  rw [rayGap,hh]
  rcases hu with hu|hu
  · have hn' : w ∉ openSector γ δ := fun hw' ↦ by linarith [hw'.2.2,hgap.1]
    rw [indicator_of_notMem hn',hu,sub_self]
  · have hn' : w ∈ openSector γ δ := ⟨hg,hf,by linarith [hgap.2]⟩
    rw [indicator_of_mem hn',hu,← sub_div,sub_sub_cancel,div_self Real.two_pi_pos.ne']

theorem auxiliary_sector_mass (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    (μ : Measure ℂ).real (openSector γ δ) = rayGap δ γ := by
  have h₁ := turnValue_mean hγ hk hd hQ hm hs he
  have h₂ := turnValue_mean hδ hk hd hQ hm hs he
  have hh : (openSector γ δ).indicator (fun _ ↦ (1:ℝ)) =ᵐ[(μ : Measure ℂ)]
      (fun w ↦ rayGap δ γ - (turnValue δ w-turnValue γ w)/(2*π)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (auxiliary_ray_null hγ hk hd hQ hm hs he),
      measure_eq_zero_iff_ae_notMem.mp (auxiliary_ray_null hδ hk hd hQ hm hs he)] with w hg hf
    exact sector_indicator hγ hδ hne hk hd hQ hm ht hg hf
  have hid : Integrable (fun w ↦ (turnValue δ w - turnValue γ w)/(2*π)) (μ : Measure ℂ) :=
    (h₂.1.sub h₁.1).div_const _
  have hi := integral_congr_ae hh
  rw [integral_indicator (isOpen_openSector hγ hδ hk hd hQ hm).measurableSet,
    setIntegral_const,smul_eq_mul,mul_one,
    integral_sub (integrable_const _) hid,
    integral_div,integral_sub h₂.1 h₁.1,h₂.2,h₁.2,sub_zero,zero_div,sub_zero] at hi
  simpa using hi

end HeunSpectralTrees.Periods

module

public import HeunSpectralTrees.Geometry.LiftList
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivative jump at a simple leading root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open scoped Real
variable {φ : ℝ} {B' : ℂ → ℂ}

open Planar Selection
open scoped Real
variable {f g : ℂ → ℂ}

theorem towardAngle_eventually {p : ℂ → Prop} (h : ∀ᶠ b in towardAngle θ, p b) :
    ∀ᶠ b in towardAngle θ, ∀ᶠ z in 𝓝 b, p z := by
  obtain ⟨r,hr,hr'⟩ := sector_extract h
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr Real.pi_pos)
  have hn := (tendsto_nhds_of_tendsto_nhdsWithin (towardAngle_iff.mp
    (tendsto_id : Tendsto id (towardAngle θ) _)).1).norm
  rw [norm_zero] at hn
  filter_upwards [tipSector_mem θ ha,hn.eventually_lt_const hr] with b hb hb'
  filter_upwards [(tipSector_open θ (lt_min_iff.mp ha').2).mem_nhds hb,
    (continuous_norm.continuousAt (x := b)).eventually_lt_const hb'] with z hz hz'
  obtain ⟨hn',τ,hτ,he⟩ := hz
  rw [he]
  exact hr' _ ⟨norm_pos_iff.mpr hn',hz'⟩ τ
    (abs_le.mp ((abs_lt.mpr hτ).trans (lt_min_iff.mp ha').1).le)

theorem RootInput.actual_jump (H : RootInput k m Q P ξ) (hk : 1 < k)
    (h : ∀ᶠ z in 𝓝 b, TipPairAt k Q ξ f g z)
    (hγ : IsShortestRay k Q (ξ+b) γ) (hδ : IsShortestRay k Q (ξ+b) δ) (hne : γ ≠ δ) :
    ‖(rayMoment γ (ξ+b) - rayMoment δ (ξ+b))/(k:ℂ)‖ = ‖deriv f b - deriv g b‖ := by
  have h₀ := h.self_of_nhds
  obtain ⟨σ,τ,hσ,hτ,hn,h₁,h₂,he⟩ := H.tied_pair h₀ ⟨γ,δ,hγ,hδ,hne⟩
  have hd₁ := H.moment_of_winner hk hn hσ hτ he h₂ h₀.regular h₀.analytic_first h₀.analytic_second
    (h.mono fun _ hx => hx.winners)
  have hd₂ := H.moment_of_winner hk hn.symm hτ hσ (fun η hη => (he η hη).symm) h₁ h₀.regular
    h₀.analytic_second h₀.analytic_first (h.mono fun _ hx => hx.swap)
  rw [hd₁,hd₂,div_eq_inv_mul,mul_sub]
  rcases he γ hγ with hγ'|hγ' <;> rcases he δ hδ with hδ'|hδ'
  · exact (hne (hγ'.trans hδ'.symm)).elim
  · rw [hγ',hδ']
  · rw [hγ',hδ',norm_sub_rev]
  · exact (hne (hγ'.trans hδ'.symm)).elim


theorem RootExpansion.antipodal_jump
    (hx : RootExpansion k 1 P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hk : 0 < k) (hp : P.eval ξ ≠ 0) (θ : ℝ) :
    let f := rootBranch k 1 P ξ θ π A D C
    let g := rootBranch k 1 P ξ θ (-π) A D C
    Tendsto (fun b => ‖deriv f b-deriv g b‖/(2*π))
      (towardAngle (θ-π)) (𝓝 ((‖P.eval ξ‖ ^ (1/(k:ℝ)))⁻¹ / k)) := by
  obtain ⟨hb,hv⟩ := towardAngle_iff.mp (tendsto_id : Tendsto id (towardAngle (θ-π)) _)
  have hw : Tendsto unitDirection (towardAngle (θ-π)) (𝓝 (phase (θ-(-π)))) := by
    rw [phase_sub,phase_neg_pi,← phase_pi,← phase_sub]
    exact hv
  have hh := root_exponent_simple k
  have h₁ := (hx.log_deviation hA hk hp hh hb hv).2
  have h₂ := (hx.log_deviation hA hk hp hh hb hw).2
  let d := branchScale k 1 P ξ θ
  have he : Tendsto (fun b => deriv (rootBranch k 1 P ξ θ π A D C) b -
      deriv (rootBranch k 1 P ξ θ (-π) A D C) b) (towardAngle (θ-π))
      (𝓝 (angularRate * d / k)) := by
    have h := h₁.sub h₂
    have hc := hx.defect.logarithmic hh
    rw [collisionUnit_zero k hp] at hc
    simp only [id_eq,sub_sub_sub_cancel_right,hc] at h
    convert! h using 2
    unfold d angularRate
    push_cast
    ring
  have h := he.norm.div_const (2*π)
  have hp' := Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) (1/(k:ℝ))
  have he' : ‖angularRate*d/k‖/(2*π) = (‖P.eval ξ‖ ^ (1/(k:ℝ)))⁻¹ / k := by
    unfold angularRate d
    rw [branchScale_one k 1 P ξ hh,norm_div,norm_mul,norm_mul,norm_div,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.two_pi_pos,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',phase_one,div_one,Complex.norm_natCast]
    have : 0 < (k:ℝ) := by positivity
    field_simp
  rwa [he'] at h

end HeunSpectralTrees.Geometry

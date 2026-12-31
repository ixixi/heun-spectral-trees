module

public import HeunSpectralTrees.Main.FluxAngle
import Mathlib.Tactic.Ring

/-! # The ordered analytic branches agree with the moving winners -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {t v : ℂ} {γ δ : ℝ → ℂ}

theorem OrientedPair.continued (h : OrientedPair k Q t v γ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ A B, TwoBranches k Q t γ δ A B ∧
      ∀ᶠ w in 𝓝 t, ∀ α β v', OrientedPair k Q w v' α β →
      0 < ((deriv A w - deriv B w)*v').im →
      exp (-A w) = terminalCoefficient α ∧ exp (-B w) = terminalCoefficient β := by
  obtain ⟨F,hF⟩ := exists_sideField hk hd hQ hm h.regular
  let i := leftIndex h
  let j := rightIndex h
  refine ⟨-F i,-F j,h.branches hk hd hQ hm hF,?_⟩
  filter_upwards [h.winners hk hd hQ hm hF,hF.realize,hF.moving] with w hw hr hm' α β u hp hu
  obtain ⟨hi,hj⟩ := hw.mp ⟨α,β,hp.left,hp.right,hp.ne⟩
  obtain ⟨γ',hγ,he⟩ := hr _ hi
  obtain ⟨δ',hδ,he'⟩ := hr _ hj
  rw [(hm' _ _ hγ he).neg.deriv,(hm' _ _ hδ he').neg.deriv,
    show (-((k:ℂ)⁻¹*rayMoment γ' w) - -((k:ℂ)⁻¹*rayMoment δ' w))*u =
      -((rayMoment γ' w-rayMoment δ' w)/(k:ℂ)*u) by rw [div_eq_mul_inv]; ring,neg_im] at hu
  obtain ⟨rfl,rfl⟩ := hp.unique hγ hδ (neg_pos.mp hu)
  simp only [Pi.neg_apply,neg_neg]
  exact ⟨he,he'⟩

theorem gap_change {A B : ℂ → ℂ} {w : ℂ} {α β : ℝ → ℂ}
    (h : OrientedPair k Q t v γ δ) {v' : ℂ} (h' : OrientedPair k Q w v' α β)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (ha : exp (-A t) = terminalCoefficient γ) (hb : exp (-B t) = terminalCoefficient δ)
    (ha' : exp (-A w) = terminalCoefficient α) (hb' : exp (-B w) = terminalCoefficient β)
    (hu : rayGap γ δ - (actionChart A B t w).im / (2*π) ∈ Ioo (0:ℝ) 1) :
    rayGap α β = rayGap γ δ - (actionChart A B t w).im / (2*π) := by
  obtain ⟨_,h₁⟩ := h.gap hk hd hQ hm
  obtain ⟨hx,h₂⟩ := h'.gap hk hd hQ hm
  apply gap_eq hx hu
  rw [h₂,mul_sub,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),phase_sub,h₁]
  unfold terminalDirection
  rw [← ha,← hb,← ha',← hb',quotient_phase,quotient_phase,← phase_sub]
  congr 1
  simp only [actionChart,sub_im,neg_im]
  ring

end HeunSpectralTrees.Planar

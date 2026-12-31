module

public import HeunSpectralTrees.Geometry.TipSector
public import HeunSpectralTrees.Geometry.RadialGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A unique point of equality on each sufficiently small circle -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

variable {θ ε R x : ℝ} {F G₀ : ℂ}

structure TipWindow (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (θ ε R : ℝ) (f g : ℂ → ℂ) : Prop where
  width : 0 < ε
  narrow : ε < π
  radius : 0 < R
  holds : ∀ b ∈ tipSector θ ε, ‖b‖ < R → TipPairAt k Q ξ f g b
  hits : ∀ x ∈ Ioo (0:ℝ) R, ∃ b ∈ tipSector θ ε, ‖b‖ = x ∧ IsTie k Q (ξ+b)

theorem RootInput.window (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) (h : ∀ᶠ b in towardAngle (tipMiddle α i), TipPairAt k Q ξ f g b) :
    ∃ ε R, TipWindow k Q ξ (tipMiddle α i) ε R f g := by
  obtain ⟨r,hr,hh⟩ := sector_extract h
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hr Real.pi_pos)
  rw [lt_min_iff] at he'
  obtain ⟨R,hR,hR'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((H.tie_exists ho i he).and (Ioo_mem_nhdsGT hr))
  refine ⟨e,R,he,he'.2,hR,?_,?_⟩
  · rintro b ⟨hb,τ,hτ,heq⟩ hx
    have hr' := (hR' (show ‖b‖ ∈ Ioo 0 R from ⟨norm_pos_iff.mpr hb,hx⟩)).2
    rw [heq]
    exact hh _ hr' τ ⟨by linarith [hτ.1,he'.1],by linarith [hτ.2,he'.1]⟩
  · intro x hx
    obtain ⟨τ,hτ,ht⟩ := (hR' hx).1
    exact ⟨_,polar_in_tipSector _ hx.1 hτ,norm_polar hx.1 _,ht⟩

theorem TipWindow.near (h : TipWindow k Q ξ θ ε R f g)
    (hb : b ∈ tipSector θ ε) (hx : ‖b‖ < R) :
    ∀ᶠ z in 𝓝 b, TipPairAt k Q ξ f g z := by
  filter_upwards [(tipSector_open θ h.narrow).mem_nhds hb,continuous_norm.continuousAt
    |>.eventually_lt_const hx] with z hz hz'
  exact h.holds z hz hz'

theorem TipWindow.unique (h : TipWindow k Q ξ θ ε R f g)
    (hx : x ∈ Ioo 0 R) (hb : b ∈ tipSector θ ε) (hb' : ‖b‖ = x)
    (he : (f b-g b).re = 0) (hv : v ∈ tipSector θ ε) (hv' : ‖v‖ = x)
    (he' : (f v-g v).re = 0) : b = v := by
  have hm : StrictMonoOn (tipLevel f g x θ) (Ioo (-ε) ε) := by
    apply angular_mono (k := k) (Q := Q) (ξ := ξ)
    intro τ hτ
    apply h.holds _ (polar_in_tipSector _ hx.1 hτ)
    rw [norm_polar hx.1]; exact hx.2
  obtain ⟨_,τ,hτ,h₁⟩ := hb
  obtain ⟨_,σ,hσ,h₂⟩ := hv
  rw [hb'] at h₁
  rw [hv'] at h₂
  rw [h₁] at he
  rw [h₂] at he'
  have h₃ : τ = σ := hm.injOn hτ hσ (he.trans he'.symm)
  rw [h₁,h₂,h₃]

end HeunSpectralTrees.Geometry

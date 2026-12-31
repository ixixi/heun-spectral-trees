module

public import HeunSpectralTrees.Geometry.TipTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The initial direction and local coverage of the radial graph -/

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

variable {z : ℝ → ℂ}

theorem TipTrace.hit (h : TipTrace k Q ξ θ ε R f g z) (H : RootInput k m Q P ξ)
    (hb : b ∈ tipSector θ ε) (hx : ‖b‖ < R) (ht : IsTie k Q (ξ+b)) :
    z ‖b‖ = b :=
  h.identify H ⟨norm_pos_iff.mpr hb.1,hx⟩ hb rfl (H.tied_equal (h.holds _ hb hx) ht)

theorem TipTrace.cover (h : TipTrace k Q ξ θ ε R f g z) (H : RootInput k m Q P ξ) :
    ∀ᶠ b in towardAngle θ, IsTie k Q (ξ+b) → z ‖b‖ = b := by
  have ht : Tendsto (fun b : ℂ => ‖b‖) (towardAngle θ) (𝓝 0) := by
    have hh := (tendsto_nhds_of_tendsto_nhdsWithin (towardAngle_iff.mp
      (tendsto_id : Tendsto id (towardAngle θ) _)).1).norm
    rwa [norm_zero] at hh
  filter_upwards [tipSector_mem θ h.width,ht.eventually_lt_const h.radius] with b hb hr
  exact h.hit H hb hr

theorem TipTrace.direction (ho : TipOrder k Q ξ d Γ α β) (i : Fin d)
    (h : TipTrace k Q ξ (tipMiddle α i) ε R f g z) (H : RootInput k m Q P ξ) :
    Tendsto z (𝓝[>] 0) (towardAngle (tipMiddle α i)) := by
  intro U hu
  change ∀ᶠ x in 𝓝[>] 0, z x ∈ U
  obtain ⟨r,hr,hr'⟩ := sector_extract
    (show ∀ᶠ b in towardAngle (tipMiddle α i), b ∈ U from hu)
  have ha := lt_min hr h.width
  filter_upwards [H.tie_exists ho i ha,Ioo_mem_nhdsGT (lt_min hr h.radius)] with x hx hx'
  obtain ⟨τ,hτ,ht⟩ := hx
  have hτ' := lt_min_iff.mp ((abs_lt.mpr hτ))
  have hs := polar_in_tipSector (tipMiddle α i) hx'.1 (abs_lt.mp hτ'.2)
  have he := h.hit H hs (by rw [norm_polar hx'.1]; exact (lt_min_iff.mp hx'.2).2) ht
  rw [norm_polar hx'.1] at he
  exact show z x ∈ U from he.symm ▸ hr' x ⟨hx'.1,(lt_min_iff.mp hx'.2).1⟩
    τ (Ioo_subset_Icc_self (abs_lt.mp hτ'.1))

theorem TipTrace.continuous (h : TipTrace k Q ξ θ ε R f g z) (H : RootInput k m Q P ξ) :
    ContinuousOn z (Ico 0 R) := by
  intro x hx
  rcases hx.1.eq_or_lt with h₀|h₀
  · subst x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh : Tendsto id (𝓝[Ico (0:ℝ) R] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [h.start,dist_zero_right,id_eq]
    rcases hy.1.eq_or_lt with rfl|ht
    · rw [h.start,norm_zero]
    · exact (h.points y ⟨ht,hy.2⟩).2.1.symm
  exact (h.analytic H ⟨h₀,hx.2⟩).1.continuousAt.continuousWithinAt

theorem TipTrace.injective (h : TipTrace k Q ξ θ ε R f g z) :
    InjOn z (Ico 0 R) := by
  have he (x) (hx : x ∈ Ico 0 R) : ‖z x‖ = x := by
    rcases hx.1.eq_or_lt with h₀|h₀
    · rw [← h₀,h.start,norm_zero]
    exact (h.points x ⟨h₀,hx.2⟩).2.1
  intro x hx y hy hxy
  rw [← he x hx,← he y hy,hxy]

end HeunSpectralTrees.Geometry

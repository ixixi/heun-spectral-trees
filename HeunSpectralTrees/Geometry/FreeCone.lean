module

public import HeunSpectralTrees.Geometry.ConeModel
public import HeunSpectralTrees.Geometry.HalfPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial segments with arbitrary constant phase -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {s τ : ℝ} {u : ℝ → ℂ} {c : ℂ}

theorem model_free_power (hk : 0 < k) (hτ : 0 < τ) (hc : c ≠ 0)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s ∈ Ioo 0 τ, DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ (deriv u) s)
    (h : ∀ s ∈ Ioo 0 τ, (coneExponent k:ℂ)^k * u s * deriv u s ^ k = c)
    (hs : s ∈ Ioo 0 τ) : u s ^ (k+1) = c * (s:ℂ) ^ k := by
  obtain ⟨η,hη⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos k)
  have hn : η ≠ 0 := by
    intro he
    rw [he,zero_pow (Nat.succ_ne_zero _)] at hη
    exact hc hη.symm
  let f := fun r => u r / η
  have he : deriv f = fun r => deriv u r / η := by
    funext r
    rw [show f = (fun x => u x / η) from rfl,deriv_div_const]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by simpa only [zero_div] using hu.div_const η
  have h₁ : f s ^ (k+1) = (s:ℂ)^k := by
    apply model_power hk hτ ht _ _ hs
    · intro r hr
      rw [he]
      exact ⟨(hd r hr).1.div_const η,(hd r hr).2.div_const η⟩
    · intro r hr
      rw [he]
      change (coneExponent k:ℂ)^k * (u r/η) * (deriv u r/η)^k = 1
      rw [div_pow,← mul_div_assoc _ (u r) η,div_mul_div_comm,← pow_succ',hη,h r hr,div_self hc]
  unfold f at h₁
  rw [div_pow,hη,div_eq_iff hc,mul_comm] at h₁
  exact h₁

theorem model_direction {u : ℝ → ℂ} (hu : ContinuousOn u (Ioo 0 τ))
    (h : ∀ s ∈ Ioo 0 τ, u s ^ (k+1) = c * (s:ℂ)^k) {r : ℝ}
    (hr : r ∈ Ioo 0 τ) (hs : s ∈ Ioo 0 τ) :
    unitDirection (u r) = unitDirection (u s) := by
  let f := fun t => u t / (departureScale k t:ℂ)
  have hc : Continuous (departureScale k) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  have hf : ContinuousOn f (Ioo 0 τ) := hu.div
    (Complex.continuous_ofReal.comp hc).continuousOn fun _ ht =>
      Complex.ofReal_ne_zero.mpr (departureScale_pos k ht.1).ne'
  have hfin : (f '' Ioo 0 τ).Finite := by
    apply (nthRootsFinset (k+1) c).finite_toSet.subset
    rintro _ ⟨x,hx,rfl⟩
    apply (mem_nthRootsFinset (Nat.succ_pos k) _).mpr
    rw [show f x = u x / (departureScale k x:ℂ) from rfl,div_pow,departureScale_pow k hx.1,h x hx,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne'))]
  have hsub : (f '' Ioo 0 τ).Subsingleton := Set.not_nontrivial_iff.mp fun hntr =>
    (isPreconnected_Ioo.image f hf).infinite_of_nontrivial hntr hfin
  rw [← unitDirection_div (u r) (departureScale_pos k hr.1),
      ← unitDirection_div (u s) (departureScale_pos k hs.1)]
  exact congrArg unitDirection (hsub (mem_image_of_mem f hr) (mem_image_of_mem f hs))

end HeunSpectralTrees.Geometry

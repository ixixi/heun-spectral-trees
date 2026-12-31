module

public import HeunSpectralTrees.Periods.Reflection

/-! # The reflected curve is a shortest ray with the original clock -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {ζ t : ℂ} {Q : ℂ[X]}

theorem reflect_costs (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) (z : ℂ) {S T : Set ℂ}
    (h : MapsTo (reflectArm ζ) S T) :
    pathCosts k Q t z S ⊆ pathCosts k Q t (reflectArm ζ z) T := by
  rintro r ⟨L,v,hL,hv,hm,hf,hr⟩
  have hv' : IntervalIntegrable (fun x => conj (v x)) volume 0 L := by
    rw [intervalIntegrable_iff] at hv ⊢
    exact RCLike.conjLIE.integrable_comp_iff.mpr hv
  have he (x : ℝ) :
      reflectArm ζ z + (∫ u in (0:ℝ)..x, reflectArm ζ (v u)) =
      reflectArm ζ (z + ∫ u in (0:ℝ)..x, v u) := by
    simp only [reflectArm,intervalIntegral.integral_const_mul,
      intervalIntegral.intervalIntegral_conj,map_add,mul_add]
  refine ⟨L,fun x => reflectArm ζ (v x),hL,hv'.const_mul _,?_,?_,?_⟩
  · rw [he]
    exact h hm
  · simp only [he,reflect_density hQ hp hζ ht,reflect_norm hζ]
    exact hf
  · simp only [he,reflect_density hQ hp hζ ht,reflect_norm hζ]
    exact hr

theorem reflect_distance (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) (z : ℂ) {S T : Set ℂ}
    (h : MapsTo (reflectArm ζ) S T) (h' : MapsTo (reflectArm ζ) T S) :
    distanceTo k Q t (reflectArm ζ z) T = distanceTo k Q t z S := by
  apply congrArg sInf
  have he := reflect_costs hQ hp hζ ht (reflectArm ζ z) h'
  rw [reflect_twice hζ] at he
  exact he.antisymm (reflect_costs hQ hp hζ ht z h)

theorem reflect_level (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) (L : ℝ) :
    MapsTo (reflectArm ζ) (highLevel k Q t L) (highLevel k Q t L) := by
  intro z hz
  simpa only [highLevel,mem_ofPred_eq,reflect_norm hζ,reflect_height hQ hp hζ ht]
    using (show z ∈ highLevel k Q t L from hz)

theorem reflect_ray (hQ : Q = X^(k+1)-X) (hp : ζ^k = 1) (hζ : ‖ζ‖ = 1)
    (ht : reflectArm ζ t = t) {γ : ℝ → ℂ} (hγ : IsShortestRay k Q t γ) :
    IsShortestRay k Q t (reflectArm ζ ∘ γ) := by
  refine ⟨fun s hs => by rw [Function.comp_apply,hγ.1 s hs,ht],
    (continuous_reflectArm ζ).comp hγ.2.1,?_,?_⟩
  · intro r s hr hs
    simp only [Function.comp_apply]
    rw [← hγ.2.2.1 _ _ hr hs]
    apply reflect_distance hQ hp hζ ht
    · rintro z (rfl : z = γ s)
      exact rfl
    · rintro z (rfl : z = reflectArm ζ (γ s))
      exact reflect_twice hζ _
  · filter_upwards [hγ.2.2.2] with L hL
    exact reflect_level hQ hp hζ ht L hL

end HeunSpectralTrees.Periods

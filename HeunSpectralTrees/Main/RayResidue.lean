module

public import HeunSpectralTrees.Main.RayPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two cancellations at the cylindrical end -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

theorem constant_connection (hξ : Q.roots = ↑(List.ofFn ξ)) (hz : Q.eval z ≠ 0) (t : ℂ) :
    connection k Q t z = -rationalPart ξ t (fun _ => 1) z := by
  rw [connection_sum hξ t hz,rationalPart,← neg_div,neg_sub]

theorem linear_connection (hξ : Q.roots = ↑(List.ofFn ξ)) (hz : Q.eval z ≠ 0) (ht : z ≠ t)
    (hk : 0 < k) :
    z * connection k Q t z + 1 = -rationalPart ξ t id z := by
  have aux (w : ℂ) (hw : z ≠ w) : z * (1/(z-w)) = 1 + w/(z-w) := by
    have h := sub_ne_zero.mpr hw
    field_simp
    ring
  rw [connection_sum hξ t hz,rationalPart,← mul_div_assoc,mul_sub,Finset.mul_sum,
    aux t ht]
  simp_rw [fun i => aux (ξ i) (labelled_ne hξ hz i)]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp only [nsmul_eq_mul,mul_one,id_eq,Nat.cast_add,Nat.cast_one]
  have h : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp
  ring

theorem zeroth_residue (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) :
    (∑ i, rayField γ (ξ i)) = rayField γ t := by
  have h (s : ℝ) (hs : 0 < s) := reciprocal_velocity hk hd hQ hm hγ hs
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r => (deriv γ r)⁻¹)
      (-rationalPart ξ t (fun _ => 1) (γ s)) s := by
    rw [← constant_connection hξ (hγ.regular hk hd hm hs).2]
    exact h s hs
  obtain ⟨hi,he⟩ := pairing_on_ray hγ hk hd hQ hm hq hξ (fun _ => 1)
  have hf := ray_ftc d (reciprocal_start hγ hk hd hQ hm hq)
    (reciprocal_end hγ hk hd hQ hm) hi.neg
  rw [integral_neg,he,neg_neg] at hf
  simp only [pairing,one_mul] at hf
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hf).resolve_right (Nat.cast_ne_zero.mpr hk.ne'))

theorem first_residue (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) :
    (∑ i, ξ i * rayField γ (ξ i)) = (k:ℂ) + t * rayField γ t := by
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r => γ r * (deriv γ r)⁻¹)
      (-rationalPart ξ t id (γ s)) s := by
    obtain ⟨hu,hq'⟩ := hγ.regular hk hd hm hs
    rw [← linear_connection hξ hq' hu hk]
    have h := (hγ.differentiableAt hk hd hm hs).hasDerivAt.fun_mul
      (reciprocal_velocity hk hd hQ hm hγ hs)
    rw [mul_inv_cancel₀ (hγ.velocity_ne_zero hk hd hQ hm hs),add_comm] at h
    exact h
  obtain ⟨hi,he⟩ := pairing_on_ray hγ hk hd hQ hm hq hξ id
  obtain ⟨hb,hu,hv⟩ := hγ.terminal_limit hk hd hQ hm
  have h₀ := hγ.tendsto_start.mul (reciprocal_start hγ hk hd hQ hm hq)
  rw [mul_zero] at h₀
  have hend : Tendsto (fun r => γ r * (deriv γ r)⁻¹) atTop (𝓝 1) := by
    have h := hu.div hv hb
    rw [div_self hb] at h
    exact h.congr fun s => by
      change (γ s / (Real.exp s : ℂ)) / (deriv γ s / (Real.exp s : ℂ)) = _
      rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'),
        div_eq_mul_inv]
  have hf := ray_ftc_limit d h₀ hend hi.neg
  rw [integral_neg,he,neg_neg] at hf
  simp only [pairing,id_eq] at hf
  exact sub_eq_iff_eq_add.mp ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hk.ne')).mp hf)

end HeunSpectralTrees.Energy

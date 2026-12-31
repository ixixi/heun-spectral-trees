module
public import HeunSpectralTrees.LowContact.RegularDifferential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Logarithmic differentiation in a regular coordinate -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology

namespace Broken

variable {k : ℕ} {u : Fin (k+1) → ℂ} {a : Arc} {b : ℂ} {S : Set ℝ}

theorem acted_algebra {z y v w : ℂ} {P : ℂ → ℂ} (hk : k ≠ 0)
    (hz : z ≠ 0) (hy : y^k * P z = z)
    (he : (k*y^(k-1)*w)*P z+y^k*(deriv P z*v)=v) :
    k*(w*P z+y*(deriv P z*v)) = P 0*(v*y/z) + v*y*test k P z := by
  have h : k*z*(w*P z+y*(deriv P z*v)) =
      v*y*(P z+z*((k:ℂ)-1)*deriv P z) := by
    conv => lhs;lhs;rhs;rw [← hy]
    conv => rhs;rhs;rhs;lhs;lhs;rw [← hy]
    have he' : k*y^k*w*P z+y^k*y*(deriv P z*v)=v*y := by
      conv => lhs;lhs;lhs;lhs;rhs;rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk),pow_succ]
      linear_combination y*he
    linear_combination P z*he'
  rw [test,dslope_of_ne _ hz,slope_def_field,sub_zero]
  field_simp
  linear_combination h

theorem Track.acted_deriv (hk : k ≠ 0) (h : Track k (ratio u) b S a)
    {t : ℝ} (ht : t ∈ core) (hm : t ∉ S) :
    HasDerivAt (fun t => (k:ℂ)*acted (poly Finset.univ u) a t)
      (poly Finset.univ u 0*(a.v t*a.y t/a.z t) +
        a.v t*a.y t * test k (poly Finset.univ u) (a.z t)) t := by
  let P := poly Finset.univ u
  have hn := h.nz t ht hm
  have hy := h.sheet t (Ioo_subset_Icc_self ht)
  obtain ⟨hz,hp⟩ := ratio_nonzero (x := u) (p := a.z t) (by rw [← hy];exact pow_ne_zero _ hn)
  have hd := h.deriv _ ht hm
  have hd' : HasDerivAt (fun r => P (a.z r)) (_root_.deriv P (a.z t)*a.v t) t :=
    (poly_entire u (a.z t)).hasDerivAt.comp t hd
  have he : (fun r => a.y r ^ k) =ᶠ[𝓝 t] (fun r => a.z r/P (a.z r)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hi => h.sheet _ (Ioo_subset_Icc_self hi)
  have hl := (diff_power hk (h.lift _ ht hn) hn
    ((hd.differentiableAt.div hd'.differentiableAt hp).congr_of_eventuallyEq he)).hasDerivAt
  have hw : (fun r => a.y r ^ k*P (a.z r)) =ᶠ[𝓝 t] a.z := by
    filter_upwards [he,hd'.continuousAt.eventually_ne hp] with r hr hr'
    rw [hr,div_mul_cancel₀ _ hr']
  have h₁ := ((hl.pow k).mul hd').unique (hd.congr_of_eventuallyEq hw)
  rw [← acted_algebra hk hz hw.eq_of_nhds h₁]
  exact (hl.mul hd').const_mul _

end Broken

end HeunSpectralTrees.LowContact.Motion

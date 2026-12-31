module

public import HeunSpectralTrees.Main.RayParallel
public import HeunSpectralTrees.Geometry.Phase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The derivative in a continuously rotating frame on a circle -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Geometry Polynomial Set Filter Topology Metric Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {a r : ℝ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ}

def turnPoint (t : ℂ) (r θ : ℝ) := t + (r:ℂ)*phase θ

theorem turn_radius (t : ℂ) (a : ℝ) (hr : 0 < r) : ‖turnPoint t r a-t‖ = r := by
  rw [turnPoint,add_sub_cancel_left,norm_mul,phase_one,mul_one,norm_real,Real.norm_eq_abs,
    abs_of_pos hr]

theorem angle_deriv (a : ℝ) : HasDerivAt phase (phase a * I) a := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 a := by simpa using (hasDerivAt_id' a).ofReal_comp
  have hh := (h.mul_const I).cexp
  rw [one_mul] at hh
  exact hh

theorem turn_deriv (t : ℂ) (r a : ℝ) :
    HasDerivAt (turnPoint t r) ((turnPoint t r a - t)*I) a := by
  rw [turnPoint,add_sub_cancel_left,mul_assoc]
  exact ((angle_deriv a).const_mul (r:ℂ)).const_add t

theorem frame_chain {v w x q p u : ℂ} (hk : 0 < k) (hx : x ≠ 0) (hq : q ≠ 0)
    (he : v^k * x = q) (ha : (k:ℂ)*v^(k-1)*w*x+v^k*u = p*u) :
    w = -((1/x-p/q)/(k:ℂ))*v*u := by
  have hkc : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h₁ : (k:ℂ)*q*w*x + q*v*u = p*u*x*v := by
    linear_combination x * v * ha - (v*u+(k:ℂ)*w*x)*he +
      (k:ℂ) * w * x^2 * (pow_sub_one_mul hk.ne' v).symm
  field_simp
  linear_combination h₁

theorem frame_deriv {Z V : ℝ → ℂ} (hk : 0 < k) (ht : Z a ≠ t) (hq : Q.eval (Z a) ≠ 0)
    (hz : DifferentiableAt ℝ Z a) (hv : DifferentiableAt ℝ V a)
    (he : ∀ᶠ u in 𝓝 a, V u ^ k * (Z u-t) = Q.eval (Z u)) :
    HasDerivAt V (-(connection k Q t (Z a))*V a*deriv Z a) a := by
  have heq : (fun u => V u ^ k * (Z u-t)) =ᶠ[𝓝 a] (fun u => Q.eval (Z u)) := he
  have h := ((hv.hasDerivAt.pow k).fun_mul (hz.hasDerivAt.sub_const t)).congr_of_eventuallyEq heq.symm
  have h' := ((Q.differentiable _).hasDerivAt.comp a hz.hasDerivAt)
  have ha := h.unique h'
  rw [Polynomial.deriv] at ha
  rw [← show deriv V a = -(connection k Q t (Z a))*V a*deriv Z a from
    frame_chain hk (sub_ne_zero.mpr ht) hq he.self_of_nhds ha]
  exact hv.hasDerivAt

theorem angular_field (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    {Z V : ℝ → ℂ} (ht : Z a ≠ t) (hz : Q.eval (Z a) ≠ 0)
    (ha : ∀ i, Z a ∉ range (Γ i))
    (hu : DifferentiableAt ℝ Z a) (hv : DifferentiableAt ℝ V a)
    (he : ∀ᶠ u in 𝓝 a, V u ^ k * (Z u-t) = Q.eval (Z u)) :
    let F := weightedField Γ c
    HasDerivAt (fun u => V u * F (Z u))
      (V a * rationalPart ξ t F (Z a) * deriv Z a) a := by
  intro F
  have h₁ := weighted_derivative hγ hk hd hQ hm hq hξ c hz ha
  have h₂ := frame_deriv hk ht hz hu hv he
  convert h₂.fun_mul (h₁.comp a hu.hasDerivAt) using 1
  all_goals first | rfl | (unfold F; simp only [Function.comp_apply]; ring)

theorem angular_bound {f g : ℝ → ℂ} {a b C : ℝ} {u v : ℂ} (hab : a < b)
    (h : ∀ θ ∈ Ioo a b, HasDerivAt f (g θ) θ)
    (hg : ∀ θ ∈ Ioo a b, ‖g θ‖ ≤ C)
    (hu : Tendsto (fun r => f (a+r)) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (fun r => f (b-r)) (𝓝[>] 0) (𝓝 v)) :
    ‖v-u‖ ≤ C * (b-a) := by
  have hs : Tendsto (fun r => b-r-(a+r)) (𝓝[>] (0:ℝ)) (𝓝 (b-a)) := by
    have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq,sub_zero,add_zero] using (hr.const_sub b).sub (hr.const_add a)
  have hv' := hs.norm.const_mul C
  rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)] at hv'
  refine le_of_tendsto_of_tendsto (hv.sub hu).norm hv' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with r hr
  have hr₁ : a+r ∈ Ioo a b := ⟨lt_add_of_pos_right _ hr.1,by linarith [hr.2]⟩
  have hr₂ : b-r ∈ Ioo a b := ⟨by linarith [hr.2],sub_lt_self _ hr.1⟩
  exact (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ hθ => (h θ hθ).hasDerivWithinAt) hg hr₁ hr₂

end HeunSpectralTrees.Energy

module

public import HeunSpectralTrees.Main.StartDerivative
public import HeunSpectralTrees.Geometry.Labelled
import Mathlib.Tactic.Positivity

/-! # Nullity of the exceptional starting points in the fixed metric -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Interval Topology NNReal

variable {k : ℕ} {P : ℂ[X]} {t : ℂ}

theorem unique_start_ae (hk : 0 < k) (P : ℂ[X]) :
    ∀ᵐ t : ℂ, (∀ᶠ z in 𝓝 t, RegularStart k P z) → ¬ IsTie k (moving P t) t := by
  let S := {t | ∀ᶠ z in 𝓝 t, RegularStart k P z}
  have h (t : ℂ) (ht : t ∈ S) : ∃ r > (0:ℝ), ∃ C : ℝ≥0,
      LipschitzOnWith C (startHeight k P) (ball t r) := by
    obtain ⟨r,hr,h⟩ := start_local_bound hk ht (lt_add_one (flatDensity k P t))
    exact ⟨r,hr,_,h⟩
  choose! r hr C hC using h
  obtain ⟨V,hV,hv,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := fun t => ball t (r t))
    fun t ht => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hr t ht))
  have hd : ∀ᵐ x : ℂ, ∀ i ∈ V, x ∈ ball i (r i) →
      DifferentiableWithinAt ℝ (startHeight k P) (ball i (r i)) x :=
    (ae_ball_iff hv).mpr fun i hi => (hC i (hV hi)).ae_differentiableWithinAt_of_mem
  filter_upwards [hd] with x hx ht
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hcov ht)
  exact unique_regular_ray hk ht ((hx i hi hx').differentiableAt (isOpen_ball.mem_nhds hx'))

def fixedPart (Y : Fin k → ℂ) : ℂ[X] := ∏ j, (X - C (Y j))

theorem fixedPart_eval (Y : Fin k → ℂ) (x : ℂ) :
    (fixedPart Y).eval x = ∏ j, (x-Y j) := by
  simp [fixedPart,eval_prod]

theorem moving_labels (ξ : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    moving (fixedPart (ξ ∘ i.succAbove)) (ξ i) = rootPolynomial ξ := by
  rw [rootPolynomial, Fin.prod_univ_succAbove _ i]
  rfl

theorem injective_multiplicity (hk : 1 < k) {ξ : Fin (k+1) → ℂ}
    (hin : Function.Injective ξ) (z : ℂ) : (rootPolynomial ξ).rootMultiplicity z < k := by
  rw [multiplicity_rootPolynomial]
  apply lt_of_le_of_lt _ hk
  exact Finset.card_le_one.mpr fun i hi j hj => hin
    ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

theorem regular_at_label (hk : 1 < k) {ξ : Fin (k+1) → ℂ}
    (hin : Function.Injective ξ) (i : Fin (k+1)) :
    RegularStart k (fixedPart (ξ ∘ i.succAbove)) (ξ i) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [moving_labels,natDegree_rootPolynomial]
  · rw [moving_labels]; exact monic_rootPolynomial ξ
  · rw [moving_labels]; exact injective_multiplicity hk hin
  · rw [fixedPart_eval]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      sub_ne_zero.mpr (hin.ne (i.succAbove_ne j).symm)

theorem regular_near_label (hk : 1 < k) {ξ : Fin (k+1) → ℂ}
    (hin : Function.Injective ξ) (i : Fin (k+1)) :
    ∀ᶠ z in 𝓝 (ξ i), RegularStart k (fixedPart (ξ ∘ i.succAbove)) z := by
  have hc : Continuous (fun z => Function.update ξ i z) :=
    continuous_pi fun j => by
      by_cases h : j = i
      · subst j; simp only [Function.update_self]; exact continuous_id
      · simp [h,continuous_const]
  have he := hc.tendsto (ξ i)
  rw [Function.update_eq_self] at he
  filter_upwards [he.eventually (eventually_refines_labels ξ)] with z hz
  have h := regular_at_label hk (ξ := Function.update ξ i z)
    (fun _ _ e => hin (hz _ _ e)) i
  rw [show Function.update ξ i z ∘ i.succAbove = ξ ∘ i.succAbove from
    funext fun j => Function.update_of_ne (i.succAbove_ne j) _ _,Function.update_self] at h
  exact h

end HeunSpectralTrees.Planar

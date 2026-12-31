module

public import HeunSpectralTrees.Geometry.Regions
public import HeunSpectralTrees.Geometry.DiskProfile
public import HeunSpectralTrees.Geometry.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global comparison with splitting roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {P Q : Polynomial ℂ} {ξ : Fin (k+1) → ℂ} {a t u z : ℂ}
variable {B : Option (Fin (k+1)) → Set ℂ} {e d A : ℝ}

theorem moving_coarse (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k) (a : ℂ) :
    ∀ᶠ p in 𝓝 (ξ,a), ∀ z w : ℂ, distanceTo k (rootPolynomial p.1) p.2 z {w} ≤
      1+2*distanceTo k (rootPolynomial ξ) a z {w} := by
  let M := (Fintype.card (Option (Fin (k+1))) : ℝ)
  let b := 1/(M+1)
  have hb : 0 < b := by unfold b M; positivity
  have he : (M+1)*b = 1 := mul_div_cancel₀ _ (by unfold M; positivity)
  obtain ⟨B,_,h⟩ := labelled_comparison hk hm a hb zero_lt_one le_rfl
  filter_upwards [h, (continuous_fst.tendsto (ξ,a)).eventually
    (eventually_multiplicity_lt hm)] with p hp hp' z w
  have hprof (x : ℂ) : let s := distanceTo k (rootPolynomial ξ) a z {x}
      (∃ i, x ∈ B i) ∨
      ∃ C : ℝ, 1 ≤ C ∧ (∀ᶠ y in 𝓝 x, density k (rootPolynomial p.1) p.2 y ≤
        C * density k (rootPolynomial ξ) a y) ∧
        ∀ᶠ r in 𝓝[>] s, 2*s + C*(r-s) ≤ 2*r := by
    intro s
    rcases hp.2.1 x with hx|hx
    · exact Or.inl hx
    refine Or.inr ⟨2,one_le_two,?_,Eventually.of_forall fun _ => by linarith⟩
    filter_upwards [hx] with y hy
    have hl : 1+1/(1+‖x-a‖) ≤ 2 := by
      linarith [div_le_self zero_le_one (show 1 ≤ 1+‖x-a‖ by simp)]
    exact hy.trans (mul_le_mul_of_nonneg_right hl (density_nonneg _ _ _ _))
  have hu := disk_profile hk (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) hm
    (natDegree_rootPolynomial p.1) hp' B hb hp.1 (F := fun s => 2*s)
    (by fun_prop) (by simp) (fun _ _ _ _ h => by dsimp; linarith) hprof w
  exact hu.trans (add_le_add (show M*b ≤ 1 by linarith) le_rfl)

theorem distanceAllowance_monotone (he : 0 < e) :
    MonotoneOn (distanceAllowance e) (Ici 0) := by
  intro r hr s hs hrs
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  unfold distanceAllowance
  rw [max_eq_right hr,max_eq_right hs]
  exact add_le_add (add_le_add le_rfl hrs) (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl hrs)) _) he.le)

theorem disk_additive (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hd' : P.natDegree = k+1) (hm' : ∀ z : ℂ, P.rootMultiplicity z < k)
    (he : 0 < e) (_hA : 0 < A) (hd₀ : d ≤ e/(2*A))
    (hs : smallRegions k P u B e) (ho : offRegions k Q t P u a B d)
    (hg : ∀ x, (1+distanceTo k Q t z {x})^2 ≤ A*(1+‖x-a‖)) (w : ℂ) :
    distanceTo k P u z {w} ≤
      ((Fintype.card (Option (Fin (k+1))) : ℝ)+2)*e + distanceTo k Q t z {w} := by
  have hprof (x : ℂ) : let s := distanceTo k Q t z {x}
      (∃ i, x ∈ B i) ∨
      ∃ C : ℝ, 1 ≤ C ∧ (∀ᶠ y in 𝓝 x, density k P u y ≤ C * density k Q t y) ∧
        ∀ᶠ r in 𝓝[>] s, distanceAllowance e s + C*(r-s) ≤ distanceAllowance e r := by
    intro s
    have hs₀ : 0 ≤ s := distanceTo_nonneg _ _ _ _ _
    rcases ho x with hx|hx
    · exact Or.inl hx
    refine Or.inr ⟨_,?_,?_,distanceAllowance_slope he hs₀⟩
    · exact le_add_of_nonneg_right (by positivity)
    filter_upwards [hx] with y hy
    have hc : d/(1+‖x-a‖) ≤ e/(2*(1+s)^2) := by
      apply (div_le_div_of_nonneg_right hd₀ (by positivity : 0 ≤ 1+‖x-a‖)).trans
      rw [div_div]
      exact div_le_div_of_nonneg_left he.le (by positivity)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hg x) (by simp))
    exact hy.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hc)
      (density_nonneg _ _ _ _))
  have h := disk_profile hk hd hQ hm hd' hm' B he hs (distanceAllowance_continuous e)
    ((show 0 ≤ e+0 by positivity).trans (distanceAllowance_bounds he le_rfl).1)
    (distanceAllowance_monotone he) hprof w
  refine h.trans ?_
  linarith [(distanceAllowance_bounds he (distanceTo_nonneg k Q t z {w})).2]

end HeunSpectralTrees.Geometry

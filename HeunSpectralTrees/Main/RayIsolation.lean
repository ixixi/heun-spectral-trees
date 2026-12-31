module

public import HeunSpectralTrees.Main.RaySecant
public import HeunSpectralTrees.Main.RayCancel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Isolation of a regular piece from all other portions of the rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex Metric

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {a : ℝ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ}

theorem inverse_time_bound (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → |u-a| ≤ C * ‖γ u - γ a‖ := by
  obtain ⟨C,hC,h⟩ := secant_bound hγ hk hd hQ hm ha
  have hv := norm_pos_iff.mpr (hγ.velocity_ne_zero hk hd hQ hm ha)
  refine ⟨C/‖deriv γ a‖,div_pos (one_pos.trans_le hC) hv,fun u hu => ?_⟩
  have hn := norm_pos_iff.mpr ((secant_regular hγ hk hd hQ hm ha).2 u hu)
  have he := h _ hu
  rw [secantRatio,norm_div,div_le_iff₀ hn] at he
  rw [← secant_product,norm_mul,norm_real,Real.norm_eq_abs,div_mul_eq_mul_div,le_div_iff₀ hv]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

theorem ray_restriction (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a)
    {P : ℂ → Prop} (hp : ∀ᶠ u in 𝓝 a, P (γ u)) :
    ∀ᶠ z in 𝓝 (γ a), z ∈ range γ → P z := by
  obtain ⟨C,hC,h⟩ := inverse_time_bound hγ hk hd hQ hm ha
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp hp
  filter_upwards [ball_mem_nhds (γ a) (div_pos hr hC)] with z hz
  rintro ⟨u,rfl⟩
  rw [mem_ball_iff_norm,lt_div_iff₀ hC,mul_comm] at hz
  rcases le_total 0 u with hu|hu
  · exact he u (mem_ball.mpr (by rw [Real.dist_eq]; exact (h _ hu).trans_lt hz))
  rw [hγ.1 u hu,← hγ.1 0 le_rfl] at hz ⊢
  exact he 0 (mem_ball.mpr (by rw [Real.dist_eq]; exact (h _ le_rfl).trans_lt hz))

theorem avoids_other_ray (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a)
    (hne : γ ≠ δ) : γ a ∉ range δ := by
  rintro ⟨u,hu⟩
  rcases lt_or_ge 0 u with h|h
  · exact hne (hγ.eq_of_meeting hδ hk hd hm ha h hu.symm)
  exact (hγ.regular hk hd hm ha).1 (hu.symm.trans (hδ.1 _ h))

theorem misses_ray_near (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) {z : ℂ} (hz : z ∉ range γ) :
    ∀ᶠ w in 𝓝 z, w ∉ range γ := by
  obtain ⟨c,hc,h⟩ := Selection.ray_moment_bound hγ hk hd hQ hm hz
  have h₁ (s : ℝ) (hs : 0 ≤ s) : c ≤ ‖γ s-z‖ :=
    (h s hs).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)))
  filter_upwards [ball_mem_nhds z hc] with w hw
  rintro ⟨s,rfl⟩
  rw [mem_ball_iff_norm] at hw
  rcases le_total 0 s with hs | hs
  · exact hw.not_ge (h₁ _ hs)
  rw [hγ.1 s hs,← hγ.1 0 le_rfl] at hw
  exact hw.not_ge (h₁ _ le_rfl)

theorem isolated_piece (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a) (i : ι)
    {P : ℂ → Prop} (hp : ∀ᶠ u in 𝓝 a, P (Γ i u)) :
    ∀ᶠ z in 𝓝 (Γ i a), ¬ P z → ∀ j, z ∉ range (Γ j) := by
  have hu := ray_restriction (hγ i) hk hd hQ hm ha hp
  have h (j : ι) : ∀ᶠ z in 𝓝 (Γ i a), ¬ P z → z ∉ range (Γ j) := by
    by_cases hj : Γ i = Γ j
    · rw [← hj]
      exact hu.mono fun _ h' hp hz => hp (h' hz)
    exact (misses_ray_near (hγ j) hk hd hQ hm
      (avoids_other_ray (hγ i) (hγ j) hk hd hm ha hj)).mono fun _ hz _ => hz
  exact (eventually_all.mpr h).mono fun _ h' hp j => h' j hp

end HeunSpectralTrees.Energy

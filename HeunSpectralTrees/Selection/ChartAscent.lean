module

public import HeunSpectralTrees.Selection.ConeGeometry

/-!
# Active directions and strictly ascending straight lines
-/

@[expose] public noncomputable section

open Complex Filter Topology Metric
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {U B : Set ℂ} {H c : ℂ → ℝ} {a x : ℂ}

theorem envelope_lipschitz (hu : ∀ b ∈ B, ‖b‖ = 1)
    (he : ∀ z ∈ U, IsGreatest ((fun b ↦ c b + (z*b).re) '' B) (H z)) :
    LipschitzOnWith 1 H U := by
  have hle (y : ℂ) (hy : y ∈ U) (z : ℂ) (hz : z ∈ U) : H y - H z ≤ dist y z := by
    obtain ⟨a,ha,he'⟩ := (he y hy).1
    have hp : c a + (z*a).re ≤ H z := (he z hz).2 ⟨a,ha,rfl⟩
    have h := re_le_norm ((y-z)*a)
    rw [norm_mul,hu _ ha,mul_one,← dist_eq_norm,sub_mul,sub_re] at h
    change c a + (y*a).re = H y at he'
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one,one_mul,abs_le]
  have hzy := hle z hz y hy
  rw [dist_comm] at hzy
  exact ⟨by linarith,hle y hy z hz⟩

theorem strict_ascent (hu : ∀ b ∈ B, ‖b‖ = 1)
    (he : ∀ z ∈ U, IsGreatest ((fun b ↦ c b + (z*b).re) '' B) (H z))
    (hx : x ∈ U) (ha : a ∈ B) (hact : c a + (x*a).re = H x)
    {s : ℝ} (hs : 0 < s) (hxs : x + s • conj a ∈ U) :
    H (x + s • conj a) = H x + s ∧
    ∀ b ∈ B, b ≠ a → c b + ((x + s • conj a)*b).re < H (x + s • conj a) := by
  have h₁ : (conj a * a).re = 1 := by
    rw [mul_comm,mul_conj,ofReal_re,normSq_eq_norm_sq,hu _ ha,one_pow]
  have h₂ : c a + ((x + s • conj a)*a).re = H x + s := by
    rw [add_mul,smul_mul_assoc,add_re,smul_re,smul_eq_mul,h₁]
    linarith
  have ht (b : ℂ) (hb : b ∈ B) (hne : b ≠ a) :
      c b + ((x + s • conj a)*b).re < H x + s := by
    have h := axial_strict (hu _ ha) (hu _ hb) hne
    rw [mul_sub,sub_re,h₁,sub_neg] at h
    have hl : c b + (x*b).re ≤ H x := (he x hx).2 ⟨b,hb,rfl⟩
    rw [add_mul,smul_mul_assoc,add_re,smul_re,smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left h hs]
  have hm : H x + s ≤ H (x+s • conj a) := (he _ hxs).2 ⟨a,ha,h₂⟩
  refine ⟨le_antisymm ?_ hm,fun b hb hne ↦ (ht b hb hne).trans_le hm⟩
  obtain ⟨b,hb,he'⟩ := (he _ hxs).1
  rw [← he']
  by_cases heq : b = a
  · subst b
    exact h₂.le
  · exact (ht b hb heq).le

end HeunSpectralTrees.Selection

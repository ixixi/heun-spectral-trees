module

public import HeunSpectralTrees.LowRadial.AxisField
public import HeunSpectralTrees.LowRadial.SupportMass
public import HeunSpectralTrees.LowRadial.Quadratic

@[expose] public section

/-! # A supporting circle forces a nonzero symmetric normal value -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {γ : ℝ → ℂ} {n p c : ℂ} {ε C : ℝ}

def armField (γ : ℝ → ℂ) (z : ℂ) :=
  ∫ s in Ioo (0:ℝ) 1, (z - γ s)⁻¹

theorem arm_pair (hc : ContinuousOn γ (Icc 0 1)) (hn : n ≠ 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, |⟪n,p-γ s⟫| ≤ C*‖p-γ s‖^2)
    (hε : 4*|ε| * C ≤ 1) (he : 0 < ε) :
    (n * (armField γ (p+ε • n)+armField γ (p-ε • n))).re =
      ∫ s in Ioo (0:ℝ) 1, pairKernel n (p-γ s) ε := by
  have ha (z : ℂ) (hh : ∀ s ∈ Icc (0:ℝ) 1, z-γ s ≠ 0) :
      IntegrableOn (fun s => (z-γ s)⁻¹) (Ioo (0:ℝ) 1) := by
    exact (((continuousOn_const.sub hc).inv₀ hh).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hl := ha (p+ε • n) fun s hs => by
    rw [add_sub_right_comm]
    exact (probe_away hn (h s hs) hε he).1
  have hr := ha (p-ε • n) fun s hs => by
    rw [sub_right_comm]
    exact (probe_away hn (h s hs) hε he).2
  unfold armField
  rw [← integral_add hl hr,← integral_const_mul]
  refine (integral_re ((hl.add hr).const_mul n)).symm.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  change (n * (((p+ε • n)-γ s)⁻¹ + ((p-ε • n)-γ s)⁻¹)).re = _
  simp only [pairKernel,normalKernel,add_sub_right_comm p (ε • n),
    sub_right_comm p (ε • n),mul_add,add_re]

theorem arm_limit (hc : ContinuousOn γ (Icc 0 1)) (hn : p-c ≠ 0) (he : γ 0 ≠ p)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ‖γ s-c‖ ≤ ‖p-c‖)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, γ s = p → s ∈ Ioo (0:ℝ) 1 ∧
      AnalyticAt ℝ γ s ∧ deriv γ s ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun ε : ℝ =>
      ((p-c) * (armField γ (p+ε • (p-c))+armField γ (p-ε • (p-c)))).re)
      (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨D,hD,h⟩ := global_quadratic hc hm ha
  refine ⟨_,support_positive hc he hm hD h,(probe_integral hc hn hD h).congr' ?_⟩
  filter_upwards [small_probe D,self_mem_nhdsWithin] with δ hδ hd
  exact (arm_pair hc hn h hδ hd).symm

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {ρ : Fin (k+1) → ℝ → ℂ}

def normalProbe (F : ℂ → ℂ) (p n : ℂ) (ε : ℝ) :=
  (n*(F (p+ε • n)+F (p-ε • n))).re

theorem field_limit (hl : ∀ j, 0 < ℓ j)
    (hc : ∀ j, ContinuousOn (ρ j) (Icc 0 1)) (hn : p-c ≠ 0) (he : ∀ j, ρ j 0 ≠ p)
    (hm : ∀ q ∈ axisUnion ρ, ‖q-c‖ ≤ ‖p-c‖)
    (ha : ∀ j, ∀ s ∈ Icc (0:ℝ) 1, ρ j s = p → s ∈ Ioo (0:ℝ) 1 ∧
      AnalyticAt ℝ (ρ j) s ∧ deriv (ρ j) s ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (normalProbe (axisField ℓ ρ) p (p-c)) (𝓝[>] 0) (𝓝 r) := by
  choose R hR ht using fun j => arm_limit (hc j) hn (he j)
    (fun s hs => hm (ρ j s) (mem_axisUnion ρ j hs)) (ha j)
  refine ⟨∑ j, ℓ j * R j,Finset.sum_pos (fun j _ => mul_pos (hl j) (hR j))
    Finset.univ_nonempty,?_⟩
  refine (tendsto_finsetSum _ (fun j _ => (ht j).const_mul (ℓ j))).congr ?_
  intro δ
  unfold normalProbe axisField
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add,mul_left_comm,Complex.mul_re ((ℓ j):ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero]
  rfl

end
end HeunSpectralTrees.LowRadial

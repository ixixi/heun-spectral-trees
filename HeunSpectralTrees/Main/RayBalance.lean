module

public import HeunSpectralTrees.Main.RayFlux
public import HeunSpectralTrees.Main.RayPositive
import Mathlib.Tactic.Ring

/-! # The energy inequality for any nontrivial neutral combination -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}
variable {γ : ℝ → ℂ} {D : ℂ → ℂ}

def flux (D : ℂ → ℂ) (γ : ℝ → ℂ) : ℂ :=
  ∫ s in Ioi (0:ℝ), deriv γ s ^ 2 * D (γ s)

theorem flux_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hξ : Q.roots = ↑(List.ofFn ξ))
    (hu : boundedTest (exhaust ξ t))
    (hi : IntegrableOn (fun s => deriv γ s ^ 2 * D (γ s)) (Ioi 0)) :
    Tendsto (fun n => ∫ s in Ioi (0:ℝ),
      conj (deriv γ s ^ 2 * D (γ s)) * exhaust ξ t n (γ s)) atTop (𝓝 (conj (flux D γ))) := by
  let g := fun s => deriv γ s ^ 2 * D (γ s)
  have hj : AEStronglyMeasurable (fun s => conj (g s)) (volume.restrict (Ioi 0)) :=
    continuous_star.comp_aestronglyMeasurable hi.aestronglyMeasurable
  unfold flux
  rw [← integral_conj]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖g s‖)
    (Eventually.of_forall fun n =>
      hj.mul (((hu n).1.comp hγ.2.1).aestronglyMeasurable)) ?_ hi.norm ?_
  · refine Eventually.of_forall fun n => ae_of_all _ fun s => ?_
    rw [norm_mul,norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hu n).2 _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := hγ.regular hk hd hm hs
  have ht : Tendsto (fun n : ℕ => (n,γ s)) atTop (atTop ×ˢ 𝓝 (γ s)) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (exhaust_plateau hξ h.1 h.2)] with n hn
  change exhaust ξ t n (γ s) = 1 at hn
  rw [hn,mul_one]

theorem energy_limit (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (hc : ∑ i, c i = 0) (ht : weightedField Γ c t = 0) :
    let D := rationalPart ξ t (weightedField Γ c)
    Tendsto (fun n => ∫ z, massDensity k Q t D z * exhaust ξ t n z) atTop
      (𝓝 ((Real.pi:ℂ) * ∑ i, c i * conj (flux D (Γ i)))) := by
  intro D
  have hk' : 0 < k := by omega
  have hu := exhaust_cut hγ hk hd hQ hm hq hξ hc ht
  have hn := neutral_cancellation hγ hk' hd hQ hm hq hξ hc ht
  have hs := (tendsto_finsetSum Finset.univ fun i _ =>
    (flux_limit (hγ i) hk' hd hm hξ hu.bounded
      (tangent_integrable (hγ i) hk hd hQ hm hq hξ ht hn.1 hn.2)).const_mul (c i)).const_mul (Real.pi:ℂ)
  have he := (hu.error (fun _ _ => 1) (by intro n; exact ⟨continuous_const,by simp⟩)).2
  simp only [mul_one] at he
  have h := hs.sub (he.div_const 2)
  rw [zero_div,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have ha := cutoff_energy hγ hk' hd hQ hm hq hξ c (exhaust_compact ξ t n)
    (hu.smooth n) (fun _ hz => exhaust_regular hQ hξ n hz)
  simp only [← mul_div_assoc,integral_div] at ha
  exact (eq_sub_of_add_eq ha).symm

theorem energy_positive (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (hinj : Function.Injective Γ)
    (hc : ∑ i, c i = 0) (ht : weightedField Γ c t = 0) (hn : ∃ i, c i ≠ 0) :
    let D := rationalPart ξ t (weightedField Γ c)
    0 < (∑ i, c i * conj (flux D (Γ i))).re := by
  intro D
  have hk' : 0 < k := by omega
  have hu := exhaust_cut hγ hk hd hQ hm hq hξ hc ht
  obtain ⟨z,hz,hz',hD⟩ := nonzero_regular hγ hk' hQ hm hq hξ hinj hn
  obtain ⟨a,ha,he⟩ := positive_mass hk' hQ hξ hu hz hz' hD
  have h := ha.trans_le (ge_of_tendsto ((continuous_re.tendsto _).comp (energy_limit hγ hk hd hQ hm hq hξ hc ht)) he)
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  exact pos_of_mul_pos_right h Real.pi_pos.le

end HeunSpectralTrees.Energy

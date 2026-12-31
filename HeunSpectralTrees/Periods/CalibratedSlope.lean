module

public import HeunSpectralTrees.Periods.RayCalibrated
import Mathlib.Tactic.Linarith

/-! # The only possible lower support at a positive time -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Filter Set Complex
open scoped Topology

variable {s : ℝ} {t : ℂ} {γ : ℝ → ℂ} {F : ℂ → ℂ} {V : ℂ → ℝ}
  {B : Set ℂ} {c : ℂ → ℝ} {a v : ℂ}

theorem calibrated_slope (hp : 0 < s) (hc : Continuous γ)
    (h₀ : F (γ s) = 0) (hv : ‖v‖ = 1)
    (hline : ∀ᶠ r in 𝓝 s, F (γ r) - F (γ s) = ((r-s:ℝ):ℂ) * v)
    (hcal : ∀ r : ℝ, 0 ≤ r → V (γ r) = V t + r)
    (hmax : ∀ᶠ z in 𝓝 (γ s), IsGreatest ((fun i ↦ c i + (F z*i).re) '' B) (V z))
    (ha : a ∈ B) (hn : ‖a‖ = 1) (he : c a = V (γ s)) :
    v*a = 1 := by
  have h : ∀ᶠ r in 𝓝[<] s, 0 < r ∧ F (γ r) - F (γ s) = ((r-s:ℝ):ℂ) * v ∧
      IsGreatest ((fun i ↦ c i + (F (γ r)*i).re) '' B) (V (γ r)) :=
    (((show ∀ᶠ r in 𝓝 s, 0 < r from lt_mem_nhds hp).and
      (hline.and (hc.continuousAt.eventually hmax))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,⟨hr,hf,hm⟩,hr'⟩ := (h.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change r < s at hr'
  rw [h₀,sub_zero] at hf
  have hle : c a + (F (γ r)*a).re ≤ V (γ r) := hm.2 ⟨a,ha,rfl⟩
  rw [he,hcal s hp.le,hcal r hr.le,hf,mul_assoc,re_ofReal_mul] at hle
  have hnorm : ‖v*a‖ = 1 := by rw [norm_mul,hv,hn,mul_one]
  have hre : (v*a).re = 1 := by
    refine le_antisymm ((re_le_norm _).trans_eq hnorm) ?_
    by_contra! hlt
    nlinarith
  exact Complex.ext hre (abs_re_eq_norm.mp (by rw [hre,abs_one,hnorm]))

theorem calibrated_near (h₀ : F t = 0) (hf : ContinuousAt F t)
    (hB : B.Finite)
    (hmax : ∀ᶠ z in 𝓝 t, IsGreatest ((fun i ↦ c i + (F z*i).re) '' B) (V z))
    (ha : a ∈ B) (he : c a = V t)
    (hu : ∀ b ∈ B, c b = V t → b = a) :
    ∀ᶠ z in 𝓝 t, V z = c a + (F z*a).re := by
  have hle (b) (hb : b ∈ B) : c b ≤ V t := by
    have h : c b + (F t * b).re ≤ V t := hmax.self_of_nhds.2 ⟨b,hb,rfl⟩
    simpa [h₀] using h
  have hn : ∀ᶠ z in 𝓝 t, ∀ b ∈ B, c b + (F z*b).re ≤ c a + (F z*a).re := by
    refine (eventually_all_finite hB).mpr fun b hb ↦ ?_
    rcases (hle b hb).eq_or_lt with h|h
    · rw [hu b hb h]
      exact Eventually.of_forall fun _ ↦ le_rfl
    have cont (i : ℂ) : ContinuousAt (fun z ↦ c i + (F z*i).re) t := by fun_prop
    exact ((cont b).eventually_lt (cont a) (by simp [h₀,he,h])).mono fun _ hh ↦ hh.le
  filter_upwards [hn,hmax] with z hz h
  obtain ⟨b,hb,hbz⟩ := h.1
  exact le_antisymm (hbz.symm.le.trans (hz b hb)) (h.2 ⟨a,ha,rfl⟩)

end HeunSpectralTrees.Periods

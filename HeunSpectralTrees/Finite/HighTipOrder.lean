module

public import HeunSpectralTrees.Geometry.Regular
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # A simple branch coordinate from the differential equation at the tip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Filter Topology
open scoped ENat

noncomputable section

variable {k : ℕ} {f g h : ℂ → ℂ} {p : ℂ}

theorem tip_order (hk : 0 < k) (hf : AnalyticAt ℂ f p) (hf₀ : f p = 0)
    (hn : analyticOrderAt f p ≠ ⊤)
    (hg : AnalyticAt ℂ g p) (hg₀ : analyticOrderAt g p = 1)
    (hh : AnalyticAt ℂ h p) (hh₀ : h p ≠ 0)
    (he : deriv f ^ k * g =ᶠ[𝓝 p] h * f ^ (k-1)) :
    analyticOrderAt f p = ((k-1:ℕ) : ℕ∞) := by
  have hm := hf.analyticOrderAt_deriv_add_one
  simp only [hf₀,sub_zero] at hm
  have hne : analyticOrderAt (deriv f) p ≠ ⊤ := by
    intro ht
    exact hn (by rw [← hm,ht,top_add])
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp hne
  have ha := analyticOrderAt_congr he
  rw [analyticOrderAt_mul (hf.deriv.pow k) hg,analyticOrderAt_pow hf.deriv,hg₀,
    analyticOrderAt_mul hh (hf.pow (k-1)),analyticOrderAt_pow hf,
    analyticOrderAt_eq_zero.mpr (Or.inr hh₀),zero_add,← hm,← hd,nsmul_eq_mul,
    nsmul_eq_mul] at ha
  have hb : k*d+1 = (k-1)*(d+1) := by exact_mod_cast ha
  have hc : d+1 = k-1 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.succ_sub_one] at hb ⊢
    nlinarith
  rw [← hm,← hd,← hc,Nat.cast_add,Nat.cast_one]

theorem tip_coordinate (hk : 0 < k) (hf : AnalyticAt ℂ f p)
    (ho : analyticOrderAt f p = k) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b p ∧ b p = 0 ∧ deriv b p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, b z ^ k = f z := by
  obtain ⟨g,hg,h₀,he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  obtain ⟨a,ha⟩ := Geometry.local_kth_root hk hg h₀
  have ha' : AnalyticAt ℂ a p := analyticAt_iff_eventually_differentiableAt.mpr
    (ha.mono fun _ h => h.1)
  have hn : a p ≠ 0 := fun hz => h₀ (by rw [← ha.self_of_nhds.2,hz,zero_pow hk.ne'])
  refine ⟨fun z => (z-p)*a z,(analyticAt_id.sub analyticAt_const).mul ha',by simp,?_,?_⟩
  · rw [((hasDerivAt_id' p).sub_const p |>.fun_mul ha'.differentiableAt.hasDerivAt).deriv]
    simpa using hn
  filter_upwards [ha,he] with z hz hz'
  rw [mul_pow,hz.2,hz',smul_eq_mul]

end
end HeunSpectralTrees.Finite.High.Strip

module

public import HeunSpectralTrees.Geometry.InnerReflection
public import HeunSpectralTrees.Geometry.RaySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Principal arguments along an inner ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology Real

variable {k m : ℕ} {γ : ℝ → ℂ}

theorem unitDirection_quotient (z w : ℂ) :
    unitDirection (z/w) = unitDirection z / unitDirection w := by
  rw [unitDirection,unitDirection,unitDirection,norm_div,Complex.ofReal_div,
    div_div_div_comm]

theorem unitDirection_tendsto {ι : Type*} {l : Filter ι} {f : ι → ℂ} {a : ℂ}
    (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun s => unitDirection (f s)) l (𝓝 (unitDirection a)) :=
  hf.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hf.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))

theorem inner_slit (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (s : ℝ) (hs : 0 < s) :
    γ s ∈ Complex.slitPlane ∧ (γ s - 1) ∈ Complex.slitPlane := by
  rcases inner_half_plane hk hm hm' hγ with h|h|h
  · exact ⟨Or.inl (zero_lt_one.trans (h s hs).2),
      Or.inl (by rw [Complex.sub_re,Complex.one_re]; exact sub_pos.mpr (h s hs).2)⟩
  · exact ⟨Or.inr (h s hs).ne',Or.inr (by simpa using (h s hs).ne')⟩
  · exact ⟨Or.inr (h s hs).ne,Or.inr (by simpa using (h s hs).ne)⟩

theorem inner_arguments (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    ContinuousOn (fun s => (γ s-1).arg) (Ioi 0) ∧
    ContinuousOn (fun s => (γ s).arg) (Ioi 0) ∧
    ((∀ s > 0, 0 ≤ (γ s-1).arg ∧ 0 ≤ (γ s).arg) ∨
      ∀ s > 0, (γ s-1).arg ≤ 0 ∧ (γ s).arg ≤ 0) := by
  refine ⟨Complex.continuousOn_arg.comp (hγ.2.1.sub continuous_const).continuousOn
    (fun s hs => (inner_slit hk hm hm' hγ s hs).2),
    Complex.continuousOn_arg.comp hγ.2.1.continuousOn
      (fun s hs => (inner_slit hk hm hm' hγ s hs).1),?_⟩
  rcases inner_half_plane hk hm hm' hγ with h|h|h
  · exact Or.inl (fun s hs => by simp [Complex.arg_nonneg_iff,(h s hs).1])
  · exact Or.inl (fun s hs => by simpa [Complex.arg_nonneg_iff] using (h s hs).le)
  · refine Or.inr (fun s hs => ⟨?_,?_⟩)
    · exact le_of_not_ge (by simpa [Complex.arg_nonneg_iff] using (h s hs).not_ge)
    · exact le_of_not_ge (by simpa [Complex.arg_nonneg_iff] using (h s hs).not_ge)

theorem inner_argument_difference (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    Tendsto (fun s => (γ s-1).arg - (γ s).arg) atTop (𝓝 0) := by
  have ht : Tendsto (fun s => (γ s)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact (hγ.escape hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm)).inv_tendsto_atTop
  have h₁ := ht.const_sub 1
  rw [sub_zero] at h₁
  have h₂ := unitDirection_tendsto h₁ one_ne_zero
  rw [show unitDirection 1 = 1 by simp [unitDirection]] at h₂
  have h₃ : Tendsto (fun s => phase ((γ s-1).arg - (γ s).arg)) atTop (𝓝 1) := by
    apply h₂.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hne := Complex.slitPlane_ne_zero (inner_slit hk hm hm' hγ s hs).1
    have hn := Complex.slitPlane_ne_zero (inner_slit hk hm hm' hγ s hs).2
    rw [phase_sub,phase_arg hne,phase_arg hn,← unitDirection_quotient,sub_div,div_self hne,one_div]
  obtain ⟨ha,hb,hh⟩ := inner_arguments hk hm hm' hγ
  obtain ⟨d,hd,he⟩ := phase_limit_atTop (ha.sub hb) (by simp) h₃
  have h₄ : d ∈ Icc (-π) π := by
    apply isClosed_Icc.mem_of_tendsto hd
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [Pi.sub_apply,mem_Icc]
    rcases hh with h|h
    · constructor <;> linarith [(h s hs).1,(h s hs).2,
        Complex.arg_le_pi (γ s),Complex.arg_le_pi (γ s-1)]
    · constructor <;> linarith [(h s hs).1,(h s hs).2,
        Complex.neg_pi_lt_arg (γ s),Complex.neg_pi_lt_arg (γ s-1)]
  have h₅ : d ≠ π := fun h => by
    rw [h,phase_pi] at he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have hd' : d = 0 := Circle.exp_injOn_Ico (show π-(-π) ≤ 2*π by linarith)
    ⟨h₄.1,h₄.2.lt_of_ne h₅⟩ ⟨by linarith [Real.pi_pos],Real.pi_pos⟩
    (Subtype.ext (he.trans (show (1:ℂ) = phase 0 by simp [phase])))
  rwa [hd'] at hd

end HeunSpectralTrees.Geometry

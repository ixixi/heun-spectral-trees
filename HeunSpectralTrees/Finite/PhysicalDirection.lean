module

public import HeunSpectralTrees.Finite.PhysicalDecay
public import HeunSpectralTrees.Geometry.HalfPlane

@[expose] public section

/-! # Departure direction along a straight segment in the flat chart -/

namespace HeunSpectralTrees.Finite

open Geometry High.Strip Filter Set Topology
open scoped Real

noncomputable section

variable {k : ℕ} {A G : ℂ → ℂ} {V : Set ℂ}

theorem power_direction {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    unitDirection (z ^ (a:ℂ)) = phase (z.arg*a) := by
  rw [Complex.cpow_def_of_ne_zero hz,unitDirection,Complex.norm_exp,Complex.ofReal_exp,
    ← Complex.exp_sub,phase]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_im,Complex.sub_im,Complex.log_im]

theorem segment_direction (hk : 0 < k) (hg : Simple G)
    (he : ∀ᶠ w in 𝓝[V] 0, A w = G (w ^ apexPower k))
    {Z : ℂ} (hz : Z ≠ 0) (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, (t:ℂ)*Z ∈ V) :
    Tendsto (fun t : ℝ => unitDirection (A ((t:ℂ)*Z))) (𝓝[>] 0)
      (𝓝 (unitDirection (deriv G 0)*phase (Z.arg*(1/High.P k)))) := by
  have hu : Tendsto (fun t : ℝ => (t:ℂ)*Z) (𝓝[>] 0) (𝓝[V] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hv⟩
    have hc : Continuous (fun t : ℝ => (t:ℂ)*Z) := by fun_prop
    simpa using! (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hp : 0 < (apexPower k).re := (Models.exponent hk).1
  have hn : apexPower k ≠ 0 := fun he => hp.ne' (by rw [he,Complex.zero_re])
  have hc := (Complex.continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) hp).tendsto
  rw [Complex.zero_cpow hn] at hc
  have hb (t : ℝ) (ht : 0 < t) : (t:ℂ)*Z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hz
  have hl : Tendsto (fun t : ℝ => ((t:ℂ)*Z)^apexPower k) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.comp (hu.mono_right nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hn).mpr (hb t ht)
  apply ((unitDirection_limit (hg.slope.comp hl) hg.2.2).mul_const _).congr'
  filter_upwards [hu.eventually he,self_mem_nhdsWithin] with t ht ht'
  have hw := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hn).mpr (hb t ht')
  have hh : unitDirection (((t:ℂ)*Z)^apexPower k) = phase (Z.arg*(1/High.P k)) := by
    rw [apexPower,power_direction (hb t ht'),Complex.arg_real_mul _ ht']
  rw [← hh,← unitDirection_mul,Function.comp_apply,div_mul_cancel₀ _ hw,ht]

end
end HeunSpectralTrees.Finite

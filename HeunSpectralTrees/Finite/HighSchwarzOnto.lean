module

public import HeunSpectralTrees.Finite.HighSchwarzMap
public import HeunSpectralTrees.Finite.HighSchwarzApex
public import HeunSpectralTrees.Finite.HighSchwarzOpen
public import HeunSpectralTrees.Finite.HighSchwarzInjective

@[expose] public section

/-! # Surjectivity onto the half-sector by relative closedness -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem U_closed (hk : 2 < k) (hr : 0 < r) :
    closure (U k r '' slit k) ∩ H k r ⊆ U k r '' slit k := by
  rintro w ⟨hw,hw'⟩
  have h : 1 < k := by omega
  let N := {z : ℂ | w.im/2 < z.im ∧ z.re < w.re+1}
  have hN : IsOpen N := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_re continuous_const)
  have hwN : w ∈ N := ⟨half_lt_self hw'.1,by linarith⟩
  obtain ⟨a,ha⟩ := eventually_atBot.mp (U_bot h hr _ (half_pos hw'.1))
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((U_top h hr 1 zero_lt_one).and
    ((arclength_top (by omega : 0 < k) hr).eventually (eventually_gt_atTop (w.re+2))))
  let K := Icc a b ×ℂ Icc 0 (π/k)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK' : K ⊆ enclosed k := fun _ hz => hz.2
  have hc := (hK.image_of_continuousOn ((U_continuous h hr).mono hK')).isClosed
  have hs : N ∩ (U k r '' slit k) ⊆ U k r '' K := by
    rintro _ ⟨hn,z,hz,rfl⟩
    have hz' := Ioo_subset_Icc_self (show z.im ∈ Ioo 0 (π/k) from hz)
    refine ⟨z,⟨⟨?_,?_⟩,hz'⟩,rfl⟩
    · by_contra! he
      have hh := ha z.re he.le _ hz'
      rw [re_add_im] at hh
      exact (not_le.mpr hn.1) ((im_le_norm _).trans hh)
    by_contra! he
    obtain ⟨hy,hi⟩ := hb z.re he.le
    have hh := (abs_re_le_norm _).trans (hy _ hz')
    rw [re_add_im,sub_re,sub_re,ofReal_re,I_mul_re,mul_im,ofReal_im,ofReal_im,
      mul_zero,zero_mul,add_zero,neg_zero,sub_zero] at hh
    change w.re+2 < arclength k r z.re at hi
    linarith [hn.2,(abs_le.mp hh).1]
  obtain ⟨z,hz,rfl⟩ := closure_minimal hs hc (hN.inter_closure ⟨hwN,hw⟩)
  exact ⟨z,U_interior hk hr (hK' hz) hw',rfl⟩

theorem U_surjective (hk : 2 < k) (hr : 0 < r) :
    SurjOn (U k r) (slit k) (H k r) := by
  have hp : 0 < π/k := by positivity
  have hz : ((π/k/2:ℝ):ℂ)*I ∈ slit k := by
    simpa [slit] using (show π/k/2 ∈ Ioo 0 (π/k) from ⟨half_pos hp,half_lt_self hp⟩)
  exact (H_convex k r).isPreconnected.subset_of_closure_inter_subset
    (U_open (by omega) hr) ⟨_,U_maps hk hr hz,_,hz,rfl⟩ (U_closed hk hr)

theorem U_bijective (hk : 2 < k) (hr : 0 < r) :
    BijOn (U k r) (slit k) (H k r) :=
  ⟨U_maps hk hr,U_injective hk hr,U_surjective hk hr⟩

end
end HeunSpectralTrees.Finite.High.Strip

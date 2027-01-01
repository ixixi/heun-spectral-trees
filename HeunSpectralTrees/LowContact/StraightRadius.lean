module

public import HeunSpectralTrees.LowContact.InitialPoints
public import HeunSpectralTrees.LowContact.AxisSubstitution

@[expose] public section

/-! # The real parameter of the distinguished straight axis -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {a : Arc} {r : ℝ → ℝ}

theorem straight_radius (hk : k ≠ 0)
    (ha : Admissible k (ratio (tips (regular k))) 1 a)
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (he : ∀ s ∈ core, a.z s = (r s:ℂ)) :
    r 0=0 ∧ r 1=1 ∧ MapsTo r core core := by
  have hh : EqOn a.z (fun s => (r s:ℂ)) unit :=
    Set.EqOn.of_subset_closure (s := core) (fun s hs => he s hs) ha.cont
      (Complex.continuous_ofReal.comp_continuousOn hc) Ioo_subset_Icc_self
      (by rw [core,closure_Ioo zero_ne_one])
  have hr : r 0=0 := by
    have h₀ := hh (show (0:ℝ) ∈ unit from left_mem_Icc.mpr zero_le_one)
    simpa [ha.start] using h₀.symm
  have hr' : r 1=1 := by
    have h₁ := hh (show (1:ℝ) ∈ unit from right_mem_Icc.mpr zero_le_one)
    simpa [ha.finish] using h₁.symm
  refine ⟨hr,hr',fun s hs => ⟨hp s hs,?_⟩⟩
  by_contra! h'
  have hi : ContinuousOn r (Icc 0 s) := hc.mono (Icc_subset_Icc_right hs.2.le)
  obtain ⟨t,ht,ht'⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hs.1.le)
    (right_mem_Icc.mpr hs.1.le) hi (show (1:ℝ) ∈ Icc (r 0) (r s) from ⟨by rw [hr];exact zero_le_one,h'⟩)
  have hu : t ∈ core :=
    ⟨lt_of_le_of_ne ht.1 (fun e => zero_ne_one (hr.symm.trans (e.symm ▸ ht'))),ht.2.trans_lt hs.2⟩
  have hz := ha.sheet t hu
  rw [he t hu,ht',Complex.ofReal_one,ratio_tip _ 0,tip_zero,sub_self,div_zero] at hz
  exact ha.nz t hu ((pow_eq_zero_iff hk).mp hz)

theorem real_velocity (he : ∀ s ∈ core, a.z s = (r s:ℂ)) (t : ℝ) (ht : t ∈ core)
    (hd : HasDerivAt a.z (a.v t) t) : HasDerivAt r (a.v t).re t ∧ (↑(a.v t).re:ℂ)=a.v t := by
  have he' : (fun s => (r s:ℂ)) =ᶠ[𝓝 t] a.z :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => (he s hs).symm)
  have hh := hd.congr_of_eventuallyEq he'
  have hr : HasDerivAt r (a.v t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh
  exact ⟨hr,hr.ofReal_comp.unique hh⟩

end Broken
end HeunSpectralTrees.LowContact.Motion

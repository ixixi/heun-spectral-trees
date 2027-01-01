module

public import HeunSpectralTrees.Finite.HighTipDirection
public import HeunSpectralTrees.Finite.HighSplice

@[expose] public section

/-! # Reflection about the upper edge of the first half-strip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

def mirror (k : ℕ) (z : ℂ) := conj (z-2*tipPoint k)

def both (k : ℕ) := {z : ℂ | z.im ∈ Ioo 0 (2*π/k)}

theorem both_open (k : ℕ) : IsOpen (both k) :=
  continuous_im.isOpen_preimage _ isOpen_Ioo

theorem mirror_cont (k : ℕ) : Continuous (mirror k) := by
  unfold mirror
  fun_prop

theorem mirror_im (k : ℕ) (z : ℂ) : (mirror k z).im = 2*π/k-z.im := by
  rw [mirror,conj_im,sub_im,two_mul,add_im,tipPoint_im]
  ring

theorem mirror_axis (hz : z.im = π/k) : mirror k z = z := by
  apply Complex.ext
  · simp [mirror,tipPoint,two_mul]
  rw [mirror_im,hz]
  ring

theorem mirror_upper (hz : z ∈ both k) (hy : π/k < z.im) : mirror k z ∈ slit k := by
  change (mirror k z).im ∈ Ioo _ _
  rw [mirror_im]
  exact ⟨sub_pos.mpr hz.2,by linarith [show 2*π/k = 2*(π/k) by ring]⟩

theorem mirror_closed (hz : z ∈ both k) (hy : π/k ≤ z.im) : mirror k z ∈ enclosed k := by
  change (mirror k z).im ∈ Icc _ _
  rw [mirror_im]
  exact ⟨(sub_pos.mpr hz.2).le,by linarith [show 2*π/k = 2*(π/k) by ring]⟩

theorem mirror_derivative {f : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt f d (mirror k z)) :
    HasDerivAt (fun w => conj (f (mirror k w))) (conj d) z := by
  have hh := hd.conj_conj
  simp only [mirror,starRingEnd_self_apply] at hh
  simpa using! hh.comp_of_eq z ((hasDerivAt_id' z).sub_const (2*tipPoint k)) rfl

theorem mirror_analytic {f : ℂ → ℂ} (hd : DifferentiableAt ℂ f (mirror k z)) :
    DifferentiableAt ℂ (fun w => conj (f (mirror k w))) z :=
  (mirror_derivative hd.hasDerivAt).differentiableAt

theorem power_extension (hk : 1 < k) (hr : 0 < r) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (both k) ∧
      ∀ z ∈ enclosed k, W z = (U k r z-U k r (tipPoint k))^k := by
  let f := fun z => (U k r z-U k r (tipPoint k))^k
  have hc : ContinuousOn f (enclosed k) := ((U_continuous hk hr).sub continuousOn_const).pow _
  have hd : ∀ z ∈ slit k, DifferentiableAt ℂ f z :=
    fun _ hz => ((U_deriv hk hr hz).differentiableAt.sub_const _).pow _
  refine ⟨splice (π/k) f (fun z => conj (f (mirror k z))),
    splice_analytic (both_open k) ?_ ?_ ?_ ?_ ?_,fun z hz => splice_lower hz.2⟩
  · intro z _ he
    rw [mirror_axis he]
    exact (tip_real hk hr he).symm
  · exact hc.mono fun _ h => ⟨h.1.1.le,h.2⟩
  · exact continuous_conj.comp_continuousOn (hc.comp (mirror_cont k).continuousOn
      (fun _ h => mirror_closed h.1 h.2))
  · exact fun _ h hy => hd _ ⟨h.1,hy⟩
  exact fun z h hy => mirror_analytic (hd _ (mirror_upper h hy))

end
end HeunSpectralTrees.Finite.High.Strip

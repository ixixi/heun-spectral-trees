module

public import HeunSpectralTrees.Finite.HighSplice
public import HeunSpectralTrees.Finite.HighSchwarzTrace
public import HeunSpectralTrees.Finite.HighSchwarzPrimitive

@[expose] public section

/-! # Reflection of the half-sector map about the real seam -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

def symmetric (k : ℕ) := {w : ℂ | w.im ∈ Ioo (-(π/k)) (π/k)}

def extended (k : ℕ) (r : ℝ) :=
  splice 0 (conj ∘ U k r ∘ conj) (U k r)

theorem U_line_real (k : ℕ) (r : ℝ) (h : z.im = 0) : U k r z = arclength k r z.re := by
  conv_lhs => rw [← re_add_im z,h]
  simp [U_real]

theorem U_real_reflection (k : ℕ) (r : ℝ) (h : z.im = 0) :
    (conj ∘ U k r ∘ conj) z = U k r z := by
  simp [U_line_real k r h,U_line_real k r (show (conj z).im = 0 by simp [h])]

theorem extended_eq (k : ℕ) (r : ℝ) (hz : 0 ≤ z.im) : extended k r z = U k r z :=
  splice_upper (U_real_reflection k r) hz

theorem extended_analytic (hk : 1 < k) (hr : 0 < r) :
    AnalyticOnNhd ℂ (extended k r) (symmetric k) := by
  have hv : IsOpen (symmetric k) := continuous_im.isOpen_preimage _ isOpen_Ioo
  have hc := U_continuous hk hr
  refine splice_analytic hv (fun _ _ => U_real_reflection _ _) ?_ ?_ ?_ ?_
  · refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn ?_)
    rintro z ⟨hz,hz'⟩
    change (conj z).im ∈ Icc _ _
    rw [conj_im]
    exact ⟨neg_nonneg.mpr hz',(neg_lt.mp hz.1).le⟩
  · exact hc.mono fun _ h => ⟨h.2,h.1.2.le⟩
  · intro w hw hw'
    apply differentiableAt_conj_conj_iff.mpr
    apply (U_deriv hk hr _).differentiableAt
    change (conj w).im ∈ Ioo _ _
    rw [conj_im]
    exact ⟨neg_pos.mpr hw',neg_lt.mp hw.1⟩
  exact fun _ h h' => (U_deriv hk hr ⟨h',h.2⟩).differentiableAt

end
end HeunSpectralTrees.Finite.High.Strip

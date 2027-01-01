module

public import HeunSpectralTrees.LowContact.PrescribedPhase
public import HeunSpectralTrees.LowContact.ThirdInterval

@[expose] public section

/-! # The prescribed order-three moments exclude an initial contact -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem two_step (hk : 2 < k) (hQ : Good Q) (hp : Prescribed none Q)
    (h : LowRadial.gap Q i = 0) {l u : ℝ}
    (hr : ∀ t ∈ core, totalAngle Q i t ∈ Icc l u ∧ totalAngle Q (i+1) t ∈ Icc l u) :
    2 ≤ u-l := by
  by_contra! hw
  have hk' : (2:ℝ) < k := by exact_mod_cast hk
  obtain ⟨a,ha,ha₁,ha₂⟩ := phase_interval (i := i) (by omega) hQ (hw.trans hk')
    (fun t ht => (hr t ht).1)
  obtain ⟨b,hb,hb₁,hb₂⟩ := phase_interval (i := i+1) (by omega) hQ (hw.trans hk')
    (fun t ht => (hr t ht).2)
  have hd := hb.div ha
  rw [← sub_div] at hd
  have he := phase_unique hd (normalized_required (by omega) hp h)
    (by linarith) (by linarith) (by linarith) (by linarith) hk'
  linarith

theorem single_three : SingleContact 3 := by
  intro q hq hg hp j h
  obtain ⟨l,u,hw,hr⟩ := third_interval hq hg h
  exact False.elim (hw.not_ge (two_step (by decide) hq hp h hr))

end Broken
end HeunSpectralTrees.LowContact.Motion

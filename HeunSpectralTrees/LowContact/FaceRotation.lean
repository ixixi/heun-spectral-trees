module

public import HeunSpectralTrees.LowContact.FaceBand

@[expose] public section

/-! # Lifts of the normalized averages and their prescribed difference -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole} {a b : ℝ}

def Sample (Q : Pole → ℂ) (i : Pole) (a : ℝ) := ∃ t ∈ core, totalAngle Q i t = a

structure Rotation (Q : Pole → ℂ) (i : Pole) (a : ℝ) : Prop where
  phase : Phase (normalizedW Q i) (a/4)
  values : Bounds (Sample Q i) a

theorem Rotation.bound (ha : Rotation Q i a) {j : Pole} (hb : Rotation Q j b)
    {m : ℝ} (hm : ∀ s ∈ core, ∀ t ∈ core, totalAngle Q i s - totalAngle Q j t ≤ m) :
    a-b ≤ m := by
  apply ha.values.compare hb.values
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  exact hm _ hs _ ht

theorem rotation_interval (hQ : Good Q) {l u : ℝ} (hw : u-l < 4)
    (hr : ∀ t ∈ core, totalAngle Q i t ∈ Icc l u) :
    ∃ a, Rotation Q i a ∧ a ∈ Icc l u := by
  have hf : Integrable (fun t => rawCut Q i 0 t / rayBase Q i) pieceMeasure :=
    (raw_integrable (by decide) hQ i 0).div_const _
  have ha : ∀ᵐ t ∂pieceMeasure, t ∉ marks Q i := ae_restrict_of_ae
    (ae_iff.mpr (by simpa using (marks_finite Q i).measure_zero (μ := volume)))
  have hp : ∀ᵐ t ∂pieceMeasure, Phase (rawCut Q i 0 t / rayBase Q i)
      (totalAngle Q i t / 4) ∧ Sample Q i (totalAngle Q i t) := by
    filter_upwards [on_piece,ha] with t ht hm
    exact ⟨by simpa only [Nat.cast_ofNat] using normalized_phase ht hm, t,ht,rfl⟩
  obtain ⟨a,he,ha'⟩ := integral_bounds (s := Sample Q i)
    (φ := totalAngle Q i) (by norm_num : (0:ℝ) < 4)
    hf hp (by rintro _ ⟨t,ht,rfl⟩;exact hr t ht) hw
  rw [integral_div,pieceMeasure,show Ioo (0:ℝ) 1=core from rfl,raw_integral hQ] at he
  refine ⟨a,⟨he,ha'⟩,ha'.lower ?_,ha'.upper ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (hr t ht).1
  rintro _ ⟨t,ht,rfl⟩
  exact (hr t ht).2

theorem Face.rotations (d : Face Q i) :
    ∃ a b, Rotation Q i a ∧ Rotation Q (second i) b ∧ b-a=2 := by
  obtain ⟨l,u,hw,hr⟩ := d.common
  obtain ⟨a,ha,ha₁,ha₂⟩ := rotation_interval (i := i) d.good hw (fun t ht => (hr t ht).1)
  obtain ⟨b,hb,hb₁,hb₂⟩ := rotation_interval (i := second i) d.good hw (fun t ht => (hr t ht).2)
  exact ⟨a,b,ha,hb,phase_step d.prescribed d.left ha.phase hb.phase (by linarith) (by linarith)⟩

theorem Face.jump_bound (d : Face Q i) {m : ℝ}
    (h : ∀ s ∈ core, ∀ t ∈ core, totalAngle Q (second i) t - totalAngle Q i s ≤ m) :
    2 ≤ m := by
  obtain ⟨a,b,ha,hb,he⟩ := d.rotations
  rw [← he]
  exact hb.bound ha (fun t ht s hs => h s hs t ht)

end Broken
end HeunSpectralTrees.LowContact.Motion

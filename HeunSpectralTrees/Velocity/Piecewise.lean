module
public import HeunSpectralTrees.Velocity.Affine
public import HeunSpectralTrees.Velocity.Periodic

/-! A periodic velocity for an ordered list of sectors. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity

open Set Real Filter Topology

variable {n : ℕ} {w d : Fin (n+1) → ℝ}

def speed (w d : Fin (n+1) → ℝ) := wrap (affine w d)

variable (hw : ∀ i, 0 < w i) (hp : ∑ i, w i = 2*π) (he : ∑ i, d i*w i = 0)
include hw hp he

theorem balance : affine w d 0 = affine w d (2*π) := by
  rw [← hp,affine_sum d hw,he,affine_zero d hw]

theorem speed_at {i : Fin (n+1)} {z : ℝ} (hz : z ∈ Icc (cut w i) (cut w i+w i)) :
    speed w d z = cut (fun j => d j*w j) i + d i*(z-cut w i) := by
  have hz' : z ∈ Icc 0 (2*π) := ⟨(cut_nonneg hw i).trans hz.1,
    (hz.2.trans (cut_le_sum hw i)).trans_eq hp⟩
  exact (wrap_apply (balance hw hp he) hz').trans (affine_at d hw hz)

theorem speed_right {i : Fin (n+1)} {z : ℝ} (hz : z ∈ Ico (cut w i) (cut w i+w i)) :
    HasDerivWithinAt (speed w d) (d i) (Ici z) z := by
  have hv : HasDerivAt (fun y : ℝ => cut (fun j => d j*w j) i + d i*(y-cut w i)) (d i) z := by
    simpa using ((((hasDerivAt_id' z).sub_const (cut w i)).const_mul (d i)).const_add
      (cut (fun j => d j*w j) i))
  apply hv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show z ∈ Ici z from le_rfl)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.2)] with y hy hy'
  exact speed_at hw hp he ⟨hz.1.trans hy,le_of_lt hy'⟩

theorem transport {q b : ℝ} (hd : ∀ i, d i ∈ Icc (-q) b) :
    Phase.Transport (speed w d) b q := by
  have ht : Function.Periodic (speed w d) (2*π) := wrap_period _
  refine ⟨wrap_cont (affine_cont w d) (balance hw hp he),ht,shift_right ht ?_⟩
  intro z hz
  rw [← hp] at hz
  obtain ⟨i,hi⟩ := cover hz
  exact ⟨d i,hd i,speed_right hw hp he hi⟩

end HeunSpectralTrees.Velocity

module
public import HeunSpectralTrees.LowContact.WedgeRim
import Mathlib.Tactic.Linarith

/-! # Convexity after removing the vertex of a half-sector -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


def faces (T : ℂ) := closure (W T) \ {0}
def tilt (T z : ℂ) := ht T z + pos T z

variable {T z : ℂ}

theorem faces_grid (h : T.im ≠ 0) {r t : ℝ} (hr : 0 ≤ r) (ht' : t ∈ time)
    (hn : 0 < r+t) : grid T r t ∈ faces T := by
  refine ⟨grid_closed h hr ht',?_⟩
  change grid T r t ≠ 0
  intro e
  obtain ⟨h₁,h₂⟩ := grid_coord h r t
  rw [e] at h₁ h₂
  simp [ht,pos] at h₁ h₂
  linarith

theorem faces_eq (h : T.im ≠ 0) :
    faces T = closure (W T) ∩ {z | 0 < tilt T z} := by
  have h₁ : Continuous (ht T) := by unfold ht;fun_prop
  have h₂ : Continuous (pos T) := by unfold pos;fun_prop
  ext z
  refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
  · have he : 0 ≤ ht T z := closure_minimal (fun _ h => h.1.le)
      (isClosed_le continuous_const h₁) hz.1
    have he' : 0 ≤ pos T z := closure_minimal (fun _ h => h.2.2.le)
      (isClosed_le continuous_const h₂) hz.1
    change 0 < ht T z + pos T z
    by_contra! e
    have hx : ht T z = 0 := by linarith
    have hy : pos T z = 0 := by linarith
    apply hz.2
    apply Complex.ext
    · simpa [pos,hx] using hy
    simpa [ht,h] using hx
  · intro e
    have he : z=0 := e
    have hh : 0 < tilt T z := hz.2
    simp [he,tilt,ht,pos] at hh

theorem convex_faces (h : T.im ≠ 0) : Convex ℝ (faces T) := by
  rw [faces_eq h]
  refine (convex_W T).closure.inter ?_
  intro x hx y hy a b ha hb he
  have hxy : tilt T (a • x + b • y)=a*tilt T x+b*tilt T y := by
    simp [tilt,pos,ht,Complex.real_smul];ring
  change 0 < tilt T x at hx
  change 0 < tilt T y at hy
  change 0 < tilt T _
  rw [hxy]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)

theorem faces_interior (h : T.im ≠ 0) : interior (faces T) = W T := by
  refine Subset.antisymm ?_ (interior_maximal ?_ (open_W T))
  · exact (interior_mono (show faces T ⊆ closure (W T) from sdiff_subset)).trans
      (interior_closed_W h).subset
  intro z hz
  refine ⟨subset_closure hz,?_⟩
  intro e
  have hh := hz.1
  simp [show z = 0 from e,ht] at hh

end HeunSpectralTrees.LowContact.Hull

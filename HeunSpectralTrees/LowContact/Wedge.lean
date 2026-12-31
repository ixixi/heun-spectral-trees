module
public import HeunSpectralTrees.LowContact.Inset
import Mathlib.Tactic.Linarith

/-! # Coordinates in a half-sector -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set Filter
open scoped Topology


def ht (T z : ℂ) := z.im / T.im

def pos (T z : ℂ) := z.re - ht T z * T.re

def W (T : ℂ) := {z | 0 < ht T z ∧ ht T z < 1 ∧ 0 < pos T z}

def grid (T : ℂ) (u t : ℝ) := (u:ℂ)+t*T

variable {T z : ℂ}

theorem grid_coord (h : T.im ≠ 0) (u t : ℝ) :
    ht T (grid T u t)=t ∧ pos T (grid T u t)=u := by
  have e : ht T (grid T u t)=t := by simp [grid,ht,h]
  exact ⟨e,by rw [pos,e];simp [grid]⟩

theorem open_W (T : ℂ) : IsOpen (W T) := by
  have h : Continuous (ht T) := by unfold ht;fun_prop
  exact (isOpen_lt continuous_const h).inter
    ((isOpen_lt h continuous_const).inter (isOpen_lt continuous_const (show Continuous (pos T) by unfold pos;fun_prop)))

theorem convex_W (T : ℂ) : Convex ℝ (W T) := by
  rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb he
  have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_add]
      exact mul_pos (by linarith) hv
    exact add_pos_of_pos_of_nonneg (mul_pos e hu) (mul_nonneg hb hv.le)
  have eq₁ : ht T (a • x + b • y) = a*ht T x+b*ht T y := by
    simp [ht,Complex.real_smul];ring
  have eq₂ : pos T (a • x + b • y) = a*pos T x+b*pos T y := by
    unfold pos;rw [eq₁];simp [Complex.real_smul];ring
  change 0 < ht _ _ ∧ ht _ _ < 1 ∧ 0 < pos _ _
  rw [eq₁,eq₂]
  refine ⟨h _ _ hx hy,?_,h _ _ hx'' hy''⟩
  linarith [h _ _ (sub_pos.mpr hx') (sub_pos.mpr hy')]

theorem grid_in (h : T.im ≠ 0) {u t : ℝ} (hu : 0 < u) (ht' : t ∈ Ioo (0:ℝ) 1) :
    grid T u t ∈ W T := by
  obtain ⟨h₁,h₂⟩ := grid_coord h u t
  exact ⟨by rw [h₁];exact ht'.1,by rw [h₁];exact ht'.2,by rw [h₂];exact hu⟩

theorem grid_closed (h : T.im ≠ 0) {u t : ℝ} (hu : 0 ≤ u) (ht' : t ∈ Icc (0:ℝ) 1) :
    grid T u t ∈ closure (W T) := by
  have hm : MapsTo (fun p : ℝ × ℝ => grid T p.1 p.2)
      (Ioi 0 ×ˢ Ioo 0 1) (W T) := fun _ hp => grid_in h hp.1 hp.2
  have he := hm.closure_of_continuousOn (by unfold grid;fun_prop)
  rw [closure_prod_eq,closure_Ioi,closure_Ioo zero_ne_one] at he
  exact he (show (u,t) ∈ Ici (0:ℝ) ×ˢ Icc 0 1 from ⟨hu,ht'⟩)

theorem W_nonempty (h : T.im ≠ 0) : (W T).Nonempty :=
  ⟨grid T 1 (1/2),grid_in h one_pos (by norm_num)⟩

theorem interior_closed_W (h : T.im ≠ 0) : interior (closure (W T)) = W T := by
  rw [(convex_W T).interior_closure_eq_interior_of_nonempty_interior (by
    rw [(open_W T).interior_eq];exact W_nonempty h),(open_W T).interior_eq]

end HeunSpectralTrees.LowContact.Hull

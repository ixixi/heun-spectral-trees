module
public import HeunSpectralTrees.LowContact.Homotopy
import Mathlib.Tactic.Linarith

/-! # Local coordinates at the two types of branch point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology


variable {k : ℕ} {H : ℂ → ℂ} {U : Set ℂ} {b : ℂ} {r : ℝ}

structure Covers (k : ℕ) (b : ℂ) (r : ℝ) (U : Set ℂ) (H : ℂ → ℂ) : Prop where
  smooth : ∀ z ∈ U, DifferentiableAt ℂ H z ∧ H z ≠ 0
  covers : ∀ w ∈ ball (0:ℂ) r, w^k+b ∈ U

theorem Covers.diff (h : Covers k b r U H) :
    DifferentiableOn ℂ (fun w => H (w^k+b)) (ball 0 r) := by
  intro w hw
  exact ((h.smooth _ (h.covers _ hw)).1.comp w (f := fun w => w^k+b)
    (by fun_prop)).differentiableWithinAt

def zeroPatch (hk : k ≠ 0) (h : Covers k 0 r U H) : Patch where
  good z y := z ∈ U ∧ y / H z ∈ ball (0:ℂ) r ∧ (y / H z)^k = z
  U := ball 0 r
  opened := isOpen_ball
  convex := convex_ball _ _
  b := 0
  e := k
  ne := hk
  w z y := y / H z
  Y w := (w * H (w^k+0)) * (k * w^(k-1))
  diff := (differentiableOn_id.mul h.diff).mul (by fun_prop)
  maps _ _ hz := hz.2.1
  pow z _ hz := by rw [sub_zero];exact hz.2.2
  cont z y hz _ := continuous_snd.continuousAt.div
    ((h.smooth z hz.1).1.continuousAt.comp continuous_fst.continuousAt) (h.smooth z hz.1).2
  branch _ _ _ e := by rw [e,zero_div]
  pull z y hz _ := by rw [hz.2.2,add_zero,div_mul_cancel₀ _ (h.smooth z hz.1).2]
  regular z y hz hy := div_ne_zero hy (h.smooth z hz.1).2

theorem pole_pull {w y : ℂ} (hk : 2 ≤ k) (hw : y*w=H b) :
    H b * (k * w^(k-2)) = y*(k*w^(k-1)) := by
  rw [show k-1 = k-2+1 by omega,pow_succ,← hw]
  ring

def polePatch (hk : 2 ≤ k) (h : Covers k b r U H) : Patch where
  good z y := z ∈ U ∧ H z / y ∈ ball (0:ℂ) r ∧ (H z / y)^k = z-b
  U := ball 0 r
  opened := isOpen_ball
  convex := convex_ball _ _
  b := b
  e := k
  ne := by omega
  w z y := H z / y
  Y w := H (w^k+b) * (k * w^(k-2))
  diff := h.diff.mul (by fun_prop)
  maps _ _ hz := hz.2.1
  pow _ _ hz := hz.2.2
  cont z y hz hy := ((h.smooth z hz.1).1.continuousAt.comp
    continuous_fst.continuousAt).div continuous_snd.continuousAt hy
  branch _ _ _ e := by rw [e,div_zero]
  pull z y hz hy := by
    rw [hz.2.2,sub_add_cancel]
    exact pole_pull hk (mul_div_cancel₀ _ hy)
  regular z y hz hy := div_ne_zero (h.smooth z hz.1).2 hy

end HeunSpectralTrees.LowContact.Motion

module

public import HeunSpectralTrees.LowContact.StraightMoments
public import HeunSpectralTrees.LowContact.InitialRotation
public import HeunSpectralTrees.LowRadial.MovingContacts

@[expose] public section

/-! # All initial moments in the same sheet -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {A : ℝ → Fin (k+1) → Arm} {X : ℝ → Fin (k+1) → ℂ}
  {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {r : ℝ → ℝ}

theorem arm_rotation {B : Fin (k+1) → Arm} {c : ℂ}
    (he : ∀ j, ∀ s ∈ core, (B j).curve s = tips (regular k) j * (r s:ℂ))
    (hw : ∀ j, ∀ s ∈ core, (B j).weight s = c*phase k (2*j.val))
    (i : Fin (k+1)) (n : ℕ) :
    (B i).moment n = phase k (2*i.val) * tips (regular k) i ^ n * (B 0).moment n := by
  rw [Arm.moment,Arm.eval,Arm.moment,Arm.eval,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [he i s hs,he 0 s hs,hw i s hs,hw 0 s hs,tip_zero,one_mul,
    Fin.val_zero,Nat.cast_zero,mul_zero,phase_zero,mul_one,mul_pow]
  ring

theorem initial_lift (hk : 1 < k) (h : LiftedStar X A V Y)
    (hx : ∀ j, X 0 j = Complex.exp (regular k j))
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (hs : ∀ j, ∀ s ∈ core, (A 0 j).curve s = X 0 j * (r s:ℂ))
    {c : ℂ} (hw : ∀ j, ∀ s ∈ core, V 0 j s * Y 0 j s = c * phase k (2*j.val)) :
    ∃ C : ℂ, C ≠ 0 ∧ Matches none (A 0) (regular k) C := by
  have h₀ : (0:ℝ) ∈ unit := left_mem_Icc.mpr zero_le_one
  have hx' : X 0 = tips (regular k) := funext hx
  have he j (s) (hs' : s ∈ core) : (A 0 j).curve s = tips (regular k) j * (r s:ℂ) := by
    rw [hs _ _ hs',hx']
  have hw' j s (h' : s ∈ core) := (h.weight 0 h₀ j s h').trans (hw j s h')
  have ha := lifted_flow h h₀ 0
  rw [hx',tip_zero] at ha
  obtain ⟨C,hn,hC⟩ := straight_moments hk ha hc hp (fun s hs' => by
    change (A 0 0).curve s = _
    rw [he _ _ hs',tip_zero,one_mul])
  refine ⟨C,hn,fun n i => ?_⟩
  have hmid := hC n
  rw [lifted_value h h₀] at hmid
  simp only [Acts,radialVector,arm_rotation he hw' i n,hmid,moment_rotation hk i n]
  ring

theorem matches_initial {ℓ : Fin (k+1) → ℝ} {g : ℝ → Fin (k+1) → ℝ → ℂ}
    (h : MovingAxes ℓ X g) (he : ∀ t ∈ unit, ∀ j, (A t j).curve = g t j)
    (hl : LiftedStar X A (fun t j => deriv (g t j))
      (fun t j s => MovingAxes.speedWeight ℓ t j / deriv (g t j) s))
    (hx : ∀ j, X 0 j = Complex.exp (regular k j))
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (hs : ∀ j, ∀ s ∈ core, g 0 j s = X 0 j * (r s:ℂ)) :
    ∃ C : ℂ, C ≠ 0 ∧ Matches none (A 0) (regular k) C := by
  have h₀ : (0:ℝ) ∈ unit := left_mem_Icc.mpr zero_le_one
  refine initial_lift h.order hl hx hc hp (fun j s hh => ?_)
    (c := commonRotation k (lengthScale ℓ 0)) (fun j s hh => ?_)
  · rw [he _ h₀,hs j _ hh]
  · simpa using h.product 0 h₀ j s hh

end Broken
end HeunSpectralTrees.LowContact.Motion

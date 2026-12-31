module

public import HeunSpectralTrees.Main.RayExact
public import HeunSpectralTrees.Geometry.Separation
public import HeunSpectralTrees.Geometry.DirectionEquality
public import HeunSpectralTrees.Geometry.RaySum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Lifting the quantized initial angles -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped Real
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {a b : ℝ}

def Starts (γ : ℝ → ℂ) (t : ℂ) (a : ℝ) : Prop :=
  Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 (phase a))

theorem phase_turn (a : ℝ) : phase (a+2*π) = phase a := by
  rw [phase_add, two_mul, phase_add, phase_pi]
  ring

theorem Starts.turn (h : Starts γ t a) : Starts γ t (a+2*π) := by
  unfold Starts
  rw [phase_turn]
  exact h

theorem starts_arg (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ∃ a ∈ Ioc (-π) π, Starts γ t a := by
  obtain ⟨d,hd',h,_⟩ := hγ.exists_direction hk hd hQ hm hq
  have hn := norm_departureDirection hq hd'
  refine ⟨d.arg,⟨neg_pi_lt_arg _,arg_le_pi _⟩,?_⟩
  unfold Starts
  rw [phase_arg (norm_ne_zero_iff.mp (by rw [hn];exact one_ne_zero)),
    unitDirection,hn,ofReal_one,div_one]
  exact h

theorem starts_after (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hne : γ ≠ δ) (ha : Starts γ t a) :
    ∃ b, b-a ∈ Ioo 0 (2*π) ∧ Starts δ t b := by
  obtain ⟨d,hd',h,_⟩ := hδ.exists_direction hk hd hQ hm hq
  have hn := norm_departureDirection hq hd'
  let u := -(d / phase a)
  have hu : ‖u‖ = 1 := by simp [u,hn,phase_one]
  have hb : Starts δ t (a+(π+u.arg)) := by
    unfold Starts
    rw [phase_add,phase_add,phase_pi,
      phase_arg (norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)),
      unitDirection,hu,ofReal_one,div_one,
      show phase a * (-1 * u) = d by unfold u;field_simp [phase_ne]]
    exact h
  refine ⟨_,⟨by linarith [neg_pi_lt_arg u],?_⟩,hb⟩
  by_contra! hh
  have e : a+(π+u.arg) = a+2*π := by linarith [arg_le_pi u]
  unfold Starts at hb
  rw [e,phase_turn] at hb
  exact hne (hγ.eq_of_direction hδ hk hd hQ hm hq ha hb)

theorem starts_power (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (ha : Starts γ t a) :
    phase a ^ (k+1) = Q.eval t / (‖Q.eval t‖:ℂ) := by
  obtain ⟨_,hd',h,_⟩ := hγ.exists_direction hk hd hQ hm hq
  rw [tendsto_nhds_unique ha h]
  exact mem_departureDirections.mp hd'

theorem discrete_gap (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : Starts γ t a) (hb : Starts δ t b) (hab : b-a ∈ Ioo 0 (2*π)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ coneExponent k * (b-a) = 2*m*(π/k) := by
  have hx : phase (((k+1:ℕ):ℝ)*(b-a)) = 1 := by
    rw [phase_nat_mul,phase_sub,div_pow,starts_power hδ hk hd hQ hm hq hb,
      starts_power hγ hk hd hQ hm hq ha,div_self (div_ne_zero hq
        (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)))]
  have h1 := hab.1
  have h2 := hab.2
  unfold phase at hx
  obtain ⟨m,he⟩ := (exp_eq_one_iff_of_im_nonneg (by simp;positivity)).mp hx
  have hh : ((k+1:ℕ):ℝ)*(b-a) = m*(2*π) := by
    simpa using congrArg Complex.im he
  have hp : (0:ℝ) < m := pos_of_mul_pos_left (by rw [← hh];positivity) (by positivity)
  have hu : (m:ℝ) < ((k+1:ℕ):ℝ) :=
    (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2*π)).mp (by
      rw [← hh];exact mul_lt_mul_of_pos_left h2 (by positivity))
  refine ⟨m,by exact_mod_cast hp,Nat.le_of_lt_succ (by exact_mod_cast hu),?_⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold coneExponent
  push_cast at hh
  field_simp
  linarith

end HeunSpectralTrees.Energy

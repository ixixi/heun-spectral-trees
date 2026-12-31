module

public import HeunSpectralTrees.Selection.SectorIncidence
public import HeunSpectralTrees.Geometry.AngularLimit
public import HeunSpectralTrees.Geometry.HalfPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Variation of the angular displacement when its center moves
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z w : ℂ} {γ : ℝ → ℂ} {d : ℝ}

def turnValue (γ : ℝ → ℂ) (w : ℂ) := Classical.epsilon (RayTurn γ w)

theorem turnValue_eq (h : RayTurn γ w d) : turnValue γ w = d :=
  RayTurn.unique (Classical.epsilon_spec (show ∃ r, RayTurn γ w r from ⟨d,h⟩)) h

theorem turnValue_spec (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    RayTurn γ w (turnValue γ w) :=
  Classical.epsilon_spec (hγ.exists_rayTurn hk hd hQ hm (fun s e ↦ hw ⟨s,e⟩))

theorem turnValue_near (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    ∀ᶠ z in 𝓝 w, turnValue γ z = turnValue γ w -
      (1 + (w-z)/(t-w)).arg := by
  obtain ⟨A,hA,hf,hlim⟩ := turnValue_spec hγ hk hd hQ hm hw
  obtain ⟨c,hc,h⟩ := ray_moment_bound hγ hk hd hQ hm hw
  have hn (s : ℝ) : γ s - w ≠ 0 := sub_ne_zero.mpr fun he ↦ hw ⟨s,he⟩
  filter_upwards [ball_mem_nhds w hc] with z hz
  let u := fun s ↦ 1 + (w-z)/(γ s-w)
  have hu (s) (hs : s ∈ Ici (0:ℝ)) : u s ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hn s)),← dist_eq_norm,dist_comm]
    exact (mem_ball.mp hz).trans_le ((h s hs).trans (mul_le_of_le_one_right
      (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))))
  have huc : Continuous u :=
    continuous_const.add (continuous_const.div (hγ.2.1.sub continuous_const) hn)
  have harg := Complex.continuousOn_arg.comp huc.continuousOn hu
  have hgw : Tendsto (fun s ↦ ‖γ s-w‖) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [(hγ.escape hk hd hQ hm).eventually (eventually_ge_atTop (b+‖w‖))] with s hs
    exact (le_sub_iff_add_le.mpr hs).trans (norm_sub_norm_le _ _)
  have ht : Tendsto (fun s ↦ (w-z)/(γ s-w)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div] using hgw.const_div_atTop ‖w-z‖
  have hu' : Tendsto u atTop (𝓝 1) := by simpa only [add_zero] using ht.const_add 1
  apply turnValue_eq
  refine ⟨fun s ↦ A s + (u s).arg,hA.add harg,?_,?_⟩
  · intro s hs
    change unitDirection (γ s-z) = phase _
    rw [phase_add,phase_arg (Complex.slitPlane_ne_zero (hu s hs)),
      show phase (A s) = unitDirection (γ s-w) from (hf s hs).symm,← unitDirection_mul]
    congr 1
    dsimp only [u]
    rw [mul_add,mul_one,mul_div_cancel₀ _ (hn s)]
    ring
  · have ha := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hu'
    rw [Complex.arg_one] at ha
    have h₀ : u 0 = 1+(w-z)/(t-w) := by unfold u; rw [hγ.1 _ le_rfl]
    dsimp only
    rw [h₀,show A 0 + (1+(w-z)/(t-w)).arg + (turnValue γ w - (1+(w-z)/(t-w)).arg) =
      A 0 + turnValue γ w + 0 by ring]
    exact hlim.add ha

end HeunSpectralTrees.Selection

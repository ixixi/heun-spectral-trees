module

public import HeunSpectralTrees.Geometry.TipSide
public import HeunSpectralTrees.Geometry.UniqueDirection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shrinking sectors about a fixed direction -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

def towardAngle (θ : ℝ) : Filter ℂ := 𝓝[≠] 0 ⊓ comap unitDirection (𝓝 (phase θ))

theorem towardAngle_iff {θ : ℝ} :
    Tendsto u l (towardAngle θ) ↔
      Tendsto u l (𝓝[≠] 0) ∧ Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ)) := by
  simp only [towardAngle,tendsto_inf,tendsto_comap_iff,Function.comp_def]

theorem polar_direction {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    unitDirection ((x:ℂ)*phase θ) = phase θ := by
  rw [unitDirection,norm_polar hx,mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem polar_limit {x y : ι → ℝ} {θ : ℝ}
    (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 θ)) :
    Tendsto (fun i => (x i:ℂ)*phase (y i)) l (towardAngle θ) := by
  have h₁ := (continuous_phase.tendsto _).comp hy
  have h₂ := ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_nhds_of_tendsto_nhdsWithin hx)).mul h₁
  rw [Complex.ofReal_zero,zero_mul] at h₂
  rw [towardAngle_iff]
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨h₂,?_⟩,h₁.congr' ?_⟩
  · filter_upwards [hx.eventually self_mem_nhdsWithin] with i hi
    exact norm_pos_iff.mp (by rw [norm_polar hi]; exact hi)
  · filter_upwards [hx.eventually self_mem_nhdsWithin] with i hi
    exact (polar_direction hi _).symm

theorem sector_extract {θ : ℝ} {p : ℂ → Prop} (h : ∀ᶠ b in towardAngle θ, p b) :
    ∃ r > 0, ∀ x ∈ Ioo (0:ℝ) r, ∀ τ ∈ Icc (-r) r, p ((x:ℂ)*phase (θ+τ)) := by
  have hτ : Tendsto (fun p : ℝ × ℝ => θ+p.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 θ) := by
    simpa using (tendsto_snd :
      Tendsto Prod.snd (𝓝[>] (0:ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 (0:ℝ))).const_add θ
  obtain ⟨X,hX,T,hT,hsub⟩ := mem_prod_iff.mp ((polar_limit tendsto_fst hτ).eventually h)
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hX
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min ha hb)
  refine ⟨r,hr,fun x hx τ ht => hsub (a := (x,τ)) ⟨ha' ⟨hx.1,hx.2.trans (lt_min_iff.mp hr').1⟩,hb' ?_⟩⟩
  rw [mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr ht).trans_lt (lt_min_iff.mp hr').2

theorem continuousAt_initial {G : ℂ → ℝ → ℂ} (H : RootInput k m Q P ξ)
    {z : ℂ} (hg : ∀ t, IsShortestRay k Q t (G t)) (hq : Q.eval z ≠ 0) (hn : ¬ IsTie k Q z) :
    ContinuousAt (fun t => initialDirection t (G t)) z := by
  let c := fun t => departureCoefficient k t (G t)
  have hc : ContinuousAt c z := continuousAt_coefficient H.hk H.hd H.hQ H.hM hg hq hn
  have hb (t : ℂ) (ht : Q.eval t ≠ 0) :
      c t ≠ 0 ∧ initialDirection t (G t) = unitDirection (c t) := by
    obtain ⟨b,hb,_,hlim⟩ := (hg t).departure_coefficient H.hk H.hd H.hQ H.hM ht
    have hlim' : Tendsto (scaledPosition k t (G t)) (𝓝[>] 0) (𝓝 b) := hlim
    have hdir := (hg t).direction_limits H.hk H.hd H.hQ H.hM ht hb hlim'
    unfold c departureCoefficient initialDirection
    rw [hlim'.limUnder_eq,hdir.1.limUnder_eq]
    exact ⟨hb,rfl⟩
  apply (hc.div (Complex.continuous_ofReal.continuousAt.comp hc.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hb z hq).1))).congr_of_eventuallyEq
  filter_upwards [Q.continuous.continuousAt.eventually_ne hq] with t ht
  exact (hb t ht).2

end HeunSpectralTrees.Geometry

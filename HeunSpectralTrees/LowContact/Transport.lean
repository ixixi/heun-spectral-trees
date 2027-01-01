module

public import HeunSpectralTrees.LowContact.NearbyArcs
public import HeunSpectralTrees.LowContact.BentFollows
public import HeunSpectralTrees.LowContact.Concurrence

@[expose] public section

/-! # The polynomial transport identity for a moving star -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {arms : ℝ → Fin (k+1) → Arm}
  {V Y : ℝ → Fin (k+1) → ℝ → ℂ}

/-- Every degree is allowed. The neighborhood depends on the initial time
and the degree of the motion, but works for all arms and all moments. -/
theorem star_transport (hk : 2 ≤ k) (hX : ContinuousOn X unit)
    (hi : ∀ t ∈ unit, Function.Injective (X t))
    (hz : ∀ t ∈ unit, ∀ j, X t j ≠ 0)
    (h : LiftedStar X arms V Y) : StarTransport X arms := by
  intro t ht d
  let S : Set (ℝ × (Fin (d+1) → ℂ)) := {p | ∀ j, move p.2 (X t j) = X p.1 j}
  let L := ((𝓝[unit] t) ×ˢ (𝓝 (0 : Fin (d+1) → ℂ))) ⊓ 𝓟 S
  have h₁ : Tendsto Prod.fst L (𝓝[unit] t) := tendsto_fst.mono_left inf_le_left
  have h₂ : Tendsto Prod.snd L (𝓝 0) := tendsto_snd.mono_left inf_le_left
  have h₃ : ∀ᶠ p in L, ∀ j, move p.2 (X t j) = X p.1 j :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hp => hp)
  apply (eventually_inf_principal (s := S)).mp
  apply eventually_all.mpr
  intro j
  have he := nearby_arcs hk ((hX t ht).tendsto.comp h₁) (hz _ ht) (hi _ ht)
    (lifted_flow h ht j) (original_follows h ht j h₁)
    (bend_follows (by omega) (lifted_flow h ht j) h₂ h₃)
  filter_upwards [he,h₁.eventually eventually_mem_nhdsWithin] with p hp hp' n
  exact (lifted_value h hp' j n).symm.trans ((hp n).trans (bend_value h ht j n))

/-- In particular, a homotopy on one fixed cover preserves its moments. -/
theorem fixed_homotopy {x : Fin (k+1) → ℂ} (hk : 2 ≤ k)
    (hi : Function.Injective x) (hz : ∀ j, x j ≠ 0)
    (h : LiftedStar (fun _ => x) arms V Y)
    (j : Fin (k+1)) (n : ℕ) :
    (arms 0 j).moment n = (arms 1 j).moment n := by
  have hm := star_transport hk continuousOn_const (fun _ _ => hi) (fun _ _ => hz) h
  refine isPreconnected_Icc.induction₂ (s := unit)
    (fun t u => (arms t j).moment n=(arms u j).moment n) ?_
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro t ht
  have he : Tendsto (fun u => (u,(0 : Fin (0+1) → ℂ))) (𝓝[unit] t) (𝓝[unit] t ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [he.eventually (hm t ht 0)] with u hu
  simpa only [transported,zero_change,zero_move,one_mul,Arm.moment] using
    (hu (fun i => zero_move _) j n).symm

end HeunSpectralTrees.LowContact.Motion

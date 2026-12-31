module

public import HeunSpectralTrees.Main.CornerCover
import Mathlib.Tactic.Linarith

/-! # Nonroot vertices have one analytic half-arc per minimizing ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

set_option maxHeartbeats 600000 in
theorem nonroot_chart (hk : 3 ≤ k) (hf : FullOrientation k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ht : Q.eval t ≠ 0) (hu : IsTie k Q t) :
    ∃ d r z θ, ArmChart k Q t d r z θ ∧ d = Nat.card (LocalRay k Q t) := by
  have hk' : 0 < k := by omega
  have : Finite (LocalRay k Q t) := (shortestRay_count hk' hd hQ hm ht).2.1
  obtain ⟨F,hF⟩ := exists_sideField hk' hd hQ hm ht
  obtain ⟨hr,hs⟩ := corner_regular hk hf hd hQ hm ht hF.analytic hF.value hF.variation
  obtain ⟨d,σ,θ,hl⟩ := outgoing_list hk hd hQ hm ht hu
  have hw (i : Fin d) := (hs _ _).mpr (hl.ordered i)
  choose z h₀ hz he using fun i ↦ hF.shape hk' hd hQ hm ht hr (hw i)
  have hc (i : Fin d) : Tendsto (z i) (𝓝 0) (𝓝 t) :=
    h₀ i ▸ (hz i).self_of_nhds.1.continuousAt.tendsto
  let P (x : ℂ) := ∀ i j u v, IsSide F t i j → IsSide F t u v →
    OnHalf F t i j x → OnHalf F t u v x → i = u
  have hp : ∀ᶠ x in 𝓝 t, P x := hr.unique_side hF.height
  have hh : ∀ᶠ u in 𝓝 0, ∀ i, FollowsSide F (σ i) (σ (nextFin i)) (z i) u ∧
      P (z i u) ∧ u < exitAngle (σ i) (σ (nextFin i)) :=
    eventually_all.mpr fun i ↦ (hz i).and (((hc i).eventually hp).and
      (gt_mem_nhds (angle_bound hk hd hQ hm (hl.ordered i).1).1))
  obtain ⟨r,hpos,hh'⟩ := Metric.eventually_nhds_iff.mp hh
  have hn (u : ℝ) (hu : u ∈ Ico (0:ℝ) r) := hh' (y := u)
    (by simpa [Real.dist_eq,abs_of_nonneg hu.1] using hu.2)
  have hr' := half_lt_self hpos
  have hc' (u : ℝ) (hu : u ∈ Ico (0:ℝ) (r/2)) := hn u ⟨hu.1,hu.2.trans hr'⟩
  refine ⟨d,r/2,z,θ,⟨lt_trans zero_lt_one hl.many,half_pos hpos,h₀,?_,?_,?_,?_,?_,?_⟩,
      by simpa using Nat.card_congr σ⟩
  · exact fun i u hu ↦ (hc' _ hu i).1.1.continuousAt.continuousWithinAt
  · exact fun i u hu ↦ (hc' _ (Ioo_subset_Ico_self hu) i).1.1
  · exact fun i u hu v hv he ↦ (hc' _ hu i).1.injective (hc' _ hv i).1 he
  · intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have hu' := hc' _ (Ioo_subset_Ico_self hu) i
    have hv' := hc' _ (Ioo_subset_Ico_self hv) j
    exact hij (σ.injective (hu'.2.1 _ _ _ _ (hw i) (hw j) (hu'.1.on_half hu.1)
      (he ▸ hv'.1.on_half hv.1)))
  · exact fun _ hs' ↦ nonroot_side_cover hF hk' hd hQ hm ht hr hs hl he hs'.1
  intro i
  choose! γ δ hγ hδ using fun u (hu : u ∈ Ioo (0:ℝ) (r/2)) ↦
    (hc' _ (Ioo_subset_Ico_self hu) i).1.2.2 hu.1
  refine ⟨γ,δ,hγ,fun g hg ↦ Or.inl ?_⟩
  rw [hl.angle]
  refine FollowsSide.gap (hn (r/2) ⟨(half_pos hpos).le,hr'⟩ i).2.2.le
    (angle_bound hk hd hQ hm (hl.ordered i).1).2 (half_pos hpos) g ?_
  exact fun u hu ↦ ⟨(hg u hu).1, (hg u hu).2.trans (hδ u hu).symm⟩

end HeunSpectralTrees.Planar

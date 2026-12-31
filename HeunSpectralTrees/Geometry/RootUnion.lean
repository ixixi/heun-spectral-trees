module

public import HeunSpectralTrees.Geometry.RootArm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation and local coverage of all the arms -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

variable {θ ε R x : ℝ} {F G₀ : ℂ}

variable {rs : Fin d → ℝ} {z : Fin d → ℝ → ℂ}

theorem root_radius (ho : TipOrder k Q ξ d Γ α β)
    (hz : ∀ i, RootArm k Q ξ (tipMiddle α i) (rs i)
      (turnLift d β (i.val+1) - turnLift d β i.val) (z i)) :
    ∃ r > 0, ∀ x ∈ Ioo (0:ℝ) r, (∀ i, x < rs i) ∧ Function.Injective (fun i => z i x) := by
  apply mem_nhdsGT_iff_exists_Ioo_subset.mp
  change ∀ᶠ x in 𝓝[>] 0, (∀ i, x < rs i) ∧ Function.Injective (fun i => z i x)
  have h₁ : ∀ᶠ x in 𝓝[>] 0, ∀ i, x < rs i :=
    eventually_all.mpr fun i => Eventually.mono (show ∀ᶠ x in 𝓝[>] 0,
      x ∈ Ioo 0 (rs i) from Ioo_mem_nhdsGT (hz i).radius) fun _ h => h.2
  have h₂ : ∀ᶠ x in 𝓝[>] 0, ∀ i j, z i x = z j x → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hn := fun he => h (ho.departures.midpoints he)
    have h₃ := (towardAngle_iff.mp (hz i).direction).2
    have h₄ := (towardAngle_iff.mp (hz j).direction).2
    filter_upwards [(h₃.sub h₄).eventually_ne (sub_ne_zero.mpr hn)] with x hx he
    exact (hx (sub_eq_zero.mpr (congrArg unitDirection he))).elim
  exact h₁.and (h₂.mono fun _ hi _ _ he => hi _ _ he)

theorem RootInput.cover (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (hz : ∀ i, RootArm k Q ξ (tipMiddle α i) (rs i)
      (turnLift d β (i.val+1) - turnLift d β i.val) (z i)) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ w in 𝓝 ξ, w ∈ spectralTree k Q → w ≠ ξ →
      ∃ i, w ∈ (fun x => ξ + z i x) '' Ioo (0:ℝ) s := by
  have h₁ := H.tie_cover ho (fun i b => IsTie k Q (ξ+b) → z i ‖b‖ = b)
    fun i L hb hv => ((towardAngle_iff.mpr ⟨hb,hv⟩).eventually (hz i).cover)
  have h₂ := collision_off_root (u := id) H.h H.hp
    (tendsto_id : Tendsto id (𝓝[≠] (0:ℂ)) _)
  have h₃ : Tendsto (fun w => w-ξ) (𝓝 ξ) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 ξ) _).sub_const ξ
  filter_upwards [h₃.eventually (eventually_nhdsWithin_iff.mp (h₁.and h₂)),
    h₃.eventually (ball_mem_nhds (0:ℂ) hs)] with w hw hs' ht hn
  specialize hw (sub_ne_zero.mpr hn)
  simp only [id_eq,add_sub_cancel] at hw
  have htie : IsTie k Q w := by
    rcases ht with ht|ht
    · exact (hw.2 ((mem_roots H.hQ.ne_zero).mp (Multiset.mem_toFinset.mp ht))).elim
    · exact ht.2
  obtain ⟨i,hi⟩ := hw.1 htie
  refine ⟨i,‖w-ξ‖,⟨norm_pos_iff.mpr (sub_ne_zero.mpr hn),?_⟩,?_⟩
  · simpa only [mem_ball,dist_zero_right] using hs'
  · exact (congrArg (ξ+·) (hi htie)).trans (add_sub_cancel _ _)

end HeunSpectralTrees.Geometry

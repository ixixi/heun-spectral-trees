module

public import HeunSpectralTrees.Geometry.Intermediate
public import HeunSpectralTrees.Geometry.Branch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching two limits by a finite power equation -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {ι : Type*} {l : Filter ι} {σ : ι → ℝ} {F : ι → ℝ → ℂ}
    {n : ℕ} {a b c : ℂ} {f g : ℝ → ℂ}

theorem power_separator (hn : 0 < n) (c : ℂ) (hab : a ≠ b) :
    ∃ r ∈ Ioo 0 (dist b a), ∀ᶠ z in 𝓝 c, ∀ x : ℂ, x^n=z → dist x a ≠ r := by
  have hfin := (nthRootsFinset n c).finite_toSet.image (fun x => dist x a)
  obtain ⟨r,hr,h⟩ :=
    (Set.Ioo_infinite (dist_pos.mpr hab.symm)).exists_notMem_finite hfin
  let T := (fun x : ℂ => x^n) '' sphere a r
  have hc : IsClosed T := ((isCompact_sphere a r).image (continuous_id.pow n)).isClosed
  have hn' : c ∈ Tᶜ := by
    rintro ⟨x,hx,he⟩
    exact h ⟨x,(mem_nthRootsFinset hn _).mpr he,mem_sphere.mp hx⟩
  refine ⟨r,hr,?_⟩
  filter_upwards [hc.isOpen_compl.mem_nhds hn'] with z hz x hx hxa
  exact hz ⟨x,mem_sphere.mpr hxa,hx⟩

/-- Across every annular interval the radial projection is continuous.
If its power has a joint limit, the two iterated limits must agree. -/
theorem match_intermediate [l.NeBot] (hn : 0 < n)
    (hσ : ∀ᶠ i in l, 0 < σ i) (h₀ : Tendsto σ l (𝓝 0))
    (hc : ∀ᶠ i in l, ContinuousOn (F i) (Ioi 0))
    (hp : Tendsto (fun p => F p.1 p.2 ^ n) (intermediate l σ) (𝓝 c))
    (hf : ∀ s > (0:ℝ), Tendsto (fun i => F i s) l (𝓝 (f s)))
    (hg : ∀ M > (0:ℝ), Tendsto (fun i => F i (σ i*M)) l (𝓝 (g M)))
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) :
    a = b := by
  by_contra hab
  obtain ⟨r,⟨hr,hr'⟩,hs⟩ := power_separator hn c hab
  obtain ⟨N,hN,R,hR,h₁⟩ := intermediate_window hσ (hp.eventually hs)
  obtain ⟨M,hM,h₂⟩ := ((eventually_ge_atTop N).and
    ((hb.dist tendsto_const_nhds).eventually (lt_mem_nhds hr'))).exists
  obtain ⟨s,⟨hs₀,hsR⟩,h₃⟩ := (Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc 0 R from Ioc_mem_nhdsGT hR)
    (Metric.tendsto_nhds.mp ha r hr)).exists
  have hM₀ := hN.trans_le hM
  have h₄ := h₀.mul_const M
  rw [zero_mul] at h₄
  obtain ⟨i,hi,hσ',h₁',h₂',h₃',h₄'⟩ :=
    (hc.and (hσ.and (h₁.and (((hg M hM₀).dist tendsto_const_nhds).eventually
      (lt_mem_nhds h₂) |>.and ((((hf s hs₀).dist tendsto_const_nhds).eventually
      (gt_mem_nhds h₃)).and (h₄.eventually (gt_mem_nhds hs₀))))))).exists
  have h₅ : ContinuousOn (fun t => dist (F i t) a) (Icc (σ i*M) s) :=
    fun t ht => ((hi.mono (show Icc (σ i*M) s ⊆ Ioi 0 from fun _ h => (mul_pos hσ' hM₀).trans_le h.1)) t ht).tendsto.dist (tendsto_const_nhds (x := a))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' h₄'.le h₅ ⟨h₃'.le,h₂'.le⟩
  exact h₁' t ⟨(mul_le_mul_of_nonneg_left hM hσ'.le).trans ht.1,ht.2.trans hsR⟩ _ rfl he

end HeunSpectralTrees.Geometry

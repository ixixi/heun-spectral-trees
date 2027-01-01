module

public import HeunSpectralTrees.Finite.PhysicalDirection
public import HeunSpectralTrees.Finite.PhysicalChain
public import HeunSpectralTrees.LowRadial.TipHull

@[expose] public section

/-! # The common phase of the axes and the interior point of the tip hull -/

namespace HeunSpectralTrees.Finite.Cycle

open Geometry High.Strip LowContact.Hull LowRadial Filter Set Topology Real

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
  (d : Cycle Γ)

def tips (i : Fin (k+1)) := d.axis i 1

theorem from_zero (h : Fan X Γ) (i : Fin (k+1)) : d.axis i 0 = 0 := by
  simp [axis,((d i).zero (h.adjacent i)).1]

theorem directions (h : Fan X Γ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, Tendsto (fun s => unitDirection (d.axis i s)) (𝓝[>] 0)
      (𝓝 (c*phase (2*π*i.val/(k+1)))) := by
  obtain ⟨a,ha⟩ := h.starts
  refine ⟨phase (a+π/k*(1/High.P k)),phase_one _,?_⟩
  intro i
  let T := sectorTip k (widths Γ i)
  let V := H k (radii Γ i)
  have hu : 0 < T.im := sector_angle h.order (h.widths_pos i)
  have hn : T ≠ 0 := fun e => hu.ne' (by rw [e,Complex.zero_im])
  have he : W T = V := sector_shape h.order (h.widths_pos i)
  have hr : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (s:ℂ)*(1:ℂ) ∈ closure V \ {0} := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mul_one,← he]
    exact ⟨W_real hu.ne' hs.le,Complex.ofReal_ne_zero.mpr hs.ne'⟩
  have ht : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (s:ℂ)*T ∈ closure V \ {0} := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with s hs
    exact ⟨edge_closed hu.ne' he (Ioc_subset_Icc_self hs),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.1.ne') hn⟩
  obtain ⟨G,hG,hg⟩ := (d i).first.ends.apex
  have h₁ := segment_direction h.pos hG hg one_ne_zero hr
  have h₂ := segment_direction h.pos hG hg hn ht
  have hh : unitDirection (deriv G 0) = phase (a+i.val*(2*π/((k:ℝ)+1))) := by
    simp only [Complex.arg_one,zero_mul,phase,Complex.ofReal_zero,Complex.exp_zero,mul_one] at h₁
    refine tendsto_nhds_unique h₁ ((ha i).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [sub_zero,(d i).lower s hs.le]
    rfl
  have ht' : T.arg = π/k := by
    unfold T sectorTip
    rw [Complex.arg_real_mul _ (axisLength_pos h.order (h.widths_pos i)),Complex.arg_exp_mul_I,toIocMod_eq_self]
    have hn : (1:ℝ) < k := by exact_mod_cast h.order
    have hp : 0 < π/k := by have := h.pos; positivity
    constructor <;> linarith [div_lt_self pi_pos hn]
  rw [ht',hh,← phase_add,show a+i.val*(2*π/((k:ℝ)+1))+π/k*(1/High.P k) =
    a+π/k*(1/High.P k)+2*π*i.val/(k+1) by ring,phase_add] at h₂
  exact h₂

theorem hull (h : Fan X Γ) :
    axisUnion d.axis ⊆ convexHull ℝ (range d.tips) ∧
      (0:ℂ) ∈ interior (convexHull ℝ (range d.tips)) := by
  obtain ⟨c,hc,hd⟩ := d.directions h
  exact tip_hull (d.separated h) (d.from_zero h) (fun _ => rfl) hc hd

end
end HeunSpectralTrees.Finite.Cycle

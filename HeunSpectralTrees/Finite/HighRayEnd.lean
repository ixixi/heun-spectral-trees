module

public import HeunSpectralTrees.Finite.HighRelativeEnd
public import HeunSpectralTrees.Finite.HighDeveloping

@[expose] public section

/-! # A relative estimate and seam values give the full strip limits -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {e : Equiv.Perm (Fin (k+1))}
    {f : StripField k} {G : ℝ → ℝ → ℂ} {a c : ℂ} {l : Filter ℝ}

theorem SectorMap.ray_limit (h : SectorMap x e a f G) (hf : Cauchy x f)
    (he : RelativeEnd x f l) (h₀ : Tendsto (fun t => G t 0) l (𝓝 c)) :
    StripLimit x f e a l c := by
  have hl := Metric.tendstoUniformlyOn_iff.mp (h.spun_limit hf he h₀)
  refine ⟨?_,?_⟩
  · intro ε hε
    filter_upwards [hl ε hε] with t ht i φ hφ
    have hv := ht (theta x e i φ t) (theta_range x e t i hφ)
    rw [dist_spun,h.value i t φ hφ] at hv
    exact hv
  intro ε hε
  have hp : 0 < ‖c‖+1 := by positivity
  filter_upwards [hl 1 zero_lt_one,he (ε/(‖c‖+1)) (by positivity)] with t ht hte i φ hφ
  have hφ' := Ioo_subset_Icc_self hφ
  have hv := ht _ (theta_range x e t i hφ')
  have hh := (norm_sub_norm_le (spun G t (theta x e i φ t)) c)
  rw [norm_sub_rev,← dist_eq_norm,norm_spun,h.value i t φ hφ'] at hh
  have hu : ‖(↑(exp t):ℂ)*a*f (e i) (x.s t) φ‖ < ‖c‖+1 := by linarith only [hh,hv]
  have hm := mul_le_mul_of_nonneg_left (hte (e i) φ hφ) (norm_nonneg ((↑(exp t):ℂ)*a))
  rw [mul_left_comm _ (ε/_)] at hm
  rw [norm_mul ((↑(exp t):ℂ)*a)] at hu ⊢
  exact hm.trans_lt (by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left hu hε)

theorem Developing.strip_limit {r : Radii k} {Γ : Fin (k+1) → ℝ → ℂ} {v : ℂ}
    (d : Developing r Γ v) (he : RelativeEnd r.sectors.clock (r.pullback d.F) l)
    (i : Fin (k+1)) (h₀ : Tendsto (fun t => (↑(exp t):ℂ)*frames k a i*
      (1/(Γ (i+1) (r.sectors.clock.s t)-v))) l (𝓝 c)) :
    StripLimit r.sectors.clock (r.pullback d.F) (order i) (frames k a i) l c := by
  obtain ⟨G,hG⟩ := r.sector_map d.analytic d.matching i (frames k a i)
  refine hG.ray_limit (d.analytic.cauchy r) he (h₀.congr' (Eventually.of_forall fun t => ?_))
  have h := hG.value 0 t 0 (left_mem_Icc.mpr (by positivity))
  rw [theta_start,order_first,d.starts _ _ (r.sectors.clock.hs _)] at h
  exact h.symm

end
end HeunSpectralTrees.Finite.High

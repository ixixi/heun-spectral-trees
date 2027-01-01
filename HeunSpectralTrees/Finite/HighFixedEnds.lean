module

public import HeunSpectralTrees.Finite.HighLimitAngle
public import HeunSpectralTrees.Finite.HighAtlas

@[expose] public section

/-! # Fixed limiting angles and the first derivative of each strip function -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {e : Equiv.Perm (Fin (k+1))}
    {f : StripField k} {a c : ℂ} {L : Filter ℝ} {d : Fin (k+1) → ℝ}

def ModelEnd (x : Sectors k) (d : Fin (k+1) → ℝ) (f : StripField k)
    (e : Equiv.Perm (Fin (k+1))) (a : ℂ) (L : Filter ℝ) (c : ℂ) : Prop :=
  ∀ i, TendstoUniformlyOn (fun t φ => (↑(exp t):ℂ)*a*f (e i) (x.s t) φ)
      (fun φ => c*phaseFactor (-1) (limitingAngle e d i φ)) L (Icc 0 (2*π/k)) ∧
    TendstoUniformlyOn (fun t φ => (↑(exp t):ℂ)*a*jet x f (e i) t φ)
      (fun φ => -(c*phaseFactor (-1) (limitingAngle e d i φ))) L (Ioo 0 (2*π/k))

theorem ModelEnd.strip (h : ModelEnd x d f e a L c)
    (hd : ∀ i, Tendsto (Phase.width x i) L (𝓝 (d i))) :
    StripLimit x f e a L c := by
  constructor
  · intro ε hε
    have ha := angle_limit hd e c _ (half_pos hε)
    have hb (i) := Metric.tendstoUniformlyOn_iff.mp (h i).1 _ (half_pos hε)
    filter_upwards [ha,eventually_all.mpr hb] with t ht ht' i φ hφ
    have hh := add_lt_add (ht i φ hφ) (ht' i φ hφ)
    rw [add_halves] at hh
    exact (dist_triangle _ _ _).trans_lt hh
  intro ε hε
  have ha (i) := Metric.tendstoUniformlyOn_iff.mp (h i).1 _ (half_pos hε)
  have hb (i) := Metric.tendstoUniformlyOn_iff.mp (h i).2 _ (half_pos hε)
  filter_upwards [eventually_all.mpr ha,eventually_all.mpr hb] with t ht ht' i φ hφ
  have hu := ht i φ (Ioo_subset_Icc_self hφ)
  have hv := ht' i φ hφ
  rw [← dist_neg_neg] at hv
  rw [neg_neg,dist_comm] at hv
  have hh := add_lt_add hv hu
  rw [add_halves] at hh
  have he := (dist_triangle _ _ _).trans_lt hh
  have hn (u v : ℂ) : ‖-u-v‖ = ‖u+v‖ := by
    rw [show -u-v = -(u+v) by ring,norm_neg]
  rw [dist_eq_norm,hn] at he
  rw [mul_add]
  exact he

theorem Radii.atlas {F : Fin (k+1) → ℂ → ℂ} (r : Radii k) (ha : a ≠ 0)
    (hf : AnalyticStrips F)
    (hn : ∀ i χ, ∀ φ ∈ Icc (0:ℝ) (2*π/k), F i ((χ:ℝ)+Complex.I*φ) ≠ 0)
    (hm : Matched (r.pullback F))
    (h₀ : ∀ i, ModelEnd r.sectors.clock (fun _ => 1/((k:ℝ)+1))
      (r.pullback F) (order i) (frames k a i) atBot 1)
    (h₁ : ∀ i, ∃ c ≠ 0, ModelEnd r.sectors.clock
      (fun j => r.r j/r.sectors.radiusSum) (r.pullback F) (order i) (frames k a i) atTop c) :
    Atlas r F a := by
  refine ⟨ha,hf,hn,hm,fun i => (h₀ i).strip (apex_width _),?_⟩
  intro i
  obtain ⟨c,hc,he⟩ := h₁ i
  exact ⟨c,hc,he.strip (cylinder_width _)⟩

end
end HeunSpectralTrees.Finite.High

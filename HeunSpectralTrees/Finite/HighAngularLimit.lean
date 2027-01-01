module

public import HeunSpectralTrees.Finite.HighBandLipschitz

@[expose] public section

/-! # Passing the two local strip estimates to the angular field -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {e : Equiv.Perm (Fin (k+1))}
    {f : StripField k} {G : ℝ → ℝ → ℂ} {a : ℂ}

def jet (x : Sectors k) (f : StripField k) (j : Fin (k+1)) (t φ : ℝ) :=
  deriv (fun s => f j s φ) (x.s t)*↑(x.s t*x.p t)

theorem SectorMap.angular (h : SectorMap x e a f G) (hf : Cauchy x f)
    (i : Fin (k+1)) (t : ℝ) {φ : ℝ} (hφ : φ ∈ Ioo (0:ℝ) (2*π/k)) :
    deriv (G t) (theta x e i φ t) =
      Complex.I*((↑(exp t):ℂ)*a*jet x f (e i) t φ) := by
  have hg : DifferentiableAt ℝ (G t) (theta x e i φ t) :=
    (((h.smooth i t φ hφ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (theta x e i φ t) ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl).differentiableAt
  obtain ⟨z,hz,ha⟩ := hf (e i) t _ hφ
  have hd := hg.hasDerivAt.scomp φ (theta_phi x e i φ t)
  have he : HasDerivAt (fun b => G t (theta x e i b t))
      ((↑(exp t):ℂ)*a*(Complex.I*x.ρ (e i) t*z)) φ := by
    apply (ha.const_mul ((↑(exp t):ℂ)*a)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with b hb
    exact h.value i t b (Ioo_subset_Icc_self hb)
  have hh := hd.unique he
  rw [Complex.real_smul,Complex.ofReal_div] at hh
  rw [jet,hz.deriv]
  have h₁ := Complex.ofReal_ne_zero.mpr (mul_pos (x.hs t) (x.hp t)).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (x.hρ (e i) t).ne'
  apply mul_left_cancel₀ (div_ne_zero h₂ h₁)
  rw [hh]
  field_simp

structure StripLimit (x : Sectors k) (f : StripField k) (e : Equiv.Perm (Fin (k+1)))
    (a : ℂ) (L : Filter ℝ) (c : ℂ) : Prop where
  value : ∀ ε > 0, ∀ᶠ t in L, ∀ i φ, φ ∈ Icc (0:ℝ) (2*π/k) →
    dist (c*phaseFactor (-1) (theta x e i φ t))
      ((↑(exp t):ℂ)*a*f (e i) (x.s t) φ) < ε
  error : ∀ ε > 0, ∀ᶠ t in L, ∀ i φ, φ ∈ Ioo (0:ℝ) (2*π/k) →
    ‖(↑(exp t):ℂ)*a*(jet x f (e i) t φ+f (e i) (x.s t) φ)‖ < ε

theorem SectorMap.limit (h : SectorMap x e a f G) (hf : Cauchy x f)
    {L : Filter ℝ} {c : ℂ} (hl : StripLimit x f e a L c) : InteriorLimit x e G L c := by
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [hl.value ε hε] with t ht w hw
    have hy : 2*π*w ∈ Icc 0 (2*π) := ⟨mul_nonneg turn_pos.le hw.1,
      mul_le_of_le_one_right turn_pos.le hw.2⟩
    rcases hy.2.eq_or_lt with he|he
    · have hh := theta_end x e t (Fin.last k)
      rw [cut_last,lengths_sum] at hh
      have hu : 2*π/k ∈ Icc (0:ℝ) (2*π/k) := right_mem_Icc.mpr (by positivity)
      rw [← hh.trans he.symm,h.value _ _ _ hu]
      exact ht _ _ hu
    obtain ⟨i,φ,hφ,he'⟩ := sector_turn x e t ⟨hy.1,he⟩
    rw [← he',h.value _ _ _ hφ]
    exact ht _ _ hφ
  · intro ε hε
    filter_upwards [hl.error ε hε] with t ht i φ hφ
    rw [h.angular hf i t hφ,h.value i t φ (Ioo_subset_Icc_self hφ),
      ← mul_add,← mul_add,norm_mul,Complex.norm_I,one_mul]
    exact ht _ _ hφ

end
end HeunSpectralTrees.Finite.High

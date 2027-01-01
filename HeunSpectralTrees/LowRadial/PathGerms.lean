module

public import HeunSpectralTrees.LowRadial.StarRank
public import HeunSpectralTrees.LowRadial.LocalAnalytic

@[expose] public section

/-! # Local analytic inversion along the interpolated lengths -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ}

def blend (ℓ : Fin (k+1) → ℝ) (u : ℂ) (j : Fin (k+1)) :=
  (1-u)+u*(ℓ j:ℂ)

def ratios (ω : Fin (k+1) → ℂ) (ℓ : Fin (k+1) → ℝ) (u : ℂ) (j : Fin (k+1)) :=
  ω j * blend ℓ u j / blend ℓ u 0

theorem blend_ne {ℓ : Fin (k+1) → ℝ} (hℓ : ∀ j, 0 < ℓ j) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (j : Fin (k+1)) : blend ℓ t j ≠ 0 := by
  have h : 0 < 1-t+t*ℓ j := by
    rcases ht.1.eq_or_lt with rfl|hp
    · norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hp (hℓ j))
  simpa [blend] using ofReal_ne_zero.mpr h.ne'

theorem ratios_c1 {ℓ : Fin (k+1) → ℝ} (hℓ : ∀ j, 0 < ℓ j) (ω : Fin (k+1) → ℂ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℂ 1 (ratios ω ℓ) (t:ℂ) := by
  refine contDiffAt_pi.mpr fun j => ContDiffAt.div ?_ ?_ (blend_ne hℓ ht 0)
  all_goals unfold blend; fun_prop

namespace StarPath

structure Lengths (p : StarPath k) where
  ℓ : Fin (k+1) → ℝ
  ω : Fin (k+1) → ℂ
  positive : ∀ j, 0 < ℓ j
  root : ω 0 = 1
  periods : ∀ t ∈ Icc (0:ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ j,
    (p.arms t j).moment 0 = c * ω j * blend ℓ t j

variable {p : StarPath k} (b : p.Lengths) {t : ℝ}

include b
theorem Lengths.zero_ne (ht : t ∈ Icc (0:ℝ) 1) : (p.arms t 0).moment 0 ≠ 0 := by
  obtain ⟨c,hc,he⟩ := b.periods t ht
  rw [he,b.root,mul_one]
  exact mul_ne_zero hc (blend_ne b.positive ht 0)

theorem Lengths.point (ht : t ∈ Icc (0:ℝ) 1) (x : Fin (k+1) → ℂ)
    (a : Fin (k+1) → Arm) (c : Fin (k+1) → ℂ)
    (hx : move c 1 = 1)
    (he : ∀ j, periodMap x a k c j = (p.arms t j).moment 0) :
    coordinates x a c = ratios b.ω b.ℓ t := by
  obtain ⟨r,hr,h⟩ := b.periods t ht
  ext j
  change (move c 1 / periodMap x a k c 0) * periodMap x a k c j = _
  rw [hx,he,he,h,h,b.root,ratios]
  have hn := blend_ne b.positive ht 0
  field_simp

theorem Lengths.germ (ht : t ∈ Icc (0:ℝ) 1) (j : Fin (k+1)) :
    ∃ y : ℝ → ℂ, AnalyticAt ℝ y t ∧ y =ᶠ[𝓝[Icc (0:ℝ) 1] t] fun u => p.X u j := by
  obtain ⟨c,hc,he,hm⟩ := nearby_motion p.motion ht (p.cont t ht) (p.distinct t ht)
    (p.nonzero t ht)
  let F := coordinates (p.X t) (p.arms t)
  have hi : F 0 = ratios b.ω b.ℓ t := b.point ht _ _ _ (zero_move 1)
    (fun i => transport_zero _ _ 0 k)
  obtain ⟨g,hg,hu⟩ := local_chart (coordinates_c1 (p.X t) (b.zero_ne ht))
    (p.coordinate_rank ht (b.zero_ne ht))
  change ContDiffAt ℂ 1 g (F 0) at hg
  rw [hi] at hg
  let Y (u : ℂ) := move (g (ratios b.ω b.ℓ u)) (p.X t j)
  have hY : ContDiffAt ℂ 1 Y (t:ℂ) := by
    have hgr := hg.comp (t:ℂ) (ratios_c1 b.positive b.ω ht)
    have hw : ContDiffAt ℂ 1 (fun z : Fin (k+1) → ℂ => move z (p.X t j))
        (g (ratios b.ω b.ℓ t)) := by
      unfold move factorAtZero
      fun_prop
    exact hw.comp (f := g ∘ ratios b.ω b.ℓ) (g := fun z => move z (p.X t j)) (t:ℂ) hgr
  refine ⟨fun u => Y u,scalar_analytic hY,?_⟩
  filter_upwards [hm,hc.eventually hu,self_mem_nhdsWithin] with u hmu hcu hu'
  have hx : move (c u) 1 = 1 := by
    simpa only [p.normalized t ht,p.normalized u hu'] using he u 0
  have hw := b.point hu' (p.X t) (p.arms t) (c u) hx (fun i => (hmu i 0).symm)
  change Y u = _
  dsimp only [Y]
  rw [← hw,hcu,he]

end StarPath
end
end HeunSpectralTrees.LowRadial

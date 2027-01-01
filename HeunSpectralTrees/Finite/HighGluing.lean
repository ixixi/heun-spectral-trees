module

public import HeunSpectralTrees.Finite.HighOverlap
public import HeunSpectralTrees.Finite.HighBandLipschitz
public import HeunSpectralTrees.Finite.HighPeriodicBand

@[expose] public section

/-! # A single periodic field obtained by gluing all closed sectors -/

namespace HeunSpectralTrees.Finite.High

open Real Set Velocity Filter Topology

noncomputable section

variable {k : ℕ}

def Matched (f : StripField k) := ∀ i, ∀ s > 0, f i s (2*π/k) = f (i+1) s 0

namespace Matched

variable {f : StripField k} (h : Matched f) (x : Sectors k) (l : Fin (k+1))

include h

theorem overlap (i j : Fin (k+1)) (t : ℝ) {φ ψ : ℝ}
    (hφ : φ ∈ Icc (0:ℝ) (2*π/k)) (hψ : ψ ∈ Icc (0:ℝ) (2*π/k))
    (he : theta x (order l) i φ t = theta x (order l) j ψ t) :
    f (order l i) (x.s t) φ = f (order l j) (x.s t) ψ := by
  have ha (i : Fin (k+1)) : order l (i+1) = order l i+1 := (add_assoc (l+1) i 1).symm
  rcases lt_trichotomy i j with hij|hij|hij
  · obtain ⟨rfl,rfl,rfl⟩ := theta_common x (order l) hij hφ hψ he
    rw [ha,h _ _ (x.hs t)]
  · subst j
    have hφψ := theta_injective x (order l) i t he
    rw [hφψ]
  · obtain ⟨rfl,rfl,rfl⟩ := theta_common x (order l) hij hψ hφ he.symm
    rw [ha,h _ _ (x.hs t)]

theorem glued :
    ∃ H : ℝ → ℝ → ℂ, (∀ t, Function.Periodic (H t) (2*π)) ∧
      ∀ i t φ, φ ∈ Icc (0:ℝ) (2*π/k) →
        H t (theta x (order l) i φ t) = f (order l i) (x.s t) φ := by
  have hh (t y : ℝ) : ∃ z : ℂ, ∀ i φ, φ ∈ Icc (0:ℝ) (2*π/k) →
      theta x (order l) i φ t = toIcoMod turn_pos 0 y → z = f (order l i) (x.s t) φ := by
    obtain ⟨j,ψ,hψ,hj⟩ := sector_turn x (order l) t (toIcoMod_mem_Ico' turn_pos y)
    exact ⟨_,fun i φ hφ hi => h.overlap x l j i t hψ hφ (hj.trans hi.symm)⟩
  choose H hH using hh
  have hf (t y : ℝ) (hy : y ∈ Ico 0 (2*π)) (i φ) (hφ : φ ∈ Icc (0:ℝ) (2*π/k))
      (he : theta x (order l) i φ t = y) : H t y = f (order l i) (x.s t) φ :=
    hH t y i φ hφ (he.trans ((toIcoMod_eq_self turn_pos).mpr (by rw [zero_add]; exact hy)).symm)
  refine ⟨fun t y => H t (toIcoMod turn_pos 0 y),?_,?_⟩
  · intro t y
    exact congrArg (H t) (toIcoMod_periodic turn_pos 0 y)
  intro i t φ hφ
  change H t (toIcoMod turn_pos 0 (theta x (order l) i φ t)) = _
  have he := theta_range x (order l) t i hφ
  rcases he.2.eq_or_lt with hy|hy
  · have hp : 0 ≤ 2*π/k := by positivity
    have hr : toIcoMod turn_pos 0 (2*π) = 0 := by simpa using toIcoMod_apply_right turn_pos 0
    have hl := theta_end x (order l) t (Fin.last k)
    rw [cut_last,lengths_sum] at hl
    rw [hy,hr,hf t 0 ⟨le_rfl,turn_pos⟩ 0 0 (left_mem_Icc.mpr hp) (theta_start _ _ _),
      h.overlap x l i (Fin.last k) t hφ (right_mem_Icc.mpr hp) (hy.trans hl.symm),
      order_first,order_last,h _ _ (x.hs t)]
  have hz : theta x (order l) i φ t ∈ Ico 0 (2*π) := ⟨he.1,hy⟩
  rw [(toIcoMod_eq_self turn_pos).mpr (by rw [zero_add]; exact hz)]
  exact hf _ _ hz i φ hφ rfl

end Matched

theorem Radii.sector_map {F : Fin (k+1) → ℂ → ℂ} (r : Radii k) (hf : AnalyticStrips F)
    (h : Matched (r.pullback F)) (l : Fin (k+1)) (a : ℂ) :
    ∃ G, SectorMap r.sectors.clock (order l) a (r.pullback F) G := by
  obtain ⟨H,hH,hv⟩ := h.glued r.sectors.clock l
  let G := fun t y => (↑(exp t):ℂ)*a*H t y
  have hp (t : ℝ) : Function.Periodic (G t) (2*π) := fun y => by simp only [G,hH t y]
  have hval : r.ChartValues (order l) a F G := fun i t φ hφ => by
    simp only [G,hv i t φ hφ]
  exact ⟨G,periodic_local turn_pos hp (r.compact_band (order l) a hf hval),
    hp,hval,r.smooth_interior (order l) a hf hval⟩

end
end HeunSpectralTrees.Finite.High

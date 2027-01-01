module

public import HeunSpectralTrees.Finite.HighBounded
public import HeunSpectralTrees.Finite.HighClock
public import HeunSpectralTrees.Finite.HighLengths

@[expose] public section

/-! # The orientation criterion in terms of the original sector strips -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k}

def seamValues (f : StripField k) (i : Fin (k+1)) (s : ℝ) := f i s 0

def InteriorLimit (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))
    (G : ℝ → ℝ → ℂ) (L : Filter ℝ) (c : ℂ) : Prop :=
  EndValues G L c ∧ ∀ ε > 0, ∀ᶠ t in L, ∀ i φ, φ ∈ Ioo (0:ℝ) (2*π/k) →
    ‖deriv (G t) (theta x e i φ t) + Complex.I*G t (theta x e i φ t)‖ < ε

structure StripData (x : Sectors k) (a : ℂ) (f : StripField k) : Prop where
  scale : a ≠ 0
  nonzero : StripNonzero f
  cauchy : Cauchy x f
  match_seams : ∀ i, ∀ s > 0, f i s (2*π/k) = f (i+1) s 0
  sectors : ∀ i : Fin (k+1), ∃ G : ℝ → ℝ → ℂ, ∃ c : ℂ, c ≠ 0 ∧
    SectorMap x (order i) (frames k a i) f G ∧
    InteriorLimit x (order i) G atBot 1 ∧ InteriorLimit x (order i) G atTop c

theorem StripData.charts {a : ℂ} {f : StripField k} (h : StripData x a f) :
    Charts x (seamValues f) a := by
  intro i
  obtain ⟨G,c,hc,hG,h₀,h₁⟩ := h.sectors i
  obtain ⟨M,hM⟩ := field_bound hG.periodic hG.lip.continuous h₀.1 h₁.1
  let u := (hG.piecewise h.cauchy).field M hM
  let q : Normalized (trace x i) := ⟨u.adjusted (boundaries x (order i)),
    hG.nonzero (frames_ne h.scale i) h.nonzero,c,hc,
    u.end_of_interiors (order i) h₀.1 h₀.2,u.end_of_interiors (order i) h₁.1 h₁.2⟩
  refine ⟨q,?_⟩
  intro t
  have hp : 0 ≤ 2*π/k := by positivity
  have h₁ := hG.value 0 t 0 (left_mem_Icc.mpr hp)
  have h₂ := hG.value 0 t _ (right_mem_Icc.mpr hp)
  have h₃ := hG.value (Fin.last k) t 0 (left_mem_Icc.mpr hp)
  rw [theta_start,order_first] at h₁
  rw [theta_end,cut_zero,zero_add,lengths,order_first,h.match_seams _ _ (x.hs t)] at h₂
  rw [theta_final,lengths,order_last] at h₃
  refine ⟨h₁,h₂,?_⟩
  rw [mul_sub,mul_one]
  exact h₃

def lengthSectors (hk : 5 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j) :=
  (Radii.ofLengths hk ℓ hℓ).sectors.clock

theorem high_of_strips {r : Fin 6} (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial)
    (hk : 5 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {f : StripField k} {a : ℂ} {I : Fin (k+1) → ℂ}
    (h : StripData (lengthSectors hk ℓ hℓ) a f)
    (hs : ∀ j, seamIntegral (seamValues f) (j+1)-seamIntegral (seamValues f) j =
      -2*Complex.I*(↑(sin (π/k)) : ℂ)*I j) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon (seamIntegral (seamValues f)) :=
  high_of_charts hr hv hs h.scale h.charts

end
end HeunSpectralTrees.Finite.High

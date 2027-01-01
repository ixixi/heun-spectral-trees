module

public import HeunSpectralTrees.Finite.HighObservation
public import HeunSpectralTrees.Finite.HighByFields
public import HeunSpectralTrees.Velocity.LogLift

@[expose] public section

/-! # The orientation theorem from the normalized charts and the seam periods -/

namespace HeunSpectralTrees.Finite.High

open Real Filter MeasureTheory

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

structure Normalized (v : Trace x j l) where
  u : Transported v
  hn : ∀ t y, u.G t y ≠ 0
  c : ℂ
  hc : c ≠ 0
  bot : u.End atBot 1
  top : u.End atTop c

theorem Normalized.exists_band (q : Normalized v) :
    ∃ s : SurfaceBand v, s.field = q.u := by
  obtain ⟨d,_,hd⟩ := Velocity.logBand_exists q.hn q.bot q.top q.hc
  exact ⟨⟨q.u,q.c,q.bot,q.top,d,hd⟩,rfl⟩

def Measured (x : Sectors k) (S f : Fin (k+1) → ℂ) : Prop :=
  ∀ i : Fin (k+1), ∃ v : Trace x (i+1) i, ∃ q : Normalized v,
    v.right.fromSeam q.u = f i*S (i+1) ∧
    v.right.toSeam q.u = f i*S (i+1+1) ∧
    v.left.toSeam q.u = f i*S i

theorem seam_common (u : Transported v) :
    v.left.fromSeam u = v.right.fromSeam u := by
  change u.lineIntegral (fun _ => 1) = u.lineIntegral (fun _ => 0)
  have he (t : ℝ) : u.G t (2*π) = u.G t 0 := by simpa using u.periodic t 0
  simp [Transported.lineIntegral,Transported.line,Transported.turnValue,he]

theorem Measured.aligned {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(sin (π/k)) : ℂ)*I j)
    (h : Measured x S f) : Aligned x I f x.normalizer := by
  intro i
  obtain ⟨v,q,h₀,h₁,h₂⟩ := h i
  obtain ⟨s,he⟩ := q.exists_band
  refine ⟨v,s.sector,s.meanMode,⟨s.expansion⟩,?_,?_⟩
  · rw [s.observed_right,he]
    apply v.right.observation
    rw [h₀,h₁,← hs]
    change ((1:ℝ):ℂ)*_ = _
    push_cast
    ring
  · rw [s.observed_left,he]
    apply v.left.observation
    rw [seam_common,h₀,h₂,← hs]
    change ((-1:ℝ):ℂ)*_ = _
    push_cast
    ring

theorem high_of_measured {r : Fin 6} (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial)
    {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(sin (π/k)) : ℂ)*I j)
    (hf : ∀ i, f i ≠ 0) (step : ∀ i, f (i+1) = f i*frameStep k)
    (h : Measured x S f) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon S :=
  high_of_fourier hr hv hs hf step x.normalizer_pos (h.aligned hs)

end
end HeunSpectralTrees.Finite.High

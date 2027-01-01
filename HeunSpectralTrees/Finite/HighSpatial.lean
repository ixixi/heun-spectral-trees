module

public import HeunSpectralTrees.Finite.HighAngular
public import HeunSpectralTrees.Spatial.Bounds

@[expose] public section

/-! # The spatial integral with the common factor of four -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory

variable {k : ℕ} {x : Sectors k} {u : Levels x.mass.profile} {j l : Fin (k+1)}
    {r : Fin 6}

theorem spatial_quotient (x : Sectors k) (a b : Spatial.Choice k) (r : Fin 6) :
    spatialTerm x.mass.profile r (Spatial.W x a b) =
      fun t => (Spatial.W x a b t^2/Spatial.denominator x r t)/4 := by
  funext t
  change Spatial.W x a b t^2/(4*Spatial.denominator x r t) = _
  rw [mul_comm (4:ℝ),div_div]

theorem spatial_price (x : Sectors k) (a b : Spatial.Choice k) (hj : a.j ≠ b.j)
    (hr : (constants r).HasOrder k) :
    Integrable (spatialTerm x.mass.profile r (Spatial.W x a b)) ∧
    (∫ t, spatialTerm x.mass.profile r (Spatial.W x a b) t) ≤ Spatial.rowPrice r := by
  obtain ⟨hi,hv⟩ := Spatial.W_integral x a b hj r hr
  rw [spatial_quotient]
  exact ⟨hi.div_const 4,by rw [integral_div]; exact hv⟩

theorem spatial_estimate (a : Angular u j) (b : Angular u l) (g : MeanMode u)
    (hj : j ≠ l) (hr : (constants r).HasOrder k)
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ t, ‖weighted (p*x.weight j t) (q*x.weight l t)
      (a.remainder g t) (b.remainder g t)‖ ≤
      Spatial.W x ⟨j,p,hp,hp'⟩ ⟨l,q,hq,hq'⟩ t*Real.sqrt (u.E t)) :
    SpatialEstimate a b g hr p q (Spatial.W x ⟨j,p,hp,hp'⟩ ⟨l,q,hq,hq'⟩) := by
  let A : Spatial.Choice k := ⟨j,p,hp,hp'⟩
  let B : Spatial.Choice k := ⟨l,q,hq,hq'⟩
  have hv := spatial_price x A B hj hr
  exact ⟨(Spatial.W_cont x A B).aestronglyMeasurable,Spatial.W_nonneg x A B,
    Spatial.W_pointwise x A B hj r hr,hv.1,hv.2,h⟩

end HeunSpectralTrees.Finite.High

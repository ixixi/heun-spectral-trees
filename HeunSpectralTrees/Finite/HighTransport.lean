module

public import HeunSpectralTrees.Finite.HighModeBounds
public import HeunSpectralTrees.Spatial.CircleRegular
public import HeunSpectralTrees.Velocity.Regular

@[expose] public section

/-! # Regularity needed for the transport equation on compact bands -/

namespace HeunSpectralTrees.Finite.High

open Real MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)}

def evolve (v : Trace x j l) (G d : ℝ → ℝ → ℂ) (t θ : ℝ) :=
  G t θ+((v.v t θ:ℂ)-Complex.I)*d t θ

structure Transported (v : Trace x j l) where
  G : ℝ → ℝ → ℂ
  d : ℝ → ℝ → ℂ
  M : ℝ
  continuous : Continuous (Function.uncurry G)
  bounded : ∀ t y, ‖G t y‖ ≤ M
  re : Velocity.Regular (fun t y => (G t y).re) (fun t y => (d t y).re)
    (fun t y => (evolve v G d t y).re)
  im : Velocity.Regular (fun t y => (G t y).im) (fun t y => (d t y).im)
    (fun t y => (evolve v G d t y).im)
  pieces : ∀ t, ∃ s : Finset ℝ, ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → HasDerivAt (G t) (d t θ) θ

namespace Transported

variable {v : Trace x j l} (u : Transported v)

theorem cont (t : ℝ) : Continuous (u.G t) :=
  u.continuous.comp (continuous_const.prodMk continuous_id')

theorem periodic (t : ℝ) : Function.Periodic (u.G t) (2*π) :=
  fun θ => Complex.ext (u.re.period t θ) (u.im.period t θ)

theorem d_bound (t : ℝ) : ∃ L : ℝ, ∀ w ∈ Ioc (0:ℝ) 1, ‖u.d t (2*π*w)‖ ≤ L := by
  obtain ⟨a,_,ha⟩ := u.re.loc t
  obtain ⟨b,_,hb⟩ := u.im.loc t
  exact ⟨a+b,fun w hw => (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (ha.self_of_nhds w hw).1 (hb.self_of_nhds w hw).1)⟩

theorem slice (t : ℝ) : Slice (u.G t) (u.d t) := by
  refine ⟨u.cont t,u.periodic t,?_,u.pieces t⟩
  obtain ⟨s,hs⟩ := u.pieces t
  obtain ⟨M,hM⟩ := u.d_bound t
  apply Spatial.Circle.bounded_regular s hs M
  intro θ hθ _
  have hp : 0 < 2*π := by positivity
  have e := hM (θ/(2*π)) ⟨div_pos hθ.1 hp,(div_le_one hp).mpr hθ.2.le⟩
  rwa [mul_div_cancel₀ _ hp.ne'] at e

theorem dt (t : ℝ) : ∀ᵐ w ∂Velocity.turn, HasDerivAt (fun s => u.G s (2*π*w))
    (evolve v u.G u.d t (2*π*w)) t := by
  filter_upwards [u.re.ae t,u.im.ae t] with w hr hi
  have h := hr.2.1.ofReal_comp.fun_add (hi.2.1.ofReal_comp.mul_const Complex.I)
  simpa only [Complex.re_add_im] using h

theorem delta_bound (t : ℝ) : ∃ L ≥ (0:ℝ), ∀ᶠ s in 𝓝 t, ∀ w ∈ Ioc (0:ℝ) 1,
    ‖u.G s (2*π*w)-u.G t (2*π*w)‖ ≤ L*|s-t| := by
  obtain ⟨a,ha,h₁⟩ := u.re.loc t
  obtain ⟨b,hb,h₂⟩ := u.im.loc t
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [h₁,h₂] with s h₁' h₂' w hw
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,add_mul]
  exact add_le_add (h₁' w hw).2 (h₂' w hw).2

end Transported
end
end HeunSpectralTrees.Finite.High

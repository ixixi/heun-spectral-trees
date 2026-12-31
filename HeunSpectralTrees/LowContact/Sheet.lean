module
public import HeunSpectralTrees.LowContact.LocalRoot
public import HeunSpectralTrees.LowContact.Comparison
import Mathlib.Tactic.Linarith

/-! # Integrals computed in a local coordinate of a cyclic cover -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology Interval

/-- The coordinate w satisfies w^e=z−b. The coefficient Y is the pullback
of y dz, including the derivative of the branched coordinate map. -/
structure Patch where
  good : ℂ → ℂ → Prop
  w : ℂ → ℂ → ℂ
  Y : ℂ → ℂ
  U : Set ℂ
  b : ℂ
  e : ℕ
  ne : e ≠ 0
  opened : IsOpen U
  convex : Convex ℝ U
  diff : DifferentiableOn ℂ Y U
  maps : ∀ z y, good z y → w z y ∈ U
  pow : ∀ z y, good z y → w z y ^ e = z-b
  cont : ∀ z y, good z y → y ≠ 0 → ContinuousAt (Function.uncurry w) (z,y)
  branch : ∀ z y, good z y → y = 0 → w z y = 0
  pull : ∀ z y, good z y → y ≠ 0 → Y (w z y) = y * (e * w z y ^ (e-1))
  regular : ∀ z y, good z y → y ≠ 0 → w z y ≠ 0

namespace Patch
variable (d : Patch) {z y : ℝ → ℂ} {u : Set ℝ} {x : ℝ}

def coord (z y : ℝ → ℂ) (t : ℝ) := d.w (z t) (y t)

theorem continuous_coord (hz : ContinuousOn z u) (hy : ∀ x ∈ u, y x ≠ 0 → ContinuousWithinAt y u x)
    (hg : ∀ x ∈ u, d.good (z x) (y x)) : ContinuousOn (d.coord z y) u := by
  intro t ht
  by_cases e : y t=0
  · have he := d.branch _ _ (hg t ht) e
    have hb := d.pow _ _ (hg t ht)
    rw [he,zero_pow d.ne] at hb
    change Tendsto (d.coord z y) (𝓝[u] t) (𝓝 (d.w (z t) (y t)))
    rw [he]
    apply power_zero d.ne
    rw [hb]
    exact ((hz _ ht).tendsto.sub_const _).congr'
      (eventually_mem_nhdsWithin.mono fun _ hi => (d.pow _ _ (hg _ hi)).symm)
  exact (d.cont _ _ (hg t ht) e).comp_continuousWithinAt (f := fun x => (z x,y x)) ((hz _ ht).prodMk (hy t ht e))

def coeff (n : ℕ) (v : ℂ) := d.Y v * (v^d.e+d.b)^n

theorem has_primitive (n : ℕ) :
    ∃ F : ℂ → ℂ, ∀ z ∈ d.U, HasDerivAt F (d.coeff n z) z := by
  have hd : DifferentiableOn ℂ (d.coeff n) d.U :=
    d.diff.mul (by fun_prop)
  obtain ⟨F,hF⟩ := d.convex.exists_forall_hasDerivWithinAt hd
  exact ⟨F,fun z hz => (hF z hz).hasDerivAt (d.opened.mem_nhds hz)⟩

theorem pullback {v : ℂ} {n : ℕ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ d.U, HasDerivAt F (d.coeff n z) z)
    (hz : HasDerivAt z v x) (hy : ContinuousAt y x) (hn : y x ≠ 0)
    (hg : ∀ᶠ t in 𝓝 x, d.good (z t) (y t)) :
    HasDerivAt (fun t => F (d.coord z y t)) (v*y x*z x^n) x := by
  let w := d.coord z y
  have hcont : ContinuousAt w x := (d.cont _ _ hg.self_of_nhds hn).comp (f := fun x => (z x,y x))
    (hz.continuousAt.prodMk hy)
  have hp : (fun t => w t ^ d.e) =ᶠ[𝓝 x] (fun t => z t-d.b) :=
    hg.mono fun t ht => d.pow _ _ ht
  have hd : HasDerivAt (fun t => w t ^ d.e) v x :=
    (hz.sub_const _).congr_of_eventuallyEq hp
  have hw := (diff_power d.ne hcont (d.regular _ _ hg.self_of_nhds hn) hd.differentiableAt).hasDerivAt
  have he := (hw.pow d.e).unique hd
  have h₁ := (hF _ (d.maps _ _ hg.self_of_nhds)).comp x hw
  have hp' : w x ^ d.e + d.b = z x := by rw [hp.eq_of_nhds,sub_add_cancel]
  have he' : d.Y (w x) = y x*(d.e*w x^(d.e-1)) := d.pull _ _ hg.self_of_nhds hn
  have eq : d.coeff n (w x)*deriv w x = v*y x*z x^n := by
    rw [coeff,he',hp',← he]
    ring
  rw [← eq]
  exact h₁

end Patch
end HeunSpectralTrees.LowContact.Motion

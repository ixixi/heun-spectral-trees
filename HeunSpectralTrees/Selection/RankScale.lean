module

public import HeunSpectralTrees.Selection.RankRay
public import HeunSpectralTrees.Selection.RankPartial
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-!
# Every action giving the height has derivative one on the common scale direction
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {F : Marked k → ℂ}

theorem derivative_zero_of_constant_re {f : ℂ → ℂ} {A : ℂ} {c : ℝ}
    (h : HasDerivAt f A 0) (hc : ∀ᶠ z in 𝓝 (0:ℂ), (f z).re = c) : A = 0 := by
  have ht (v : ℂ) : (A*v).re = 0 := by
    have hg : HasDerivAt (fun z : ℂ ↦ v*z) v ((0:ℝ):ℂ) := by
      simpa using (hasDerivAt_id' ((0:ℝ):ℂ)).const_mul v
    have he := (h.comp_of_eq _ hg (by simp)).real_of_complex (z := (0:ℝ))
    have h₀ : Tendsto (fun r : ℝ ↦ v*(r:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).const_mul v
    exact he.unique ((hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq (h₀.eventually hc))
  exact Complex.ext (by simpa using ht 1) (by simpa using ht Complex.I)

def scaleTangent (p : Marked k) : Marked k := (fun j ↦ p.1 j - p.2, 0)

theorem scale_identity (p : Marked k) (x : ℂ) :
    p+x • scaleTangent p = similar (-x*p.2) (1+x) p := by
  apply Prod.ext
  · funext j
    simp only [Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,smul_eq_mul,scaleTangent,similar]
    ring
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,scaleTangent,similar]
    ring

theorem action_scaling (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hF : AnalyticAt ℂ F p) (hnear : ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 →
      (F q.1).re = metricHeight k (rootPolynomial q.1.1) q.1.2) :
    fderiv ℂ F p (scaleTangent p) = 1 := by
  let G := fun x : ℂ ↦ p + x • scaleTangent p
  let R := fun (x : ℂ) (s : ℝ) ↦ -x*p.2 + (1+x)*γ s
  have hG := marked_line p (scaleTangent p)
  have hR : Continuous R := continuous_pi fun s ↦ by unfold R; fun_prop
  have ht : Tendsto (fun x ↦ (G x,R x)) (𝓝 0) (𝓝 (p,γ)) := by
    have hv := hG.continuousAt.tendsto.prodMk_nhds (hR.tendsto 0)
    simpa [G,R] using hv
  have hl : HasDerivAt (fun x : ℂ ↦ Complex.log (1+x)) 1 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_add 1).clog
      (by simp)
  have hd := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hG (by simp)
  apply sub_eq_zero.mp
  apply derivative_zero_of_constant_re (hd.sub hl)
    (c := metricHeight k (rootPolynomial p.1) p.2)
  have hn : ∀ᶠ x in 𝓝 (0:ℂ), 1+x ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by simp)
  filter_upwards [ht.eventually hnear,hn] with x hx hx'
  have hr : RayAt (G x) (R x) := by
    unfold G
    rw [scale_identity]
    exact similar_ray hγ hk hm hx' _
  have hv : (F (G x)).re = metricHeight k (rootPolynomial (G x).1) (G x).2 := hx hr
  change (F (G x) - Complex.log (1+x)).re = _
  rw [Complex.sub_re,hv,Complex.log_re,show G x = _ from scale_identity p x,
    similar_height hk hm hx',add_sub_cancel_right]

end HeunSpectralTrees.Selection

module

public import HeunSpectralTrees.Geometry.InnerWindow
public import HeunSpectralTrees.Geometry.AnnularGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithm branches on the matching region -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Real

theorem rayLog_mul {b w L : ℂ} {θ : ℝ} (hL : Complex.exp L = b)
    (hw : w ≠ 0) (ha : L.im + w.arg - θ ∈ Ioo (-π) π) :
    rayLog θ (b*w) = L + Complex.log w := by
  let T := L + Complex.log w - θ*Complex.I
  have ht : Complex.exp T = b*w/phase θ := by
    unfold T
    rw [Complex.exp_sub,Complex.exp_add,hL,Complex.exp_log hw,phase]
  have hi : T.im = L.im + w.arg - θ := by
    simp [T,Complex.log_im]
  rw [← hi] at ha
  rw [rayLog,← ht,Complex.log_exp ha.1 ha.2.le]
  exact sub_add_cancel _ _

theorem match_log {θ a r : ℝ}
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a))))
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    (hγ' : IsGeodesicRay k (X^m) 1 γ) (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (ha : Tendsto (fun s => (γ s).arg) atTop (𝓝 a)) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ i in l,
      let w := innerRay k m P ξ (u i) (G i) M
      w ∈ exteriorSlit r ∧
        rayLog θ (G i (collisionScale k m P ξ (u i)*M)-ξ) =
          rayLog (θ-a) (u i) + Complex.log w := by

  have he := hγ'.escape hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm)
  have h₁ := (ha.const_add (θ-a)).sub_const θ
  rw [sub_add_cancel,sub_self] at h₁
  have hn : ∀ᶠ i in l, u i ≠ 0 := hb.eventually self_mem_nhdsWithin
  have hl : Tendsto (fun i => (rayLog (θ-a) (u i)).im) l (𝓝 (θ-a)) := by
    apply (rayArg_limit hv).congr'
    filter_upwards [rayLog_limit hn hv] with i hi
    simp [hi.1]
  filter_upwards [he.eventually (eventually_gt_atTop r),eventually_gt_atTop (0:ℝ),
    h₁.eventually (Ioo_mem_nhds (neg_neg_of_pos pi_pos) pi_pos)] with M hM hM' hA
  have hs := (inner_slit hk hm hm' hγ' M hM').1
  have hw := tendsto_pi_nhds.mp hγ M
  have ha' := ((hl.add ((Complex.continuousAt_arg hs).tendsto.comp hw)).sub_const θ)
  have hB := ha'.eventually (isOpen_Ioo.mem_nhds hA)
  filter_upwards [hB,hn,hw.eventually (exteriorSlit_open r |>.mem_nhds ⟨hM,hs⟩)]
    with i hi hn' hw'
  refine ⟨hw',?_⟩
  have hh := rayLog_mul (exp_rayLog (θ-a) hn') (Complex.slitPlane_ne_zero hw'.2) hi
  unfold innerRay at hh
  rw [mul_div_cancel₀ _ hn'] at hh
  exact hh

end HeunSpectralTrees.Geometry

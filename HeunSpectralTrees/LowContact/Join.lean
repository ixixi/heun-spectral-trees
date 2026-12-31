module
public import HeunSpectralTrees.LowContact.Compensate
public import HeunSpectralTrees.LowContact.Inset
import Mathlib.Tactic.Linarith

/-! # The connector between two nearby lifts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology Interval

def connector (_k : ℕ) (_q : ℂ → ℂ) (a b : Arc) (x t : ℝ) :=
  side (b.z x) (a.z x) t

def bridgeY (k : ℕ) (q : ℂ → ℂ) (a b : Arc) (x t : ℝ) :=
  selectRoot k (b.y x) (q (connector k q a b x t))

def bridge (k : ℕ) (q : ℂ → ℂ) (a b : Arc) (x : ℝ) (n : ℕ) :=
  if x ∈ core then
    ∫ t in (0:ℝ)..1, (a.z x-b.z x)*bridgeY k q a b x t*connector k q a b x t ^ n
  else 0

variable {k : ℕ} {q : ℂ → ℂ} {a b : Arc} {x : ℝ} {d : Patch}

theorem bridge_matches (hx : x ∈ core)
    (hl : bridgeY k q a b x 0=b.y x) (hr : bridgeY k q a b x 1=a.y x)
    (hcont : ContinuousOn (bridgeY k q a b x) unit)
    (hn : ∀ t ∈ unit, bridgeY k q a b x t ≠ 0)
    (hg : ∀ t ∈ unit, d.good (connector k q a b x t) (bridgeY k q a b x t)) :
    d.matches a b x (bridge k q a b x) := by
  intro n F hF
  let z := connector k q a b x
  let y := bridgeY k q a b x
  let f := fun t => F (d.coord z y t)
  have hz : ContinuousOn z unit := by unfold z connector side; fun_prop
  have hc : ContinuousOn f unit :=
    (show ContinuousOn F d.U from fun v hv => (hF v hv).continuousAt.continuousWithinAt).comp
      (d.continuous_coord hz (fun t ht _ => hcont t ht) hg) (fun t ht => d.maps _ _ (hg t ht))
  have hd : ∀ t ∈ core, HasDerivAt f ((a.z x-b.z x)*y t*z t^n) t := by
    intro t ht
    have hU : unit ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    apply d.pullback hF _ (hcont.continuousAt hU) (hn _ (Ioo_subset_Icc_self ht))
      (eventually_of_mem hU hg)
    simpa only [one_mul] using!
      ((((hasDerivAt_id' (t:ℂ)).mul_const (a.z x-b.z x)).const_add (b.z x)).comp_ofReal)
  have hi : IntervalIntegrable (fun t => (a.z x-b.z x)*y t*z t^n) volume 0 1 :=
    ((continuousOn_const.mul hcont).mul (hz.pow n)).intervalIntegrable_of_Icc zero_le_one
  rw [bridge,ite_eq_left hx,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hc hd hi]
  have h₀ : z 0=b.z x := by simp [z,connector,side]
  have h₁ : z 1=a.z x := by simp [z,connector,side]
  unfold f Patch.coord Patch.eval
  rw [h₁,h₀]
  unfold y
  rw [hl,hr]

end HeunSpectralTrees.LowContact.Motion

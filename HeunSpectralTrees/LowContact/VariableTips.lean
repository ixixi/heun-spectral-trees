module
public import HeunSpectralTrees.LowContact.Homotopy
import Mathlib.Tactic.Linarith

/-! # Rational functions with moving simple poles -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology


variable {ι : Type*} {L : Filter ι} {k : ℕ} {X : ι → Fin (k+1) → ℂ}
  {x : Fin (k+1) → ℂ} {p : ℂ} {a : Arc} {j : Fin (k+1)}

def poly (S : Finset (Fin (k+1))) (x : Fin (k+1) → ℂ) (z : ℂ) :=
  ∏ j ∈ S, (z-x j)

def ratio (x : Fin (k+1) → ℂ) (z : ℂ) := z / poly Finset.univ x z

def tipCoefficient (j : Fin (k+1)) (x : Fin (k+1) → ℂ) (z : ℂ) :=
  z / poly (Finset.univ.erase j) x z

def originCoefficient (x : Fin (k+1) → ℂ) (z : ℂ) := 1 / poly Finset.univ x z

theorem ratio_tip (x : Fin (k+1) → ℂ) (j : Fin (k+1)) (z : ℂ) :
    ratio x z=tipCoefficient j x z/(z-x j) := by
  rw [ratio,tipCoefficient,div_div]
  unfold poly;rw [Finset.prod_erase_mul _ (fun i => z-x i) (Finset.mem_univ j)]

theorem poly_limit (hX : Tendsto X L (𝓝 x)) (S : Finset (Fin (k+1))) :
    Tendsto (fun t : ι × ℂ => poly S (X t.1) t.2) (L ×ˢ 𝓝 p) (𝓝 (poly S x p)) := by
  refine tendsto_finsetProd (f := fun j (t : ι × ℂ) => t.2-X t.1 j)
    (a := fun j => p-x j) S ?_
  intro j _
  have h := tendsto_pi_nhds.mp hX j
  exact tendsto_snd.sub (h.comp tendsto_fst)

theorem coefficient_near (hX : Tendsto X L (𝓝 x)) (S : Finset (Fin (k+1)))
    (h : poly S x p ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    BaseNear L (fun i z => f z/poly S (X i) z) p (f p/poly S x p) := by
  have hl := poly_limit (p := p) hX S
  refine ⟨((hf.continuous.tendsto p).comp tendsto_snd).div hl h,?_⟩
  filter_upwards [hl.eventually (eventually_ne_nhds h)] with i hi
  exact (hf _).div (by unfold poly;fun_prop) hi

theorem ratio_nonzero (h : ratio x p ≠ 0) : p ≠ 0 ∧ poly Finset.univ x p ≠ 0 := by
  exact ⟨fun he => h (by rw [ratio,he,zero_div]),fun he => h (by rw [ratio,he,div_zero])⟩

theorem regular_points (hX : Tendsto X L (𝓝 x))
    (ha : Admissible k (ratio x) (x j) a) :
    RegularInterior k L (fun i => ratio (X i)) a ∧ ∀ s ∈ core, a.z s ≠ 0 := by
  have hp : ∀ s ∈ core, a.z s ≠ 0 ∧ poly Finset.univ x (a.z s) ≠ 0 :=
    fun s hs => ratio_nonzero (by rw [← ha.sheet _ hs];exact pow_ne_zero _ (ha.nz _ hs))
  refine ⟨fun s hs => ⟨ha.nz _ hs,?_⟩,fun s hs => (hp _ hs).1⟩
  rw [ha.sheet s hs]
  exact coefficient_near hX _ (hp _ hs).2 differentiable_id

end HeunSpectralTrees.LowContact.Motion

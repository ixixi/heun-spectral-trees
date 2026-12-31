module
public import HeunSpectralTrees.LowContact.Tube
import Mathlib.Tactic.Linarith

/-! # The same local difference in every chart at a fixed interior point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q : ι → ℂ → ℂ} {D : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch}

def Handles (k : ℕ) (Q : ℂ → ℂ) (b : ℂ) (V : Set (ℂ × ℂ)) (d : Patch) :=
  ∀ z y, (z,y) ∈ V → Node k Q b z y → d.good z y

theorem join_near (hk : k ≠ 0) (hv : v ≠ 0) {u w : ι → ℂ}
    (hu : Tendsto u L (𝓝 v)) (hw : Tendsto w L (𝓝 v)) :
    ∀ᶠ i in L, selectRoot k (u i) (w i ^ k) = w i := by
  have ht := hw.div hu hv
  rw [div_self hv] at ht
  filter_upwards [select_near hk one_ne_zero ht,hu.eventually (eventually_ne_nhds hv)]
    with i h hi
  simp only [selectRoot,one_pow,div_one,one_mul,Pi.div_apply] at h
  rw [selectRoot,← div_pow,h,mul_div_cancel₀ _ hi]

theorem bridge_regular (_hk : k ≠ 0) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hx : x ∈ core) (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x ^ k)) :
    ∀ᶠ i in L, ContinuousOn (bridgeY k (Q i) (A i) (B i) x) unit := by
  let z := fun t : ι × ℝ => connector k (Q t.1) (A t.1) (B t.1) x t.2
  let u := fun t : ι × ℝ => (B t.1).y x
  have hz : Tendsto (fun t => (t.1,z t)) (L ×ˢ 𝓟 unit) (L ×ˢ 𝓝 (a.z x)) :=
    tendsto_fst.prodMk (connector_limit hA hB (Ioo_subset_Icc_self hx))
  have hu : Tendsto u (L ×ˢ 𝓟 unit) (𝓝 (a.y x)) := (hB.y hx).comp tendsto_fst
  have hs := (hq.limit.comp hz).div (hu.pow k) (pow_ne_zero _ hy)
  have hsl : a.y x ^ k / a.y x ^ k ∈ Complex.slitPlane := by
    rw [div_self (pow_ne_zero _ hy)];simp
  have he := (hz.eventually hq.smooth).and (hs.eventually (Complex.isOpen_slitPlane.mem_nhds hsl))
  rw [eventually_prod_principal_iff] at he
  filter_upwards [he] with i hi
  intro t ht
  obtain ⟨hd,hm⟩ := hi t ht
  exact (((select_diff hm).continuousAt.comp (f := Q i) hd.continuousAt).comp
    (f := connector k (Q i) (A i) (B i) x) (by unfold connector side; fun_prop)).continuousWithinAt

theorem matching_interior (hk : k ≠ 0) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hx : x ∈ core) (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x ^ k))
    (ho : IsOpen V) (hv : (a.z x,a.y x) ∈ V)
    (hh : ∀ᶠ i in L, Handles k (Q i) (D i) V (d i)) :
    ∀ᶠ i in L, (d i).matches (A i) (B i) x (bridge k (Q i) (A i) (B i) x) := by
  have hm := bridge_limit hk hA hB hx hy hq
  have hr := connector_limit hA hB (Ioo_subset_Icc_self hx)
  have he := (hr.prodMk_nhds hm).eventually (ho.mem_nhds hv)
  have hn := hm.eventually (eventually_ne_nhds hy)
  rw [eventually_prod_principal_iff] at he hn
  filter_upwards [hA.valid,hB.valid,join_near hk hy (hB.y hx) (hA.y hx),hh,hn,he,
    bridge_regular hk hA hB hx hy hq] with i ha hb heq h hi hv' hc
  refine bridge_matches hx ?_ ?_ hc hi ?_
  · simp only [bridgeY,connector,side,Complex.ofReal_zero,zero_mul,add_zero,← hb.sheet x hx]
    exact select_self hk (hb.nz _ hx)
  · simp only [bridgeY,connector,side,Complex.ofReal_one,one_mul,add_sub_cancel,← ha.sheet x hx]
    exact heq
  · intro t ht
    exact h _ _ (hv' _ ht) (Or.inr ⟨hi t ht,select_pow hk (hb.nz _ hx) _⟩)

end HeunSpectralTrees.LowContact.Motion

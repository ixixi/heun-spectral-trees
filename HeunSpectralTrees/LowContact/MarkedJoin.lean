module
public import HeunSpectralTrees.LowContact.MarkedArc
import Mathlib.Tactic.Linarith

/-! # Short connectors off the marked parameters -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch} {S : Set ℝ}

theorem Follows.z (h : Follows k L Q D A a S) (hx : x ∈ unit) :
    Tendsto (fun i => (A i).z x) L (𝓝 (a.z x)) :=
  (h.path _ hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx))

theorem Follows.y (h : Follows k L Q D A a S) (hx : x ∈ core) (hs : x ∉ S) :
    Tendsto (fun i => (A i).y x) L (𝓝 (a.y x)) :=
  (h.root _ hx hs).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (Ioo_subset_Icc_self hx)))

theorem connector_limit (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hx : x ∈ unit) :
    Tendsto (fun t : ι × ℝ => connector k (Q t.1) (A t.1) (B t.1) x t.2)
      (L ×ˢ 𝓟 unit) (𝓝 (a.z x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_prod_principal_iff]
  filter_upwards [Metric.tendsto_nhds.mp (hA.z hx) ε hε,Metric.tendsto_nhds.mp (hB.z hx) ε hε]
    with i ha hb t ht using side_mem (convex_ball _ ε) hb ha ht
theorem bridge_limit (hk : k ≠ 0)
    (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S) (hx : x ∈ core) (hs : x ∉ S)
    (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x ^ k)) :
    Tendsto (fun t : ι × ℝ => bridgeY k (Q t.1) (A t.1) (B t.1) x t.2)
      (L ×ˢ 𝓟 unit) (𝓝 (a.y x)) := by
  exact sheet_limit hk hy ((hB.y hx hs).comp tendsto_fst)
    (hq.limit.comp (tendsto_fst.prodMk (connector_limit hA hB (Ioo_subset_Icc_self hx))))
theorem bridge_regular (_hk : k ≠ 0) (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hx : x ∈ core) (hs : x ∉ S) (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x ^ k)) :
    ∀ᶠ i in L, ContinuousOn (bridgeY k (Q i) (A i) (B i) x) unit := by
  let z := fun t : ι × ℝ => connector k (Q t.1) (A t.1) (B t.1) x t.2
  let u := fun t : ι × ℝ => (B t.1).y x
  have hz : Tendsto (fun t => (t.1,z t)) (L ×ˢ 𝓟 unit) (L ×ˢ 𝓝 (a.z x)) :=
    tendsto_fst.prodMk (connector_limit hA hB (Ioo_subset_Icc_self hx))
  have hu : Tendsto u (L ×ˢ 𝓟 unit) (𝓝 (a.y x)) := (hB.y hx hs).comp tendsto_fst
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

theorem matching_interior (hk : k ≠ 0) (hA : Follows k L Q D A a S) (hB : Follows k L Q D B a S)
    (hx : x ∈ core) (hs : x ∉ S) (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x ^ k))
    (ho : IsOpen V) (hv : (a.z x,a.y x) ∈ V)
    (hh : ∀ᶠ i in L, Handles k (Q i) (E i) V (d i)) :
    ∀ᶠ i in L, (d i).matches (A i) (B i) x (bridge k (Q i) (A i) (B i) x) := by
  have hm := bridge_limit hk hA hB hx hs hy hq
  have hr := connector_limit hA hB (Ioo_subset_Icc_self hx)
  have he := (hr.prodMk_nhds hm).eventually (ho.mem_nhds hv)
  have hn := hm.eventually (eventually_ne_nhds hy)
  rw [eventually_prod_principal_iff] at he hn
  filter_upwards [hA.valid,hB.valid,join_near hk hy (hB.y hx hs) (hA.y hx hs),hh,hn,he,
    bridge_regular hk hA hB hx hs hy hq,(hB.y hx hs).eventually
      (eventually_ne_nhds hy)] with i ha hb heq h hi hv' hc hn'
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨_,_,hb⟩ := hb
  refine bridge_matches hx ?_ ?_ hc hi ?_
  · simp only [bridgeY,connector,side,Complex.ofReal_zero,zero_mul,add_zero,← hb.sheet x (Ioo_subset_Icc_self hx)]
    exact select_self hk hn'
  · simp only [bridgeY,connector,side,Complex.ofReal_one,one_mul,add_sub_cancel,← ha.sheet x (Ioo_subset_Icc_self hx)]
    exact heq
  · intro t ht
    exact h _ _ (hv' _ ht) (Or.inr ⟨hi t ht,select_pow hk hn' _⟩)


end Broken
end HeunSpectralTrees.LowContact.Motion

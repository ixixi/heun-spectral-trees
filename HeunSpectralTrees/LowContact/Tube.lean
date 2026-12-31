module
public import HeunSpectralTrees.LowContact.Join
import Mathlib.Tactic.Linarith

/-! # Uniform control of a family of short straight connectors -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q : ι → ℂ → ℂ} {D : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ}

def Node (k : ℕ) (q : ℂ → ℂ) (b z y : ℂ) :=
  (y=0 ∧ (z=0 ∨ z=b)) ∨ (y ≠ 0 ∧ y^k=q z)

structure Follows (k : ℕ) (L : Filter ι) (Q : ι → ℂ → ℂ) (D : ι → ℂ)
    (A : ι → Arc) (a : Arc) : Prop where
  valid : ∀ᶠ i in L, Admissible k (Q i) (D i) (A i)
  path : ∀ x ∈ unit, Tendsto (fun t : ι × ℝ => (A t.1).z t.2)
    (L ×ˢ 𝓝[unit] x) (𝓝 (a.z x))
  root : ∀ x ∈ core, Tendsto (fun t : ι × ℝ => (A t.1).y t.2)
    (L ×ˢ 𝓝[unit] x) (𝓝 (a.y x))

structure BaseNear (L : Filter ι) (Q : ι → ℂ → ℂ) (p y : ℂ) : Prop where
  limit : Tendsto (fun t : ι × ℂ => Q t.1 t.2) (L ×ˢ 𝓝 p) (𝓝 y)
  smooth : ∀ᶠ t : ι × ℂ in L ×ˢ 𝓝 p, DifferentiableAt ℂ (Q t.1) t.2

theorem Admissible.node {b : ℂ} {q : ℂ → ℂ} (ha : Admissible k q b a)
    (hx : x ∈ unit) : Node k q b (a.z x) (a.y x) := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h];exact Or.inl ⟨ha.left,Or.inl ha.start⟩
  rcases hx.2.eq_or_lt with h'|h'
  · rw [h'];exact Or.inl ⟨ha.right,Or.inr ha.finish⟩
  exact Or.inr ⟨ha.nz _ ⟨h,h'⟩,ha.sheet _ ⟨h,h'⟩⟩

theorem Follows.z (h : Follows k L Q D A a) (hx : x ∈ unit) :
    Tendsto (fun i => (A i).z x) L (𝓝 (a.z x)) :=
  (h.path _ hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx))

theorem Follows.y (h : Follows k L Q D A a) (hx : x ∈ core) :
    Tendsto (fun i => (A i).y x) L (𝓝 (a.y x)) :=
  (h.root _ hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (Ioo_subset_Icc_self hx)))

theorem connector_limit (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hx : x ∈ unit) :
    Tendsto (fun t : ι × ℝ => connector k (Q t.1) (A t.1) (B t.1) x t.2)
      (L ×ˢ 𝓟 unit) (𝓝 (a.z x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_prod_principal_iff]
  filter_upwards [Metric.tendsto_nhds.mp (hA.z hx) ε hε,Metric.tendsto_nhds.mp (hB.z hx) ε hε]
    with i ha hb t ht using side_mem (convex_ball _ ε) hb ha ht

theorem sheet_limit {u w : ι → ℂ} (hk : k ≠ 0) (hv : v ≠ 0)
    (hu : Tendsto u L (𝓝 v)) (hw : Tendsto w L (𝓝 (v^k))) :
    Tendsto (fun i => selectRoot k (u i) (w i)) L (𝓝 v) := by
  have h := hw.div (hu.pow k) (pow_ne_zero _ hv)
  have hn : v^k/v^k ∈ Complex.slitPlane := by rw [div_self (pow_ne_zero k hv)];simp
  have hh := hu.mul ((continuousAt_cpow_const (b := ((k:ℂ)⁻¹)) hn).tendsto.comp h)
  have he : v*((v^k/v^k)^((k:ℂ)⁻¹))=v := select_self hk hv
  rw [he] at hh
  exact hh

theorem bridge_limit (hk : k ≠ 0)
    (hA : Follows k L Q D A a) (hB : Follows k L Q D B a) (hx : x ∈ core)
    (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x ^ k)) :
    Tendsto (fun t : ι × ℝ => bridgeY k (Q t.1) (A t.1) (B t.1) x t.2)
      (L ×ˢ 𝓟 unit) (𝓝 (a.y x)) := by
  exact sheet_limit hk hy ((hB.y hx).comp tendsto_fst)
    (hq.limit.comp (tendsto_fst.prodMk (connector_limit hA hB (Ioo_subset_Icc_self hx))))

end HeunSpectralTrees.LowContact.Motion

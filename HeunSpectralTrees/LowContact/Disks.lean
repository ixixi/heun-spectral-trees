module
public import HeunSpectralTrees.LowContact.Homotopy
import Mathlib.Tactic.Linarith

/-! # Common small disks for local branches -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q : ι → ℂ → ℂ} {D : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)}

theorem common_disk {P : ι → ℂ → Prop}
    (h : ∀ᶠ t : ι × ℂ in L ×ˢ 𝓝 p, P t.1 t.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in L, ∀ z ∈ ball p r, P i z := by
  obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show {x | b x} ∈ 𝓝 p from hb)
  exact ⟨r,hr,ha.mono fun i hi => fun _ hz => he hi (h hz)⟩

theorem root_disk (hk : k ≠ 0) (hv : v ≠ 0) (hq : BaseNear L Q p (v^k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in L, ∃ H : ℂ → ℂ, ∀ z ∈ ball p r,
      DifferentiableAt ℂ H z ∧ H z ≠ 0 ∧ H z ^ k = Q i z ∧ H z=selectRoot k v (Q i z) := by
  have hh : v^k/v^k ∈ Complex.slitPlane := by rw [div_self (pow_ne_zero k hv)];simp
  have hn := (hq.limit.div_const (v^k)).eventually (Complex.isOpen_slitPlane.mem_nhds hh)
  have he := hq.limit.eventually (eventually_ne_nhds (pow_ne_zero k hv))
  obtain ⟨r,hr,h⟩ := common_disk (P := fun i z =>
      DifferentiableAt ℂ (Q i) z ∧ Q i z / v^k ∈ Complex.slitPlane ∧ Q i z ≠ 0)
    (hq.smooth.and (hn.and he))
  refine ⟨r,hr,h.mono fun i hi => ⟨selectRoot k v ∘ Q i,fun z hz => ?_⟩⟩
  obtain ⟨hd,hsl,hz'⟩ := hi z hz
  have hp := select_pow hk hv (Q i z)
  exact ⟨(select_diff hsl).comp z hd,
    fun e => hz' (hp.symm.trans (by rw [show selectRoot k v (Q i z) = 0 from e,zero_pow hk])),hp,rfl⟩

def horizontal (U : Set ℂ) (hU : IsOpen U) (h : Convex ℝ U) (H : ℂ → ℂ)
    (hd : ∀ z ∈ U, DifferentiableAt ℂ H z) : Patch where
  good z y := z ∈ U ∧ z ≠ 0 ∧ y ≠ 0 ∧ y=H z
  w z _ := z
  Y := H
  U := U
  b := 0
  e := 1
  ne := one_ne_zero
  opened := hU
  convex := h
  diff z hz := (hd z hz).differentiableWithinAt
  maps _ _ hz := hz.1
  pow _ _ _ := by simp
  cont _ _ _ _ := continuous_fst.continuousAt
  branch _ _ hz hy := False.elim (hz.2.2.1 hy)
  pull _ _ hz _ := by simp [hz.2.2.2]
  regular _ _ hz _ := hz.2.1

theorem patches (L : Filter ι) (P : ι → Patch → Prop)
    (h : ∀ᶠ i in L, ∃ d, P i d) : ∃ d : ι → Patch, ∀ᶠ i in L, P i (d i) := by
  classical
  let d₀ := horizontal univ isOpen_univ convex_univ (fun _ => 1)
    (fun _ _ => differentiableAt_const _)
  let d i := if e : ∃ j, P i j then e.choose else d₀
  exact ⟨d,h.mono fun i hi => by unfold d;rw [dite_eq_left hi];exact hi.choose_spec⟩

theorem regular_charts (hk : k ≠ 0) (hA : Follows k L Q D A a) (hB : Follows k L Q D B a)
    (hx : x ∈ core) (hc : ContinuousOn a.z unit) (hc' : ContinuousOn a.y core)
    (hz : a.z x ≠ 0) (hy : a.y x ≠ 0) (hq : BaseNear L Q (a.z x) (a.y x^k)) :
    LocalCharts k L Q D A B a x := by
  obtain ⟨r,hr,h⟩ := root_disk hk hy hq
  let Z := ball (a.z x) r ∩ {u | u ≠ 0}
  have hZ : IsOpen Z := isOpen_ball.inter isOpen_ne
  have hZ' : a.z x ∈ Z := ⟨mem_ball_self hr,hz⟩
  have ht := select_near hk hy (show Tendsto (fun w : ℂ => w) (𝓝 (a.y x)) (𝓝 (a.y x)) from tendsto_id)
  obtain ⟨Y,hY,hY',hy'⟩ := _root_.mem_nhds_iff.mp (show
    {w : ℂ | selectRoot k (a.y x) (w^k)=w ∧ w ≠ 0} ∈ 𝓝 (a.y x)
    from ht.and (eventually_ne_nhds hy))
  let V := Z ×ˢ Y
  have hv : V ∈ 𝓝 (a.z x,a.y x) := (hZ.prod hY').mem_nhds ⟨hZ',hy'⟩
  have hi := Ioo_subset_Icc_self hx
  have hv' : ∀ᶠ i in L, ∃ d, Handles k (Q i) (D i) V d := by
    filter_upwards [h] with i hi
    obtain ⟨H,hH⟩ := hi
    refine ⟨horizontal _ isOpen_ball (convex_ball _ _) H (fun z h => (hH z h).1),?_⟩
    rintro z y ⟨⟨hz,hz'⟩,hy⟩ he
    obtain ⟨h₁,h₂⟩ := hY hy
    obtain ⟨_,h₃⟩ := he.resolve_left fun h => h₂ h.1
    exact ⟨hz,hz',h₂,h₁.symm.trans (by rw [h₃];exact (hH z hz).2.2.2.symm)⟩
  obtain ⟨d,hd⟩ := patches L (fun i d => Handles k (Q i) (D i) V d) hv'
  exact ⟨V,d,hZ.prod hY',hd,((hc _ hi).prodMk
    (hc'.continuousAt (isOpen_Ioo.mem_nhds hx)).continuousWithinAt).eventually hv,
    (((hA.path x hi).prodMk_nhds (hA.root x hx)).eventually hv).and
      (((hB.path x hi).prodMk_nhds (hB.root x hx)).eventually hv)⟩

end HeunSpectralTrees.LowContact.Motion

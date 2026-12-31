module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # Measurable selection of a cluster point from a continuous sequence

Each parameter has its own compact bound. No distinguished branch,
subsequence common to all parameters or choice of eigenvalue labels is needed.
-/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Subsequence

open MeasureTheory Filter Topology Metric Set

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y]

def Admissible (s : ℕ → Set X) : Prop :=
  (∀ n, MeasurableSet (s n)) ∧ ∀ x, ∃ᶠ n in atTop, x ∈ s n

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem measurable_frequent (s : ℕ → Set X) (h : ∀ n, MeasurableSet (s n)) :
    MeasurableSet {x | ∃ᶠ n in atTop, x ∈ s n} := by
  have e : {x | ∃ᶠ n in atTop, x ∈ s n} = ⋂ m, ⋃ n ≥ m, s n := by
    ext x
    simp only [mem_ofPred_eq,frequently_atTop,mem_iInter,mem_iUnion,exists_prop]
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => h n

theorem refine_family (f : ℕ → X → Y) (hf : ∀ n, Continuous (f n))
    (hc : ∀ x, ∃ K : Set Y, IsCompact K ∧ ∀ n, f n x ∈ K)
    (s : ℕ → Set X) (hs : Admissible s) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℕ → Set X, Admissible t ∧ t ≤ s ∧
      ∀ x i j, x ∈ t i → x ∈ t j → dist (f i x) (f j x) < ε := by
  classical
  let V (m n : ℕ) := s n ∩ {x | dist (f n x) (f m x) < ε/2}
  have hv (m n : ℕ) : MeasurableSet (V m n) :=
    (hs.1 n).inter (isOpen_lt ((hf n).dist (hf m)) continuous_const).measurableSet
  let p (m : ℕ) (x : X) := ∃ᶠ n in atTop, x ∈ V m n
  have h (x : X) : ∃ m, p m x := by
    obtain ⟨K,hK,hx⟩ := hc x
    obtain ⟨φ,hφ,hsφ⟩ := extraction_of_frequently_atTop (hs.2 x)
    obtain ⟨y,_,ψ,hψ,hy⟩ := hK.tendsto_subseq (fun n => hx (φ n))
    have hy' := hy.eventually (ball_mem_nhds _ (by positivity : 0 < ε/4))
    obtain ⟨a,ha⟩ := hy'.exists
    refine ⟨φ (ψ a),frequently_atTop.mpr fun n => ?_⟩
    obtain ⟨b,hb,hbn⟩ := (hy'.and ((hφ.comp hψ).tendsto_atTop.eventually
      (eventually_ge_atTop n))).exists
    refine ⟨φ (ψ b),hbn,hsφ _,?_⟩
    have h₁ : dist (f (φ (ψ b)) x) y < ε/4 := mem_ball.mp hb
    have h₂ : dist (f (φ (ψ a)) x) y < ε/4 := mem_ball.mp ha
    have h₃ := dist_triangle_right (f (φ (ψ b)) x) (f (φ (ψ a)) x) y
    exact h₃.trans_lt (by linarith only [h₁,h₂])
  let i (x : X) := Nat.find (h x)
  have hi : Measurable i := measurable_find h fun m => measurable_frequent (V m) (hv m)
  let t (n : ℕ) := {x | x ∈ V (i x) n}
  have ht (n : ℕ) : MeasurableSet (t n) := by
    have e : t n = ⋃ m, i ⁻¹' {m} ∩ V m n := by
      ext x
      simp [t]
    rw [e]
    exact MeasurableSet.iUnion fun m => (hi (measurableSet_singleton _)).inter (hv m n)
  refine ⟨t,⟨ht,fun x => ?_⟩,fun _ _ h => h.1,?_⟩
  · exact (show p (i x) x from Nat.find_spec (h x))
  · intro x j k hj hk
    have h₁ : dist (f j x) (f (i x) x) < ε/2 := hj.2
    have h₂ : dist (f k x) (f (i x) x) < ε/2 := hk.2
    linarith [dist_triangle_right (f j x) (f k x) (f (i x) x)]

theorem measurable_cluster [MeasurableSpace Y] [BorelSpace Y]
    (f : ℕ → X → Y) (hf : ∀ n, Continuous (f n))
    (hc : ∀ x, ∃ K : Set Y, IsCompact K ∧ ∀ n, f n x ∈ K) :
    ∃ g : X → Y, Measurable g ∧ ∀ x, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
  classical
  let S := {t : ℕ → Set X // Admissible t}
  have step (n : ℕ) (s : S) : ∃ t : S, t.val ≤ s.val ∧
      ∀ x i j, x ∈ t.val i → x ∈ t.val j → dist (f i x) (f j x) < 1 / ((n:ℝ)+1) := by
    obtain ⟨t,ht,hst,he⟩ := refine_family f hf hc s.val s.property
      (by positivity : 0 < 1/((n:ℝ)+1))
    exact ⟨⟨t,ht⟩,hst,he⟩
  choose nextSet hnext using step
  let s : ℕ → S := Nat.rec ⟨fun _ => univ, fun _ => MeasurableSet.univ,
    fun _ => Frequently.of_forall (fun _ => Set.mem_univ _)⟩ nextSet
  have hs : Antitone (fun m => (s m).val) :=
    antitone_nat_of_succ_le fun n => (hnext n (s n)).1
  have h (m : ℕ) (x : X) : ∃ n, m ≤ n ∧ x ∈ (s m).val n :=
    frequently_atTop.mp ((s m).property.2 x) m
  let i (m : ℕ) (x : X) := Nat.find (h m x)
  have hi (m : ℕ) : Measurable (fun x => f (i m x) x) := by
    apply Measurable.find (f := f) (p := fun n x => m ≤ n ∧ x ∈ (s m).val n)
      (fun n => (hf n).measurable) _ (h m)
    intro n
    exact (MeasurableSet.const _).inter ((s m).property.1 n)
  have hcauchy (x : X) : CauchySeq (fun n => f (i n x) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually
      (gt_mem_nhds he)).exists
    refine ⟨n+1,fun j hj k hk => ?_⟩
    exact ((hnext n (s n)).2 x _ _ (hs hj _ (Nat.find_spec (h j x)).2)
      (hs hk _ (Nat.find_spec (h k x)).2)).trans hn
  have hlim (x : X) : ∃ y, Tendsto (fun n => f (i n x) x) atTop (𝓝 y) := by
    obtain ⟨K,hK,hx⟩ := hc x
    obtain ⟨y,_,φ,hφ,hy⟩ := hK.tendsto_subseq (fun n => hx (i n x))
    exact ⟨y,tendsto_nhds_of_cauchySeq_of_subseq (hcauchy x) hφ.tendsto_atTop hy⟩
  choose g hg using hlim
  refine ⟨g,measurable_of_tendsto_metrizable hi (tendsto_pi_nhds.mpr hg),
    fun x => ⟨fun n => i n x,?_,hg x⟩⟩
  exact tendsto_atTop_mono (fun n => (Nat.find_spec (h n x)).1) tendsto_id

end HeunSpectralTrees.Subsequence

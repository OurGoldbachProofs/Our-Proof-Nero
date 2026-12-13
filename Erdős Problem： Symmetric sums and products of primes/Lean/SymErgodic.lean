import SymErgodicBirkGeneral
import SymErgodicFiber
import SymErgodicApprox
import SymErgodicReduce
open MeasureTheory ProbabilityTheory MeasurableSpace Filter Topology Set
open scoped ENNReal ProbabilityTheory
namespace SymPrime
variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X] {T : X → X}
  {μ : Measure X} [IsProbabilityMeasure μ]

private theorem countable_pi :
    ∃ C : Set (Set X), C.Countable ∧ m = generateFrom C ∧ IsPiSystem C := by
  classical
  let S := countableGeneratingSet X
  have : Countable S := (countable_countableGeneratingSet (α := X)).to_subtype
  let f (s : Finset S) : Set X := ⋂ a ∈ s, a.val
  refine ⟨Set.range f, Set.countable_range f, le_antisymm ?_ ?_, ?_⟩
  · conv_lhs => rw [← generateFrom_countableGeneratingSet (α := X)]
    apply generateFrom_le
    intro s hs
    exact measurableSet_generateFrom ⟨{⟨s,hs⟩},by ext x; simp only [f, Set.mem_iInter, Finset.mem_singleton, forall_eq]⟩
  · apply generateFrom_le
    rintro s ⟨a,rfl⟩
    exact MeasurableSet.biInter (Finset.countable_toSet a) fun i _ =>
      measurableSet_countableGeneratingSet i.property
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
    exact ⟨a ∪ b, by ext x; simp [f, or_imp, forall_and]⟩

private theorem component_average (hp : MeasurePreserving T μ μ)
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ᵐ y ∂condExpKernel μ (invField T) x,
      Tendsto (fun n => birkhoffAverage ℝ T (s.indicator (fun _ => (1 : ℝ))) n y) atTop (𝓝 c) := by
  classical
  let f := s.indicator (fun _ => (1 : ℝ))
  let u (x : X) (n : ℕ) := birkhoffAverage ℝ T f n x
  have mf : Measurable f := measurable_const.indicator hs
  have mu (n : ℕ) : Measurable (fun x => u x n) := by
    change Measurable (fun x => (↑n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] x))
    exact measurable_const.mul (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
        mf.comp (hp.measurable.iterate i))
  let v (x : X) := limsup (u x) atTop
  have hi (x : X) : IsBoundedUnder (· ≤ ·) atTop (u x) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (↑n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] x) ≤ 1
    rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < n),mul_one]
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := by
        exact Finset.sum_le_sum fun i _ => by simp [f,Set.indicator]; split <;> norm_num
      _ = _ := by simp
  have lo (x : X) : IsBoundedUnder (· ≥ ·) atTop (u x) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    apply Eventually.of_forall
    intro n
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have le (x y : X) (h : Tendsto (fun n => u x n - u y n) atTop (𝓝 0)) : v x ≤ v y := by
    by_contra! e
    obtain ⟨a,ha,hb⟩ := exists_between e
    obtain ⟨b,hc,hd⟩ := exists_between hb
    obtain ⟨n,n1,n2,n3⟩ := ((frequently_lt_of_lt_limsup (lo x).isCoboundedUnder_le hd).and_eventually
      ((eventually_lt_of_limsup_lt ha (hi y)).and (h.eventually (gt_mem_nhds (sub_pos.mpr hc))))).exists
    change u x n - u y n < b - a at n3
    linarith
  have mv : Measurable[invField T] v := by
    have mv' : Measurable v := Measurable.limsup mu
    intro a ha
    apply measurableSet_invField.mpr
    refine ⟨mv' ha,?_⟩
    ext x
    have bd : Bornology.IsBounded (Set.range f) := by
      apply (Set.finite_singleton (1:ℝ) |>.insert 0).isBounded.subset
      rintro _ ⟨y,rfl⟩
      by_cases hy : y ∈ s <;> simp [f,hy]
    have d := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ bd T x
    have eq : v (T x) = v x := le_antisymm (le _ _ d) (le _ _ (by simpa [u] using d.neg))
    change v (T x) ∈ a ↔ v x ∈ a
    rw [eq]
  have ha : ∀ᵐ x ∂μ, Tendsto (u x) atTop (𝓝 (v x)) := by
    filter_upwards [birkGeneral hp hs] with x hx
    obtain ⟨c,hc⟩ := hx
    change Tendsto (u x) atTop (𝓝 c) at hc
    exact (show v x = c from hc.limsup_eq).symm ▸ hc
  have hb : ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ (invField T) x, Tendsto (u y) atTop (𝓝 (v y)) := by
    apply ae_of_ae_trim (invField_le T)
    apply Measure.ae_ae_of_ae_comp
    rwa [condExpKernel_comp_trim]
  filter_upwards [hb,ae_fiber μ T mv] with x hx e
  refine ⟨v x,?_⟩
  filter_upwards [hx,e] with y hy eq
  rw [← eq]
  exact hy

theorem component_ergodic (hp : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, Ergodic T (condExpKernel μ (invField T) x) := by
  obtain ⟨C,hc,gen,pi⟩ := countable_pi (X := X)
  have : Countable C := hc.to_subtype
  have hs (s : C) : MeasurableSet s.val := by
    rw [gen]
    exact measurableSet_generateFrom s.property
  filter_upwards [ae_preserving hp,ae_all_iff.mpr (fun s : C => component_average hp (hs s))] with x hx h
  apply ergodic_of_pi_average hx gen pi
  intro s hs'
  obtain ⟨c,hc⟩ := h ⟨s,hs'⟩
  exact ⟨c,id,tendsto_id,hc⟩
#print axioms component_ergodic
theorem ergodic_reduce (hp : MeasurePreserving T μ μ)
    {p q : X → Prop} (mp : MeasurableSet {x | p x}) (hq : ∀ᵐ x ∂μ, q x)
    {f : X → ℝ} (hf : Integrable f μ) {I : Type} [Countable I] {g : I → ℕ → Set X}
    (gm : ∀ i j, MeasurableSet (g i j)) (gs : ∀ i, (∑' j, μ (g i j)) ≠ ⊤)
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → Ergodic T ν → (∀ᵐ x ∂ν, q x) →
      Integrable f ν → (∀ i, (∑' j, ν (g i j)) ≠ ⊤) → ∀ᵐ x ∂ν, p x) :
    ∀ᵐ x ∂μ, p x :=
  ergodic_reduce_aux hp (component_ergodic hp) mp hq hf gm gs h
#print axioms ergodic_reduce
end SymPrime

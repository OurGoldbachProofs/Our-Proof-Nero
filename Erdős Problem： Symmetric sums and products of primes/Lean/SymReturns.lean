import SymBase
import SymReturnsTorus
import SymReturnsNoDecay
import SymReturnsVisits
import SymReturnsSelect
open MeasureTheory Filter Topology SymPrime
open scoped ENNReal Classical
namespace SymReturns
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem shifted (m n : ℕ) (ω : Ω) :
    shift n (shift m ω) = shift (↑(m+n : ℕ)) ω := by
  ext j
  simp only [shift, Nat.cast_add, zero_add]
  rw [show j + n + (m : ℤ) = j + (m + (n : ℤ)) by omega,
      show (n : ℤ) + m = m + (n : ℤ) by omega]
  ring

theorem conflict (inv : ∀ n : ℕ, MeasurePreserving (shift n) μ μ)
    {f : Ω → ℝ} {a σ : ℝ} (ha : 0 ≤ a) (hs : |σ| = 1)
    (transfer : ∀ᵐ ω ∂μ, ∀ n : ℤ, σ * (ω n - a*n) = f (shift n ω) - f ω)
    {d L : ℕ} {π : Ω → (Fin d → AddCircle (1 : ℝ))} {α : Fin d → AddCircle (1 : ℝ)}
    {E : Set Ω} (me : MeasurableSet E) (pos : 0 < μ E)
    (rot : ∀ ω ∈ E, ∀ n : ℕ, π (shift n ω) = π ω + n • α)
    (hold : ∀ x ∈ E, ∀ y ∈ E, ∀ s : ℕ, dist (π x) (π y) < ((2:ℝ)⁻¹)^((s+1)*L) →
      |f x - f y| < ((2:ℝ)⁻¹)^s)
    (meas : ∀ D r q M s, MeasurableSet {ω | near D r q M s ω})
    (avoid : ∀ D r q M : ℕ, 0 < D → D + 1 < r → r < q → 0 < M →
      Tendsto (fun s => μ {ω | near D r q M s ω}) atTop (𝓝 0)) : False := by
  obtain ⟨G,sub,mg,full⟩ := exists_measurable_superset_of_null transfer
  have ep : 0 < μ (E \ G) := by
    rw [measure_sdiff_null full]
    exact pos
  obtain ⟨D,hd,recurAt⟩ := torus d L α
  obtain ⟨q,hq,count⟩ := visits μ (E \ G) (me.diff mg) ep (D+2)
  obtain ⟨M,hm⟩ := exists_nat_gt a
  have mp : 0 < M := by exact_mod_cast ha.trans_lt hm
  apply no_decay (fun s => {ω | near D (D+2) q M s ω}) q (meas _ _ _ _)
    (ENNReal.div_pos ep.ne' (by norm_num : (2:ℝ≥0∞) ≠ ∞)) _ (avoid D (D+2) q M hd (by omega) hq mp)
  filter_upwards [recurAt q] with s hs'
  obtain ⟨h,hh,upper,small⟩ := hs'
  let T := fun j : ℕ => shift (↑(j*h : ℕ))
  have hp : ∀ j, MeasurePreserving (T j) μ μ := fun j => inv (j*h)
  refine ⟨T,hp,(count T hp).trans (measure_mono ?_)⟩
  intro ω hw
  obtain ⟨m,mq,mem,j,hj,hj'⟩ :=
    @select (D+2) q (fun j => T j ω ∈ E \ G) (fun a => Classical.propDecidable _) hw
  refine Set.mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr mq,?_⟩
  let x := T m ω
  have tr : ∀ n : ℤ, σ * (x n - a*n) = f (shift n x) - f x :=
    Classical.byContradiction fun hn => mem.2 (sub hn)
  refine ⟨h,j,a*h,hh,hj,fun i => ⟨(hj' i).1,(hj' i).2.1⟩,by positivity,?_,?_⟩
  · exact mul_le_mul hm.le (by exact_mod_cast upper) (by positivity) (by positivity)
  intro i
  have y : shift (↑(j i*h : ℕ)) x ∈ E := by
    unfold x T
    rw [shifted, ← Nat.add_mul]
    exact (hj' i).2.2.1
  have close := hold _ y x mem.1 s (by
    rw [rot x mem.1 (j i * h)]
    simpa using (show dist (π x + (j i*h) • α) (π x + 0) < _ from
      (dist_add_left _ _ _).trans_lt (small _ (hj' i).2.1)))
  rw [← tr,abs_mul,hs,one_mul,Int.cast_natCast,Nat.cast_mul (j i) h (α := ℝ)] at close
  rw [mul_left_comm a (j i : ℝ)] at close
  exact close

#print axioms conflict
end SymReturns

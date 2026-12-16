import Q484.Spectral.SweepMesh

namespace Q484.Spectral
open MeasureTheory
open scoped Classical
noncomputable section

variable {D K I : Type*} [MeasurableSpace D] {μ : Measure D} [IsFiniteMeasure μ]

def sweepTests (g : D → ℝ × ℝ) (x y : K → ℝ × ℝ) (d : D) (k : K) : Bool :=
  if sweepProjection (g d) (x k) ≤ sweepProjection (g d) (y k) then true else false

theorem sweepTests_measurable [Fintype K] (g : D → ℝ × ℝ) (hg : Measurable g)
    (x y : K → ℝ × ℝ) (b : K → Bool) :
    MeasurableSet {d | sweepTests g x y d = b} := by
  have hp (p : ℝ × ℝ) : Measurable (fun d => sweepProjection (g d) p) :=
    (hg.fst.mul measurable_const).add (hg.snd.mul measurable_const)
  have he : {d | sweepTests g x y d = b} =
      ⋂ k, {d | sweepTests g x y d k = b k} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro k
  have hm := measurableSet_le (hp (x k)) (hp (y k))
  cases h : b k
  · simpa [sweepTests, Set.compl_setOf] using hm.compl
  · simpa [sweepTests] using hm

theorem sweepTests_integrable [Fintype K] (g : D → ℝ × ℝ) (hg : Measurable g)
    (hx : ∀ d, |(g d).1| ≤ 1) (hy : ∀ d, |(g d).2| ≤ 1)
    (x y : K → ℝ × ℝ) (select : (K → Bool) → Finset I)
    (bits : I → ℝ) (q : I → ℝ × ℝ) :
    Integrable (fun d => ∑ i ∈ select (sweepTests g x y d),
      sweepProjection (g d) (q i) * bits i) μ := by
  have hcoord (f : D → ℝ) (hf : Measurable f) (h : ∀ d, |f d| ≤ 1) :
      Integrable f μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun d => by simpa using h d
  have hsum (J : Finset I) : Integrable (fun d => ∑ i ∈ J,
      sweepProjection (g d) (q i) * bits i) μ := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((((hcoord _ hg.fst hx).mul_const (q i).1).add
        ((hcoord _ hg.snd hy).mul_const (q i).2)).mul_const (bits i)).add ih
  let V := fun (b : K → Bool) => Set.indicator {d | sweepTests g x y d = b}
    (fun d => ∑ i ∈ select b, sweepProjection (g d) (q i) * bits i)
  have hpart (J : Finset (K → Bool)) : Integrable (fun d => ∑ b ∈ J, V b d) μ := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert b J hb ih =>
      simp only [Finset.sum_insert hb]
      exact ((hsum (select b)).indicator (sweepTests_measurable g hg x y b)).add ih
  have he : (fun d => ∑ i ∈ select (sweepTests g x y d),
      sweepProjection (g d) (q i) * bits i) = fun d => ∑ b, V b d := by
    funext d
    rw [Finset.sum_eq_single (sweepTests g x y d)]
    · simp [V]
    · intro b _ hb
      simp [V, Ne.symm hb]
    · simp
  rw [he]
  exact hpart _

theorem sweepMesh_of_tests [Fintype K] {δ : ℝ} (hδ : 0 < δ)
    (g : D → ℝ × ℝ) (hg : Measurable g)
    (hx : ∀ d, |(g d).1| ≤ 1) (hy : ∀ d, |(g d).2| ≤ 1)
    (x y : K → ℝ × ℝ) (select : (K → Bool) → Finset I)
    (p : I → ℝ × ℝ) (bits : I → ℝ) (hb : ∀ i, 0 ≤ bits i)
    (B : ℝ) (hB : ∀ d, ∑ i ∈ select (sweepTests g x y d), bits i ≤ B) :
    |(∫ d, ∑ i ∈ select (sweepTests g x y d), sweepProjection (g d) (p i) * bits i ∂μ) -
      ∫ d, ∑ i ∈ select (sweepTests g x y d),
        sweepProjection (g d) (sweepSnap δ (p i)) * bits i ∂μ| ≤
      μ.real Set.univ * (2 * δ * B) :=
  sweepMesh_integral hδ (fun d => select (sweepTests g x y d)) p bits hb g hx hy B hB
    (sweepTests_integrable g hg hx hy x y select bits)

end
end Q484.Spectral

import Q484.AddChange.Pivot
import Q484.AddChange.Cost

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.AddChange Q484.Main
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local

private theorem otherSmallSum {F P : Type} [Field F] [NumberField F]
    (v : FinitePlace F) (S : Finset P) (f : P → F) (h : ∀ t ∈ S, v (f t) < 1) :
    v (∑ t ∈ S, f t) < 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [Finset.sum_insert ht]
    exact (map_add_le_max v _ _).trans_lt (max_lt (h t (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000 in
theorem otherPivot {K F I P : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    [Fintype I] {A : AbelianVariety K} (e : A.variety.left ⟶ space I K)
    (i : I) (v : FinitePlace F) (S : Finset P) (Y : P → A.pointsOver F) (k : P → I)
    (h : ∀ t, (Y t).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k t))
    (hm : ∀ t ∈ S, ∀ j, v (pivotRatios e (k t) (Y t) (h t) j) ≤ 1)
    (a : P → F) (H : ℝ)
    (cert : (1 : F) = ∑ t ∈ S, a t * pivotRatios e (k t) (Y t) (h t) i)
    (ha : ∀ t ∈ S, v (a t) ≤ Real.exp H) :
    ∃ t ∈ S, pivotRatios e (k t) (Y t) (h t) i ≠ 0 ∧
      ∃ hi : (Y t).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i,
        logSize (pivotRatios e i (Y t) hi) v.1 ≤ H := by
  have hit : ∃ t ∈ S, 1 ≤ v (a t * pivotRatios e (k t) (Y t) (h t) i) := by
    by_contra! hn
    have hs := otherSmallSum v S (fun t => a t * pivotRatios e (k t) (Y t) (h t) i) hn
    rw [← cert, map_one] at hs
    exact lt_irrefl _ hs
  obtain ⟨t,ht,htv⟩ := hit
  rw [map_mul] at htv
  have hn : pivotRatios e (k t) (Y t) (h t) i ≠ 0 := by
    intro hz
    rw [hz, map_zero, mul_zero] at htv
    exact one_pos.not_ge htv
  letI := v.1.toNormedField
  have eq (l : I) (hl : (Y t).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K l) (j : I) :
      pivotRatios e l (Y t) hl j = affineCoord ((Y t).toMul.left ≫ e) l hl j :=
    chartEval e l (Y t).toMul hl j
  have hi : (Y t).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i :=
    (affineCoord_ne ((Y t).toMul.left ≫ e) (k t) (h t) i).mp
      (by rw [← eq]; exact hn)
  refine ⟨t,ht,hn,hi,?_⟩
  have hu : 1 ≤ Real.exp H * v (pivotRatios e (k t) (Y t) (h t) i) :=
    htv.trans (mul_le_mul_of_nonneg_right (ha t ht) (NonnegHomClass.apply_nonneg v _))
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le
    (one_le_size (pivotRatios e i (Y t) hi) v.1))).mpr
  apply ciSup_le
  intro j
  cases j with
  | none =>
    change v (1 : F) ≤ Real.exp H
    rw [map_one]
    exact hu.trans ((mul_le_mul_of_nonneg_left (hm t ht i) (Real.exp_pos H).le).trans_eq
      (mul_one _))
  | some j =>
    change v (pivotRatios e i (Y t) hi j) ≤ Real.exp H
    have he : pivotRatios e (k t) (Y t) (h t) j =
        pivotRatios e (k t) (Y t) (h t) i * pivotRatios e i (Y t) hi j := by
      rw [eq, eq, eq]
      exact affineCoord_mul _ _ _ _ _ _
    have hj := hm t ht j
    rw [he, map_mul, mul_comm] at hj
    exact le_of_mul_le_mul_right (hj.trans hu) (v.1.pos hn)

set_option maxHeartbeats 1600000 in
theorem otherPivotCoordinates {K F I P : Type} [Field K] [Field F] [NumberField F]
    [Algebra K F] [Fintype I] {A : AbelianVariety K} (e : A.variety.left ⟶ space I K)
    (v : FinitePlace F) (Y : P → A.pointsOver F) :
    ∃ k : P → I, ∃ h : ∀ t, (Y t).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k t),
      ∀ t j, v (pivotRatios e (k t) (Y t) (h t) j) ≤ 1 := by
  letI := v.1.toNormedField
  let c := fun t => Q484.AddSection.chosenChart e (Y t)
  refine ⟨fun t => (c t).idx, fun t => (c t).mem, ?_⟩
  intro t j
  have hr : pivotRatios e (c t).idx (Y t) (c t).mem j = (c t).coord j := by
    have he := (c t).normed.chart (c t).idx (c t).mem j
    rw [(c t).unit, one_mul] at he
    exact (chartEval e (c t).idx (Y t).toMul (c t).mem j).trans he.symm
  rw [hr]
  exact (c t).normed.bound j

end Q484.Local


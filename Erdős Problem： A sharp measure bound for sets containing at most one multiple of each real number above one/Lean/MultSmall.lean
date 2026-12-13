import MultDefs

open Set MeasureTheory
open scoped ENNReal
namespace Multiples

private theorem upper_half_admissible {T : ℝ} (k : T ≤ 3) :
    Admissible (Ioc (T / 2) T) := by
  intro x hx m n hm hn mx nx
  have bound (i : ℕ) (hi : (i : ℝ) * x ∈ Ioc (T / 2) T) : i < 3 := by
    have lt : (i : ℝ) < 3 := by
      by_contra! h
      linarith [hi.2, mul_le_mul_of_nonneg_right h (show 0 ≤ x by linarith)]
    exact_mod_cast lt
  have hm' := bound m mx
  have hn' := bound n nx
  by_contra ne
  rcases (show (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num [mem_Ioc] at mx nx
    linarith
  · norm_num [mem_Ioc] at mx nx
    linarith

theorem sharp_one (T : ℝ) (_h : 1 ≤ T) (k : T ≤ 2) : Sharp (Ioc 1 T) (T - 1) := by
  refine ⟨⟨Ioc 1 T,measurableSet_Ioc,Subset.rfl,?_,Real.volume_Ioc⟩,?_⟩
  · have sub : Ioc 1 T ⊆ Ioc (T / 2) T :=
      fun _ hz => ⟨by linarith [hz.1],hz.2⟩
    intro x hx m n hm hn mx nx
    exact upper_half_admissible (T := T) (by linarith) x hx m n hm hn (sub mx) (sub nx)
  · rintro _ ⟨S,_,sub,_,rfl⟩
    exact (measure_mono sub).trans_eq Real.volume_Ioc

private theorem half_bound {T : ℝ} (k : T ≤ 3) {S : Set ℝ}
    (meas : MeasurableSet S) (sub : S ⊆ Ioc 1 T) (adm : Admissible S) :
    volume S ≤ ENNReal.ofReal (T / 2) := by
  let lower := S ∩ Ioc 1 (T / 2)
  let upper := S ∩ Ioc (T / 2) T
  let doubles := ((2 : ℝ)⁻¹ * ·) ⁻¹' lower
  have split : S ⊆ lower ∪ upper := by
    intro y hy
    rcases le_or_gt y (T / 2) with le | gt
    · exact Or.inl ⟨hy,(sub hy).1,le⟩
    · exact Or.inr ⟨hy,gt,(sub hy).2⟩
  have apart : Disjoint doubles upper := by
    rw [Set.disjoint_left]
    intro y hy hz
    change (2 : ℝ)⁻¹ * y ∈ lower at hy
    have eq := adm (2⁻¹ * y) hy.2.1 1 2 (by decide) (by decide)
      (by simpa using hy.1) (by norm_num; convert hz.1 using 1; ring)
    exact (by decide : (1 : ℕ) ≠ 2) eq
  have inside : doubles ∪ upper ⊆ Ioc (T / 2) T := by
    rintro y (hy|hy)
    · change (2 : ℝ)⁻¹ * y ∈ lower at hy
      constructor <;> linarith [hy.2.1,hy.2.2]
    · exact hy.2
  have scale : volume doubles = 2 * volume lower := by
    rw [show doubles = ((2 : ℝ)⁻¹ * ·) ⁻¹' lower by rfl,
      Real.volume_preimage_mul_left (by norm_num)]
    norm_num
  calc
    volume S ≤ volume lower + volume upper :=
      (measure_mono split).trans (measure_union_le _ _)
    _ ≤ volume doubles + volume upper := by
      rw [scale,two_mul]
      exact add_le_add (le_add_self) le_rfl
    _ = volume (doubles ∪ upper) :=
      (measure_union apart (meas.inter measurableSet_Ioc)).symm
    _ ≤ volume (Ioc (T / 2) T) := measure_mono inside
    _ = ENNReal.ofReal (T / 2) := by rw [Real.volume_Ioc]; congr 1; ring

theorem sharp_two (T : ℝ) (h : 2 ≤ T) (k : T ≤ 3) : Sharp (Ioc 1 T) (T / 2) := by
  refine ⟨⟨Ioc (T / 2) T,measurableSet_Ioc,?_,upper_half_admissible k,?_⟩,?_⟩
  · exact fun _ hz => ⟨by linarith [hz.1],hz.2⟩
  · rw [Real.volume_Ioc]; congr 1; ring
  · rintro _ ⟨S,meas,sub,adm,rfl⟩
    exact half_bound k meas sub adm

#print axioms sharp_one
#print axioms sharp_two
end Multiples


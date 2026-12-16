import Q484.Compression.Model
import Q484.Smooth.PathBound

namespace Q484.Compression
open Q484.Tensor Q484.Smooth
variable {I P A L η : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq I] [DecidableEq A]

theorem station_norm (T : L → Matrix P P ℂ) (terms : List (ℂ × List L))
    (B : ℝ) (hB : 1 ≤ B) (h : ∀ l i j, ‖T l i j‖ ≤ B) (i j : P) :
    ‖station T terms i j‖ ≤ (terms.map fun t => ‖t.1‖ *
      ((Fintype.card P : ℝ)^t.2.length * B^(t.2.length+1))).sum := by
  unfold station
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hI (a : P) : ‖(1 : Matrix P P ℂ) a j‖ ≤ B := by
      by_cases hj : a = j <;> simp [Matrix.one_apply,hj,hB,zero_le_one.trans hB]
    have hh (M : Matrix P P ℂ) (hm : M ∈ t.2.map T) : ∀ a b, ‖M a b‖ ≤ B := by
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
      exact h l
    simpa only [Matrix.mul_one,List.length_map] using
      pathEntry_bound (1 : Matrix P P ℂ) j (t.2.map T) i B hI hh

theorem mode_norm (I : Type*) [DecidableEq I] (T : L → A → Matrix P P ℂ)
    (terms : List (ℂ × List L)) (B D : ℝ) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (h : ∀ l a i j, ‖T l a i j‖ ≤ B)
    (hc : (terms.map fun t => ‖t.1‖ * ((Fintype.card P : ℝ)^t.2.length *
      B^(t.2.length+1))).sum ≤ D) (i j : (P × A) × I) :
    ‖repeatedBlock I (Matrix.blockDiagonal fun a => station (fun l => T l a) terms) i j‖ ≤ D := by
  simp only [repeatedBlock, Matrix.blockDiagonal_apply]
  split
  · split
    · exact (station_norm _ terms B hB (fun l => h l _) _ _).trans hc
    · simpa using hD
  · simpa using hD

theorem mode_letter_norm (s : Finset η) (v : η → ℂ) (Q : η → Matrix P P ℂ)
    (C : η → ℝ) (hv : ∀ k ∈ s, ‖v k‖ ≤ 1)
    (hq : ∀ k ∈ s, ∀ i j, ‖Q k i j‖ ≤ C k) (i j : P) :
    ‖(∑ k ∈ s, v k • Q k) i j‖ ≤ ∑ k ∈ s, C k := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Matrix.smul_apply, smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv k hk)).trans (hq k hk i j)

end Q484.Compression

import Q484.Arch.Localization

namespace Q484.ChartPhysical
open Q484.Arch
set_option maxHeartbeats 1200000

private theorem mul_entry_bound {X Y Z : Type*} [Fintype X]
    (A : Matrix Y X ℂ) (B : Matrix X Z ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a * b) (fun x _ => h x)

theorem signedRank {α X : Type*} [Fintype α] [DecidableEq α] [Fintype X] [DecidableEq X]
    {d N L R m H bits r bad : ℕ} (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ u, ‖c u‖ ≤ (2 : ℝ) ^ H)
    (A Z F D E : Matrix X X ℂ)
    (U : Matrix (α × (Fin d → Fin N)) X ℂ)
    (V : Matrix X (α × (Fin d → Fin N)) ℂ)
    (hz : Z = F + D + E) (hdiff : (A - Z).rank ≤ r) (hd : D.rank ≤ bad)
    (he : ∀ i j, ‖E i j‖ ≤ (1 / 2 : ℝ)^bits)
    {a u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hU : ∀ i j, ‖U i j‖ ≤ u) (hV : ∀ i j, ‖V i j‖ ≤ v)
    (hshift : ∀ x ∉ boxBad α d (axisBad N L R), ∀ y,
      (U * F * V) y x = (∑ w ∈ retainedModes d L, c w • modeMatrix (frequency ν) w) y x) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α × (Fin d → Fin N))
    let n := Fintype.card (α × (Fin d → Fin N))
    let k := (Fintype.card X : ℝ)
    ∃ B C : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ,
      U * (A - E) * V = B + C ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      C.rank ≤ 2 * d * n / R^40 + r + bad ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ k * (1 / 2 : ℝ)^bits ∧
      ‖T (U * E * V)‖ ≤ n * (k^2 * (u * (1 / 2 : ℝ)^bits * v)) ∧
      ‖T B‖ ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H ∧
      ‖T C‖ ≤ n * (k^2 * (u * (a + (1 / 2 : ℝ)^bits) * v)) +
        (2 * (m : ℝ)^2 + 1)^d * 2^H := by
  intro T n k
  have hnorm (W : Matrix X X ℂ) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ i j, ‖W i j‖ ≤ b) :
      ‖T (U * W * V)‖ ≤ n * (k^2 * (u * b * v)) := by
    apply jetMatrix_opNorm_le _ (by unfold k; positivity)
    intro i j
    exact (mul_entry_bound _ _ (mul_entry_bound _ _ hU hw) hV i j).trans
      (le_of_eq (by unfold k; ring))
  obtain ⟨B,hdiag,hrank,hmB,_⟩ :=
    retained_localization ν hν hl hr hn hm c hc (U * F * V) hshift
  refine ⟨B, U * (A - E) * V - B, by abel, hdiag, ?_,
    jetMatrix_opNorm_le E (by positivity) he, hnorm E (by positivity) he, hmB, ?_⟩
  · have herror : (A - E - F).rank ≤ r + bad := by
      rw [show A - E - F = (A - Z) + D by rw [hz]; abel]
      exact (Tensor.rankSumBound _ _).trans (Nat.add_le_add hdiff hd)
    have hid : U * (A - E) * V - B = (U * F * V - B) + U * (A - E - F) * V := by
      rw [Matrix.mul_sub U (A - E) F, Matrix.sub_mul]
      abel
    rw [hid, Nat.add_assoc]
    exact (Tensor.rankSumBound _ _).trans (Nat.add_le_add
      ((Nat.le_div_iff_mul_le (pow_pos hr 40)).mpr hrank)
      ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans herror)))
  · rw [map_sub]
    refine (norm_sub_le _ _).trans (add_le_add (hnorm _ (by positivity) ?_) hmB)
    intro i j
    exact (norm_sub_le _ _).trans (add_le_add (hA i j) (he i j))

#print axioms signedRank
end Q484.ChartPhysical

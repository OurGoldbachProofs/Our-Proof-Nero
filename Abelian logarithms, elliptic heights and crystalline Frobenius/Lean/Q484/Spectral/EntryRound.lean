import Q484.Spectral.OperatorPower

namespace Q484.Spectral
open scoped Matrix.Norms.Operator

theorem entry_op_error {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i j, ‖A i j - B i j‖ ≤ r) :
    ‖A - B‖ ≤ Fintype.card β * r := by
  rw [Matrix.linfty_opNorm_def]
  have rows (i : α) : (∑ j, ‖(A - B) i j‖) ≤ Fintype.card β * r := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j)
  have hsup : (Finset.univ.sup fun i => ∑ j, ‖(A - B) i j‖₊) ≤
      (⟨(Fintype.card β : ℝ) * r, by positivity⟩ : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    apply NNReal.coe_le_coe.mp
    change ((∑ j, ‖(A - B) i j‖₊ : NNReal) : ℝ) ≤ (Fintype.card β : ℝ) * r
    simpa using rows i
  exact NNReal.coe_le_coe.mpr hsup
variable {J Ω : Type*} [Fintype J] [Fintype Ω]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem entryRound_weighted_power (A B : Ω → J → Matrix Unit κ ℂ)
    (s : Ω → J → List (Matrix κ κ ℂ × Matrix κ κ ℂ))
    (X Y : Ω → J → Matrix κ Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hwidth : (Fintype.card κ : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))) (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (he : ∀ i j a b, ‖A i j a b - B i j a b‖ ≤ r)
    (hs : ∀ i j, ∀ p ∈ s i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ∀ a b, ‖p.1 a b - p.2 a b‖ ≤ r)
    (hy : ∀ i j, ‖Y i j‖ ≤ M)
    (hx : ∀ i j a b, ‖X i j a b - Y i j a b‖ ≤ r)
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P)) :
    ‖∑ i, c i • (powerVector (T i) t - powerVector (Z i) t)‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) := by

  refine opRound_weighted_power A B s X Y T Z c t bits M R P D L H hm hp ht hc hb hh
    hT hZ ha ?_ ?_ hy ?_ δ hd budget hδ
  · exact fun i j => (entry_op_error _ _ r hr (he i j)).trans hwidth
  · intro i j p h
    obtain ⟨h1,h2,h3⟩ := hs i j p h
    exact ⟨h1,h2,(entry_op_error _ _ r hr h3).trans hwidth⟩
  · intro i j
    exact (entry_op_error _ _ r hr (hx i j)).trans (by simpa using hunit)

end Q484.Spectral



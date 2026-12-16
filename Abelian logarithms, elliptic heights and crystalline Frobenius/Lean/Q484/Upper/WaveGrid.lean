import Q484.Upper.GridSlice
import Q484.Upper.WaveTerms

namespace Q484.Upper
open Q484.Smooth Q484.Compression

theorem waveGrid {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {m s N H d : ℕ} (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (q : Finset ℕ) (v : Fin (m*s) × Bool → ℕ → K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (Z : Fin (m*s) × Bool → ℤ → Matrix X X K)
    (C : Fin (m*s) × Bool → Matrix X X K)
    (out : Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K) :
    let U := fun a : (Fin (m*s) × Bool) × ↥q => Z a.1 (u a.1 a.2)
    ∃ terms : Fin (m*s) × Bool → List (K × List ((Fin (m*s) × Bool) × ↥q)),
      (sliceK ((fun t => ∑ k ∈ q, v t k • Z t (u t k)) + C) word out input ∘
          gridIndex w e =
        fieldArray U terms C (word ∘ w) (out.submatrix (gridEnd w e) id)
          (input.submatrix id (gridEnd w e))) ∧
      (∀ (σ : K →+* ℂ) (n : ℕ) (B R : ℝ), 0 ≤ B →
        (∀ a k, ‖σ (v a k)‖ ≤ R) → ∀ a,
        stationCost n B ((terms a).map fun c => (σ c.1, c.2)) ≤
          (q.card : ℝ) * (R * ((n : ℝ) * 2 * B))) ∧
      ∀ a, (terms a).length = q.card ∧ ∀ c ∈ terms a, c.2.length = 1 := by
  intro U
  obtain ⟨t, hf, hc, hs⟩ := waveStation (X := X) q v
  refine ⟨t, ?_, hc, hs⟩
  have he : (fun a => ∑ k ∈ q, v a k • Z a (u a k)) =
      (fun a => fieldStation U (t a)) := by
    funext a
    rw [hf U a]
    exact (Finset.sum_attach q (fun k => v a k • Z a (u a k))).symm
  rw [he]
  funext j
  exact grid_fieldArray w e U t C out input j

end Q484.Upper

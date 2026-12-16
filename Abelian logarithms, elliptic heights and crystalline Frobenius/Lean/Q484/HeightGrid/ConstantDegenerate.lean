import Q484.Criterion.PairedModel
import Q484.Criterion.PrescribedDigits

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Polynomial Real

theorem constant_degenerate {K I σ J A : Type} (r d t : ℕ)
    (entries : K → I → MvPolynomial (K ⊕ σ) ℤ) (mask : σ → Option Bool)
    (coord : J → Fin t → I) (φ : A → (J → ℂ) → ℝ) (D base : ℝ)
    (upper : ∀ b k (f : MvPolynomial (K ⊕ σ) ℤ →+* ℂ),
      (∀ i c, mask i = some c → f (MvPolynomial.X (Sum.inr i)) = if c then 1 else 0) →
      D * (log (φ b (fun j => ∏ i, f (entries k (coord j i)))) / log 2) ≤ base)
    (u v : K ⊕ σ → Fin (2*r+1) → ℤ)
    (fix : ∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
      radixEval r (fun i => gaussianDigit r (u i) (v i)) y (MvPolynomial.X (.inr i)) =
        if b then 1 else 0) :
    ∃ (p : PairedIndex r d K → I → ℂ[X]) (e : PairedIndex r d K → ℕ),
      (∀ k i, (p k i).natDegree ≤ e k) ∧
      (∀ k : Fin (2*r*d+1) × K, ∀ j, (p (.inl k) j).eval 0 =
        radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (entries k.2 j)) ∧
      (∀ k : Fin (2*r*d+1) × K, ∀ j, (p (.inr k) j).eval 0 =
        star (radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (entries k.2 j))) ∧
      (∀ b k, ∀ w : ℂ, w ≠ 0 →
        D * (log (φ b (fun j => ∏ i, (p k (coord j i)).eval w)) / log 2) ≤ base) := by
  let f := fun k : Fin (2*r*d+1) × K =>
    radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1)
  let p : PairedIndex r d K → I → ℂ[X] := Sum.elim
    (fun k i => C (f k (entries k.2 i))) (fun k i => C (star (f k (entries k.2 i))))
  refine ⟨p, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · rintro (k|k) i <;> simp [p]
  · intro k j
    simp [p,f]
  · intro k j
    simp [p,f]
  · rintro b (k|k) w _
    · simp only [p, Sum.elim_inl, eval_C]
      exact upper b k.2 (f k) (fun i c h => fix i c h _ (radixNode_ne k.1))
    · simp only [p, Sum.elim_inr, eval_C]
      refine upper b k.2 ((starRingEnd ℂ).comp (f k)) ?_
      intro i c h
      rw [RingHom.comp_apply, show f k (MvPolynomial.X (.inr i)) = _ from fix i c h _ (radixNode_ne k.1)]
      cases c <;> simp

end Q484.HeightGrid


import Q484.Spectral.LaurentChain
import Q484.Spectral.TransferOutput

namespace Q484.Spectral
noncomputable section
open Polynomial

variable {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι ℂ[X])
    (R : Matrix ι (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) ι ℂ)

def complexChainEntry (w : Fin s → Fin 2) :=
  L.map Polynomial.C * polynomialChain (M w) s * R.map Polynomial.C

def complexChain (y : (i : ChainSites s) → siteBasis s d t i) : ℂ[X] :=
  ∏ k : Fin t, complexChainEntry M R L (fun j => y (.inr j) k)
    (y (.inl 1) k) (y (.inl 0) k)

theorem complexChainEntry_degree (m : ℕ) (hm : ∀ w j, j < s → entryDegreeLE (M w j) m)
    (w : Fin s → Fin 2) : entryDegreeLE (complexChainEntry M R L w) (s*m) := by
  simpa [complexChainEntry] using
    (polynomialChain_endpoints (M w) (fun _ => m) s (hm w) L R).1

theorem complexChain_eval (z : ℂ) :
    (fun y => (complexChain (t := t) M R L y).eval z) =
      chainOutput (fun w j => (M w j).map (Polynomial.eval z)) R L := by
  funext y
  unfold complexChain chainOutput
  rw [show ∀ p : ℂ[X], p.eval z = (evalRingHom z) p from fun _ => rfl, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have he (w : Fin s → Fin 2) : (complexChainEntry M R L w).map (Polynomial.eval z) =
      L * gaugeProduct (fun j => (M w j).map (Polynomial.eval z)) s * R := by
    unfold complexChainEntry
    rw [polynomialMatrix_eval_mul, polynomialMatrix_eval_mul, polynomialChain_eval]
    have hl : (L.map Polynomial.C).map (Polynomial.eval z) = L := by ext; simp
    have hr : (R.map Polynomial.C).map (Polynomial.eval z) = R := by ext; simp
    rw [hl, hr]
  exact congrArg (fun P : Matrix (EndIndex s d) (EndIndex s d) ℂ =>
    P (y (.inl 1) k) (y (.inl 0) k)) (he (fun j => y (.inr j) k))

theorem complexChain_degree (m : ℕ) (hm : ∀ w j, j < s → entryDegreeLE (M w j) m)
    (y : (i : ChainSites s) → siteBasis s d t i) :
    (complexChain M R L y).natDegree ≤ t*s*m := by
  let P : Matrix (Fin t) Unit ℂ[X] := Matrix.of fun k _ =>
    complexChainEntry M R L (fun j => y (.inr j) k) (y (.inl 1) k) (y (.inl 0) k)
  have hp : entryDegreeLE P (s*m) := fun k _ =>
    complexChainEntry_degree M R L m hm (fun j => y (.inr j) k) (y (.inl 1) k) (y (.inl 0) k)
  rw [Nat.mul_assoc]
  exact (tensorCopies_degree_eval hp t id (fun _ => ())).1

abbrev packedState (A r s : ℕ) (ι : Type) :=
  (Fin r × Fin (packingBound A r s)) × ι

variable {A r : ℕ}
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix ι ι ℂ)
    (D : (Fin s → Fin 2) → ℕ → Matrix (packedState A r s ι) (packedState A r s ι) ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem complexCorrectedEval (w : Fin s → Fin 2) (j : ℕ) (z : ℂ) :
    (blockGauge r s j (c w j) + (D w j).map Polynomial.C).map (Polynomial.eval z) =
      (blockGauge r s j (c w j)).map (Polynomial.eval z) + D w j := by
  ext i k
  simp

theorem complexCorrectedDegree
    (right : Matrix (packedState A r s ι) (EndIndex s d) ℂ)
    (left : Matrix (EndIndex s d) (packedState A r s ι) ℂ)
    (y : (i : ChainSites s) → siteBasis s d t i) :
    (complexChain (fun w j => blockGauge r s j (c w j) + (D w j).map Polynomial.C)
      right left y).natDegree ≤ t*s*((packingBound A r s + r)^2) :=
  complexChain_degree _ right left _ (fun w j _ => correctedBlock_degree r s j (c w j) (D w j)) y

end
end Q484.Spectral

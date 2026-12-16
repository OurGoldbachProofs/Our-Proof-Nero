import Q484.Local.DiscJet

namespace Q484.PositiveSection
open Q484.Local MvPolynomial
noncomputable section

variable {n l : ℕ} {I F : Type} [CommRing F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (A J : ℕ)
    (i : Unit → I) (P : ↥(discIndices l (A+J)) → MvPolynomial I F)
    (j : Fin l → ℕ) (e : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)

def zeroDiscPoly : MvPolynomial I F :=
  ∑ r : ↥(discIndices l (A+J)) × ↥(discIndices n A),
    rename i ((discWeight h (X () : MvPolynomial Unit F) r.1.val j r.2.val).coeff e) * P r.1

theorem zeroDiscEval (x : I → F) (p : (Fin l → ℕ) → F)
    (hp : ∀ k, eval x (P k) = p k.val) :
    eval x (zeroDiscPoly h A J i P j e) = (discJet h (x (i ())) A J p j).coeff e := by
  have hi : x ∘ i = fun _ : Unit => x (i ()) := by funext u; cases u; rfl
  rw [zeroDiscPoly, map_sum, Fintype.sum_prod_type, discJet, MvPolynomial.coeff_sum]
  rw [← Finset.sum_attach (discIndices l (A+J))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coeff_sum, ← Finset.sum_attach (discIndices n A)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, eval_rename, hi, discWeight_eval, hp, coeff_C_mul, mul_comm]

end
end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroDiscEval

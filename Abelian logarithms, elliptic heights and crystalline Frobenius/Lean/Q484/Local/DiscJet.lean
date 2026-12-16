import Q484.Local.DiscIndices
import Q484.Local.DiscSubstitution

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {n l : ℕ} {F L : Type} [CommRing F] [CommRing L]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)

def discWeight (k j : Fin l → ℕ) (a : Fin n → ℕ) :
    MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F :=
  (∏ i, discSubstitution h x i ^ k i).coeff (discIndex j a) *
    ∏ u, X (Sum.inl u) ^ a u

def discJet (A J : ℕ) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ) :
    MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F :=
  ∑ k ∈ discIndices l (A+J), ∑ a ∈ discIndices n A, C (P k) * discWeight h x k j a

theorem discWeight_map (φ : F →+* L) (k j : Fin l → ℕ) (a : Fin n → ℕ) :
    MvPolynomial.map φ (discWeight h x k j a) = discWeight h (φ x) k j a := by
  unfold discWeight
  rw [map_mul, ← MvPolynomial.coeff_map]
  simp only [map_prod, map_pow, discSubstitution_map, MvPolynomial.map_X]

theorem discWeight_eval (k j : Fin l → ℕ) (a : Fin n → ℕ)
    (e : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    eval (fun _ : Unit => x) ((discWeight h (X () : MvPolynomial Unit F) k j a).coeff e) =
      (discWeight h x k j a).coeff e := by
  rw [← MvPolynomial.coeff_map, discWeight_map, eval_X]

theorem discJet_map (φ : F →+* L) (A J : ℕ) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ) :
    MvPolynomial.map φ (discJet h x A J P j) = discJet h (φ x) A J (φ ∘ P) j := by
  simp only [discJet, map_sum, map_mul, map_C, discWeight_map, Function.comp_apply]

theorem discJet_eval (A J : ℕ) (P : (Fin l → ℕ) → F)
    (v : Fin n → F) (j : Fin l → ℕ) :
    eval (discParameter v) (discJet h x A J P j) =
      ∑ k ∈ discIndices l (A+J), ∑ a ∈ discIndices n A,
        P k * ((∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a) *
          ∏ u, v u ^ a u) := by
  unfold discJet discWeight
  simp only [map_sum, map_mul, eval_C, map_prod, map_pow, eval_X, discParameter]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← MvPolynomial.coeff_map]
  simp only [map_prod, map_pow, discSubstitution_eval]

end
end Q484.Local

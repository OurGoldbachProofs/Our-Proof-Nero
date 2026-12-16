import Mathlib

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {n l : ℕ} {F L : Type} [CommRing F] [CommRing L]

def discParameter (v : Fin n → F) : Fin n ⊕ (Fin n × Fin n) → F
  | .inl i => v i
  | .inr (i,j) => if i = j then 1 else 0

variable (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)

/-- The outer variables are the row jet and the independent translation.
The inner variables retain all entries of the vector and matrix parameters. -/
def discSubstitution (i : Fin l) :
    MvPolynomial (Fin l ⊕ Fin n) (MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :=
  match h i with
  | .inl _ => X (.inl (h.symm (.inl ())))
  | .inr (none,r) =>
      (∑ j : Fin n, C (X (.inr (r,j))) *
        (X (.inl (h.symm (.inr (none,j)))) -
          C (X (.inl j)) * X (.inl (h.symm (.inl ()))))) +
        (C (C x) + X (.inl (h.symm (.inl ())))) * X (.inr r)
  | .inr (some c,r) =>
      ∑ j : Fin n, C (X (.inr (r,j))) * X (.inl (h.symm (.inr (some c,j))))

theorem discSubstitution_map (φ : F →+* L) (i : Fin l) :
    MvPolynomial.map (MvPolynomial.map φ) (discSubstitution h x i) =
      discSubstitution h (φ x) i := by
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with _ | ⟨_ | c,r⟩ <;> simp [discSubstitution]

def discAtIdentity (v : Fin n → F) (i : Fin l) : MvPolynomial (Fin l ⊕ Fin n) F :=
  match h i with
  | .inl _ => X (.inl (h.symm (.inl ())))
  | .inr (none,r) =>
      X (.inl (h.symm (.inr (none,r)))) - C (v r) * X (.inl (h.symm (.inl ()))) +
        (C x + X (.inl (h.symm (.inl ())))) * X (.inr r)
  | .inr (some c,r) => X (.inl (h.symm (.inr (some c,r))))

theorem discSubstitution_eval (v : Fin n → F) (i : Fin l) :
    MvPolynomial.map (eval (discParameter v)) (discSubstitution h x i) =
      discAtIdentity h x v i := by
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with _ | ⟨_ | c,r⟩ <;>
    simp [discSubstitution, discParameter, discAtIdentity, apply_ite, ite_mul]

theorem discSubstitution_cancel (v : Fin n → F) (ξ : Fin l → F) (i : Fin l) :
    eval (Sum.elim ξ v)
      (MvPolynomial.map (eval (discParameter v)) (discSubstitution h x i)) =
      ξ i + (match h i with
        | .inr (none,r) => x * v r
        | _ => 0) := by
  rw [discSubstitution_eval]
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with ⟨⟩ | ⟨_ | c,r⟩ <;> simp [discAtIdentity] <;> ring

end
end Q484.Local

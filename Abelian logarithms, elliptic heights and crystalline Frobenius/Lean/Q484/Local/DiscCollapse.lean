import Q484.Local.DiscSubstitution
import Q484.Local.DiscPowers

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {n l : ℕ} {F : Type} [CommRing F]

def discCollapse (v : Fin n → F) :
    MvPolynomial (Fin l ⊕ Fin n) F →+* MvPolynomial (Fin l) F :=
  eval₂Hom C (Sum.elim X (fun j => C (v j)))

@[simp] theorem discCollapse_C (v : Fin n → F) (a : F) :
    discCollapse (l := l) v (C a) = C a := by
  simp [discCollapse]

@[simp] theorem discCollapse_left (v : Fin n → F) (i : Fin l) :
    discCollapse v (X (Sum.inl i)) = X i := by
  simp [discCollapse]

@[simp] theorem discCollapse_right (v : Fin n → F) (j : Fin n) :
    discCollapse (l := l) v (X (Sum.inr j)) = C (v j) := by
  simp [discCollapse]

variable (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F) (v : Fin n → F)

def discOffset (i : Fin l) : F :=
  match h i with
  | .inr (none,r) => x * v r
  | _ => 0

theorem discCollapse_identity (i : Fin l) :
    discCollapse v (discAtIdentity h x v i) = X i + C (discOffset h x v i) := by
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with ⟨⟩ | ⟨_ | c,r⟩ <;> simp [discAtIdentity, discOffset] <;> ring

theorem discCollapse_prod (k : Fin l → ℕ) :
    discCollapse v (∏ i, discAtIdentity h x v i ^ k i) =
      ∏ i, (X i + C (discOffset h x v i)) ^ k i := by
  simp only [map_prod, map_pow, discCollapse_identity]

theorem discCollapse_monomial (k : Fin l → ℕ) :
    discCollapse v (MvPolynomial.map (eval (discParameter v))
      (discMonomial (discSubstitution h x) k)) =
      ∏ i, (X i + C (discOffset h x v i)) ^ k i := by
  simp only [discMonomial_map, discSubstitution_eval, discCollapse_prod]

end
end Q484.Local

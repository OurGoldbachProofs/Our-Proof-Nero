import Q484.Readout.RadixAssembly
import Q484.Readout.NetworkDegree

namespace Q484.Criterion
open Q484.Readout MvPolynomial
noncomputable section

variable {T I J σ : Type} [Fintype T] [Fintype I] {s : ℕ}

def pathWeight (σ : Type) (k : T) : MvPolynomial (T ⊕ σ) ℤ :=
  X (Sum.inl k)

def pathEntry (a b : T → J → I → σ)
    (l r : T → J → I → Fin s → σ) (k : T) (j : J) :
    MvPolynomial (T ⊕ σ) ℤ :=
  ∑ i, X (.inr (a k j i)) * X (.inr (b k j i)) *
    ∏ h, X (.inr (l k j i h)) * X (.inr (r k j i h))

theorem pathEntry_degree (t : ℕ) (a b : T → J → I → σ)
    (l r : T → J → I → Fin s → σ) (x : Fin t → J) :
    (networkPower t (pathWeight σ) (pathEntry a b l r) x).totalDegree ≤
      1 + t * (2 + 2*s) := by
  exact networkPolynomial_degree (pathWeight σ)
    (fun k j i => X (Sum.inr (a k (x j) i))) (fun k j i => X (Sum.inr (b k (x j) i)))
    (fun k j i h => X (Sum.inr (l k (x j) i h)))
    (fun k j i h => X (Sum.inr (r k (x j) i h)))
    (by simp [pathWeight]) (by simp) (by simp) (by simp) (by simp)

theorem pathWeight_eval (w : T → ℂ) (z : σ → ℂ) (k : T) :
    eval₂ (Int.castRingHom ℂ) (Sum.elim w z) (pathWeight σ k) = w k := by
  simp [pathWeight]

theorem pathEntry_eval (a b : T → J → I → σ)
    (l r : T → J → I → Fin s → σ) (w : T → ℂ) (z : σ → ℂ) (k : T) (j : J) :
    eval₂ (Int.castRingHom ℂ) (Sum.elim w z) (pathEntry a b l r k j) =
    ∑ i, z (a k j i) * z (b k j i) *
      ∏ h, z (l k j i h) * z (r k j i h) := by
  change eval₂Hom (Int.castRingHom ℂ) (Sum.elim w z) (pathEntry a b l r k j) = _
  simp only [pathEntry, map_sum, map_prod, map_mul, eval₂Hom_X', Sum.elim_inr]

end
end Q484.Criterion


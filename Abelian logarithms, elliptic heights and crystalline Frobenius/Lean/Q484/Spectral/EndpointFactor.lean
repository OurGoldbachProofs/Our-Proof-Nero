import Q484.Spectral.ChainNetwork

namespace Q484.Spectral
open scoped Classical

variable {S : Type} [Fintype S] {D : S → Type}

noncomputable def oneSiteMaps (p : S) (f : D p → ℂ) (i : S) :
    Matrix (D i) Unit ℂ := fun z _ => if h : i = p then f (h ▸ z) else 1

theorem oneSiteRestriction (p : S) (f : D p → ℂ) :
    contractSites (oneSiteMaps (D := D) p f) (fun _ => 1) =
      fun z => f (z p) := by
  funext z
  unfold contractSites
  rw [Fintype.sum_unique, mul_one, Finset.prod_eq_single p]
  · simp [oneSiteMaps]
  · intro i _ hi
    simp [oneSiteMaps, hi]
  · simp

variable {s d : ℕ} {C H : Type}

noncomputable def endpointEntry (R : Matrix (C × H) (EndIndex s d) ℂ)
    (z : transferInput s d C H (.inl (.inl 0))) : ℂ := R z.1 z.2.1

theorem endpointFactorRestriction
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    contractSites (oneSiteMaps (D := transferInput s d C H) (.inl (.inl 0)) (endpointEntry R))
      (fun _ => 1) = chainFactor M R L (.inr false) := by
  rw [oneSiteRestriction]
  funext z
  simp [chainFactor, transferFactor, pathSplit, pathJoin, leftWord, endpointEntry] <;> rfl

theorem endpointFactorCost
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (φ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (ψ : ((ExtendedSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ (A : ∀ i, Matrix (transferInput s d C H i) Unit ℂ) V,
      φ (contractSites A V) ≤ ψ V) (unit : ψ (fun _ => 1) = 1) :
    φ (chainFactor M R L (.inr false)) ≤ 1 := by
  rw [← endpointFactorRestriction M R L]
  exact (mono _ _).trans_eq unit

end Q484.Spectral

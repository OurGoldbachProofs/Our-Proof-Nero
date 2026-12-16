import Q484.Spectral.NetworkProduct
import Q484.Spectral.ScalarCost
import Q484.Criterion.RadixModel

namespace Q484.Spectral
open Q484.Criterion
open scoped Classical

/-- The ordinary, multiplicative coordinates at a fixed set of sites.
The ATG extension and change-of-sites identities are separate hypotheses. -/
structure OrdinarySystem (S : Type) [Fintype S] where
  value : ∀ (d : S → Type) [∀ i, Fintype (d i)], ((∀ i, d i) → ℂ) → ℝ
  nonneg : ∀ (d : S → Type) [∀ i, Fintype (d i)] T, 0 ≤ value d T
  unit : ∀ c : ℂ, c ≠ 0 → value (fun _ => Unit) (fun _ => c) = 1
  mono : ∀ (d e : S → Type) [∀ i, Fintype (d i)] [∀ i, Fintype (e i)]
    (M : ∀ i, Matrix (d i) (e i) ℂ) V, value d (contractSites M V) ≤ value e V
  add : ∀ (d : S → Type) [∀ i, Fintype (d i)] (J : Type) [Fintype J]
    (V : J → (∀ i, d i) → ℂ), value (fun i => J × d i) (blockTensor V) = ∑ j, value d (V j)
  mult : ∀ (J : Type) [Fintype J] [DecidableEq J] (d : J → S → Type)
    [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ),
    value (fun i => ∀ j, d j i) (siteProduct V) = ∏ j, value (d j) (V j)

namespace OrdinarySystem
variable {S : Type} [Fintype S] (P : OrdinarySystem S) (d : S → Type) [∀ i, Fintype (d i)]

theorem power (n : ℕ) (T : (∀ i, d i) → ℂ) :
    P.value (fun i => Fin n → d i) (sitePower n T) = (P.value d T)^n := by
  have h := P.mult (Fin n) (fun _ => d) (fun _ => T)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem scalar [Nonempty S] (c : ℂ) (T : (∀ i, d i) → ℂ) :
    P.value d (c • T) ≤ P.value d T :=
  spectral_smul_le c T _ (P.mono d d)

noncomputable def siteSum [Nonempty S] (J : Type) [Fintype J] :
    SiteSum d J (P.value d) where
  ψ := P.value (fun i => J × d i)
  mono := P.mono d _
  add := P.add d J
  nonneg := P.nonneg d
  scalar := P.scalar d

end OrdinarySystem
end Q484.Spectral


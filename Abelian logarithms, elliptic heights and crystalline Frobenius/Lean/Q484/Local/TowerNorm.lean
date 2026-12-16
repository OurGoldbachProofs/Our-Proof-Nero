import Q484.Main.TowerInput
import Q484.Local.PlaceEmbedding

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open Q484.Geometry Q484.Division Q484.Readout Q484.Main
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem towerNorm {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NumberField K] [NumberField F] [FiniteDimensional K F]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ) (c : ℕ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (h : ∀ σ : F →ₐ[K] L,
      ∃ (b : Fin n → ZMod N) (bad : Finset (FullGrid (Fin n) N)),
        bad.card * N^2 ≤ (n+1)*(2*c) * Nat.card (FullGrid (Fin n) N) ∧
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E σ (j • Q + label x) =
          receivingPoints E σ (label (x + j • b)) + e (((j : L) / (N : L)) • v)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep C Q label x, ∀ j a,
          ‖σ (sectionValue C.U (C.coord a) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ B) :
    ∃ σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L),
      (∀ w x, ‖σ w x‖ ≤ 1 → (vPrime (NeZero.ne place) w).valuation F x ≤ 1) ∧
      (∀ w x, ‖σ w x‖ = ‖algebraMap F (receiveField F p place w) x‖) ∧
      ∀ w, ∃ (b : Fin n → ZMod N) (bad : Finset (FullGrid (Fin n) N)),
        bad.card * N^2 ≤ (n+1)*(2*c) * Nat.card (FullGrid (Fin n) N) ∧
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E (σ w) (j • Q + label x) =
          receivingPoints E (σ w) (label (x + j • b)) + e (((j : L) / (N : L)) • v)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep C Q label x, ∀ j a,
          ‖algebraMap F (receiveField F p place w)
            (sectionValue C.U (C.coord a) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ B := by
  obtain ⟨σ, hc, hnorm⟩ := placeEmbedding K F L p hn place heq
  refine ⟨σ, hc, hnorm, ?_⟩
  intro w
  obtain ⟨b, bad, hbad, perm, split, bound⟩ := h (σ w)
  refine ⟨b, bad, hbad, perm, split, ?_⟩
  intro x hg
  obtain ⟨hx, hB⟩ := bound x hg
  refine ⟨hx, fun j a => ?_⟩
  rw [← hnorm w]
  exact hB j a

end Q484.Local

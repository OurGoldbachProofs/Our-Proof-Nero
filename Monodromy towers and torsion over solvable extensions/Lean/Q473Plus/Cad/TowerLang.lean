import Q473Plus.Cad.CoverLang
import Q473Plus.Cad.CongruencePowers

open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {R X : Type*} [CommRing R] [Nontrivial R]
  {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {F : ℕ → Type*} [∀ j, Group (F j)] [∀ j, Finite (F j)]

theorem tower_lang (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (π : ∀ j, G →* F j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hker : Antitone (fun j => (π j).ker))
    (hsep : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (hp : ∀ i, 0 < i → ∀ x ∈ (π i).ker, x ^ p ∈ (π (i+1)).ker)
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : X → Subgroup G) (hc : ∀ x, IsClosed (L x : Set G))
    (hs : ∀ x g, ∃ y ∈ L x, y⁻¹ * g ∈ D)
    (Z : ℕ → Set X) (hz : Monotone Z)
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (base : X → R →+* k)
    (hzr : ∀ r : R, r ≠ 0 → ∃ n, ∀ x, base x r = 0 → x ∈ Z n)
    (cover : ∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ (j N σ : ℕ) (Y : Set (Fin N → k)) (S : Type) (_ : CommRing S)
        (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
        (q : MvPolynomial (Fin N) k →+* S) (ev : (Fin N → k) → S →+* k),
        N ≤ σ ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ ∧
        CutOutInWeight σ Y ∧ (∃ e, Dominates e Y) ∧
        (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
        ∀ x, L x ≤ T j → ∃ y ∈ points (K : Set k) Y,
          ∀ r, ev y (algebraMap R S r) = base x r) :
    ∃ n, (∀ x ∉ Z n, IsOpen (L x : Set G) ∧ (L x).index ≤ n) ∧
      (L '' (Z n)ᶜ).Finite := by
  refine matrix_rational_images hr ρ he π hf hker hsep
    (congruence_powers p π hker hp) D hd L hc hs Z hz ?_
  intro T hm ht' hfin hsur hg
  obtain ⟨j,N,σ,Y,S,cr,dom,alg,fin,q,ev,hN,hK,hY,hdom,hev,hl⟩ :=
    cover T hm ht' hfin hsur hg
  exact ⟨j, cover_non_dense lang hN t ht K hK Y hY hdom q ev hev base Z hzr
    (fun x => L x ≤ T j) hl⟩

end Q473Plus.Cad

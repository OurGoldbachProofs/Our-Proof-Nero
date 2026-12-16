import Q484.Curve.QuotientArbitrary
import Q484.Curve.Generic

namespace Q484.Curve
open Module MvPolynomial
universe u v

theorem common_log_tuple {A V K : Type*} [AddCommGroup A] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Γ : AddSubgroup A) (L : A →+ V) :
    ∃ (r : ℕ) (g : Fin r → A), Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A)) ∧
      ∀ (F : Type u) (W : Type v) [Field F] [AddCommGroup W] [Module F W]
        [FiniteDimensional F W] (N : A →+ W),
        (∀ S : Set A, S.Finite → finrank K (Submodule.span K (L '' S)) =
          finrank F (Submodule.span F (N '' S))) →
        LinearIndependent F (N ∘ g) ∧
        Submodule.span F (N '' Set.range g) = Submodule.span F (N '' (Γ : Set A)) ∧
        logPreimage Γ L K = logPreimage Γ N F := by
  obtain ⟨r,g,hg,hi,hs⟩ := maximal_log_tuple Γ L (K := K)
  refine ⟨r,g,hg,hi,hs,?_⟩
  intro F W _ _ _ _ N rank
  refine ⟨?_,transfer_fixed_columns (K := K) (F := F) Γ L N rank
    (Set.range g) (Set.finite_range g) hg hs⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin r) = finrank F (Submodule.span F (Set.range (N ∘ g)))
  rw [Set.range_comp,← rank _ (Set.finite_range g),← Set.range_comp,finrank_span_eq_card hi]

theorem common_tuple_generic {A K k ρ : Type} [AddCommGroup A] [Field K]
    [Field k] [Infinite k] [Algebra k K] [Fintype ρ]
    (Γ : AddSubgroup A) (L : A →+ (ρ → K)) :
    ∃ (r : ℕ) (g : Fin r → A), Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A)) ∧
      ∀ (F : Type) [Field F] [Algebra k F] (N : A →+ (ρ → F)),
        (∀ S : Set A, S.Finite →
          ∃ (n : ℕ) (M : Matrix ρ S (MvPolynomial (Fin n) k))
            (x : Fin n → K) (y : Fin n → F),
            AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
            M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
            M.map (aeval y) = Matrix.of (fun i (j : S) => N j i)) →
        LinearIndependent F (N ∘ g) ∧
        Submodule.span F (N '' Set.range g) = Submodule.span F (N '' (Γ : Set A)) ∧
        logPreimage Γ L K = logPreimage Γ N F := by
  classical
  obtain ⟨r,g,hg,hi,hs,all⟩ := common_log_tuple.{0,0,0,0,0} Γ L (K := K)
  refine ⟨r,g,hg,hi,hs,?_⟩
  intro F _ _ N params
  apply all F (ρ → F) N
  intro S hS
  let := hS.fintype
  obtain ⟨n,M,x,y,hx,hy,hL,hN⟩ := params S hS
  have e := generic_rank_eq M hx hy
  rw [hL,hN,Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at e
  change finrank K (Submodule.span K (Set.range (fun j : S => L j))) =
    finrank F (Submodule.span F (Set.range (fun j : S => N j))) at e
  have image {Z : Type} (f : A → Z) : Set.range (fun j : S => f j) = f '' S := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,hj⟩,rfl⟩
  rw [image L,image N] at e
  exact e

end Q484.Curve


import Q484.Curve.Compression
import Q484.Curve.Vanishing
import Q484.Rank.Affine
import Q484.Curve.Fixed

namespace Q484.Curve
open MvPolynomial Module

variable {k K F σ ρ ι : Type*} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Fintype ρ] [Fintype ι]

variable [Infinite k]

theorem generic_rank_test (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} (hx : AlgebraicIndependent k x) (r : ℕ) :
    (M.map (aeval x)).rank ≤ r ↔ ∀ y : σ → k, (M.map (aeval y)).rank ≤ r := by
  rw [← Nat.lt_succ_iff, rank_lt_iff_compression, compression_generic_iff M hx]
  exact forall_congr' fun y => by rw [← Nat.lt_succ_iff, rank_lt_iff_compression]

theorem generic_rank_eq (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} {y : σ → F} (hx : AlgebraicIndependent k x)
    (hy : AlgebraicIndependent k y) :
    (M.map (aeval x)).rank = (M.map (aeval y)).rank := by
  apply le_antisymm
  · exact (generic_rank_test M hx _).mpr ((generic_rank_test M hy _).mp le_rfl)
  · exact (generic_rank_test M hy _).mpr ((generic_rank_test M hx _).mp le_rfl)

private theorem range_image_set {A W : Type*} {T : Set A} (f : A → W) : Set.range (fun i : T => f i) = f '' T := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩

theorem common_generic_span {A : Type*} [AddCommGroup A]
    (Γ : AddSubgroup A) (L : A →+ (ρ → K)) (N : A →+ (ρ → F))
    (params : ∀ S : Set A, S.Finite →
      ∃ (n : ℕ) (M : Matrix ρ S (MvPolynomial (Fin n) k))
        (x : Fin n → K) (y : Fin n → F),
        AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
        M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
        M.map (aeval y) = Matrix.of (fun i (j : S) => N j i)) :
    logPreimage Γ L K = logPreimage Γ N F := by
  classical
  obtain ⟨S, hs, hg, hb⟩ := fixed_columns Γ L K
  refine (transfer_fixed_columns (K := K) (F := F) Γ L N ?_ S hs hg hb).2
  intro T ht
  let := ht.fintype
  obtain ⟨n, M, x, y, hx, hy, hL, hN⟩ := params T ht
  have e := generic_rank_eq M hx hy
  rw [hL, hN, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at e
  change finrank K (Submodule.span K (Set.range (fun i : T => L i))) =
    finrank F (Submodule.span F (Set.range (fun i : T => N i))) at e
  rw [range_image_set (T := T) (⇑L), range_image_set (T := T) (⇑N)] at e
  exact e

end Q484.Curve




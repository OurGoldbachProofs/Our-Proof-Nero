import Q473Plus.Lie.RootSpan
import Q473Plus.Lie.AlgebraicIdeal
import Q473Plus.Lie.Levi
namespace Q473Plus.Lie
open LieAlgebra

theorem algebraic_levi {K V L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    (b : V →ₗ[K] V →ₗ[K] V)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (skew : ∀ x y, b x y = -b y x)
    (i : L →ₗ[K] V) (preserve : ∀ x y : L, i ⁅x,y⁆ = b (i x) (i y))
    (R : Submodule K V) (levi : LinearMap.range i ⊔ R = ⊤)
    {m N : ℕ} (solv : layer b R m = ⊥) (dim : Module.finrank K V ≤ N) :
    layer b ⊤ N = Submodule.span K (triples b) := by
  let W := Submodule.span K (triples b)
  let S : LieSubalgebra K L :=
    { W.comap i with
      lie_mem' := by
        intro x y _ hy
        change i ⁅x,y⁆ ∈ W
        rw [preserve]
        exact algebraic_ideal b jac _ _ hy }
  have htop : S = ⊤ := by
    apply root_span
    intro h e f t
    have ef : b (i e) (i f) = i h := by rw [← preserve,t.lie_e_f]
    have he : b (i h) (i e) = (2 : K) • i e := by
      rw [← preserve,t.lie_h_e_nsmul,map_nsmul,two_smul,two_smul]
    have fh : b (i f) (i h) = (2 : K) • i f := by
      rw [skew,← preserve,t.lie_h_f_nsmul,map_neg,neg_neg,map_nsmul,two_smul,two_smul]
    change i e ∈ W ∧ i f ∈ W
    exact ⟨Submodule.subset_span ⟨i e,i f,i h,ef,he,fh,.inl rfl⟩,
      Submodule.subset_span ⟨i e,i f,i h,ef,he,fh,.inr (.inl rfl)⟩⟩
  have inc : LinearMap.range i ≤ W := by
    rintro _ ⟨x,rfl⟩
    change x ∈ S
    rw [htop]
    trivial
  exact triples_span b R (top_unique (levi.ge.trans (sup_le_sup_right inc R)))
    (algebraic_ideal b jac) skew solv dim

end Q473Plus.Lie

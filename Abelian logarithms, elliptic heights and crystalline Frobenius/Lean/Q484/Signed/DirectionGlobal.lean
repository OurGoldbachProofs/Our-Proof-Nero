import Q484.Signed.SubspaceDirection

namespace Q484.Signed
open Module MvPolynomial
open scoped Classical
noncomputable section

variable {K E L ι : Type*} [Field K] [AddCommGroup E] [Module K E]
  [Field L] [Algebra K L]

def directionEntries (q : E →ₗ[K] L) (H : E →ₗ[K] E →ₗ[K] L)
    (hs : ∀ x y, H x y = H y x) (b : Basis ι K E) : ι ⊕ Sym2 ι → L :=
  Sum.elim (fun i => q (b i)) (Sym2.lift ⟨fun i j => H (b i) (b j), fun _ _ => hs _ _⟩)

private abbrev Pol (ι K : Type*) [Field K] := MvPolynomial (ι ⊕ Sym2 ι) K

private def universalQ (b : Basis ι K E) : E →ₗ[K] Pol ι K :=
  b.constr K (fun i => X (.inl i))

private def universalH (b : Basis ι K E) : E →ₗ[K] E →ₗ[K] Pol ι K :=
  b.constr K (fun i => b.constr K (fun j => X (.inr s(i,j))))

private theorem universalH_symm (b : Basis ι K E) :
    ∀ x y, universalH b x y = universalH b y x := by
  have he : universalH b = (universalH b).flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp only [LinearMap.flip_apply, universalH, Basis.constr_basis]
    rw [Sym2.eq_swap]
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y

private def substBasis (b c : Basis ι K E) : Pol ι K →ₐ[K] Pol ι K :=
  aeval (Sum.elim (fun i => universalQ b (c i))
    (Sym2.lift ⟨fun i j => universalH b (c i) (c j), fun _ _ => universalH_symm b _ _⟩))

private theorem subst_eval {R : Type*} [CommRing R] [Algebra K R] (b c : Basis ι K E)
    (f : Pol ι K →ₐ[K] R) (q : E →ₗ[K] R) (H : E →ₗ[K] E →ₗ[K] R)
    (hq : ∀ i, f (X (.inl i)) = q (b i))
    (hh : ∀ i j, f (X (.inr s(i,j))) = H (b i) (b j)) :
    (∀ i, f (substBasis b c (X (.inl i))) = q (c i)) ∧
    (∀ i j, f (substBasis b c (X (.inr s(i,j)))) = H (c i) (c j)) := by
  have eq : f.toLinearMap.comp (universalQ b) = q := by
    apply b.ext
    intro i
    simpa [universalQ] using hq i
  have eh (x y : E) : f (universalH b x y) = H x y := by
    have he : f.toLinearMap.comp ((universalH b).flip y) = H.flip y := by
      apply b.ext
      intro i
      have ht : f.toLinearMap.comp (universalH b (b i)) = H (b i) := by
        apply b.ext
        intro j
        simpa [universalH] using hh i j
      exact DFunLike.congr_fun ht y
    exact DFunLike.congr_fun he x
  constructor
  · intro i
    unfold substBasis
    rw [aeval_X]
    exact DFunLike.congr_fun eq (c i)
  · intro i j
    unfold substBasis
    rw [aeval_X]
    exact eh (c i) (c j)

theorem directionEntries_independent (q : E →ₗ[K] L) (H : E →ₗ[K] E →ₗ[K] L)
    (hs : ∀ x y, H x y = H y x) (b c : Basis ι K E)
    (hi : AlgebraicIndependent K (directionEntries q H hs b)) :
    AlgebraicIndependent K (directionEntries q H hs c) := by
  have hinv := subst_eval b c (substBasis c b) (universalQ c) (universalH c)
    (by intro i; unfold substBasis; rw [aeval_X]; rfl)
    (by intro i j; unfold substBasis; rw [aeval_X]; rfl)
  have he : (substBasis c b).comp (substBasis b c) = AlgHom.id K (Pol ι K) := by
    ext z : 1
    cases z with
    | inl i => simpa [universalQ] using hinv.1 i
    | inr z =>
      induction z using Sym2.ind with
      | _ i j => simpa [universalH] using hinv.2 i j
  let f : Pol ι K →ₐ[K] L := aeval (directionEntries q H hs b)
  have hf := subst_eval b c f q H
    (by intro i; unfold f; rw [aeval_X]; rfl)
    (by intro i j; unfold f; rw [aeval_X]; rfl)
  have hh : f.comp (substBasis b c) = aeval (directionEntries q H hs c) := by
    ext z : 1
    rw [aeval_X]
    cases z with
    | inl i => exact hf.1 i
    | inr z =>
      induction z using Sym2.ind with
      | _ i j => exact hf.2 i j
  have hl : Function.LeftInverse (substBasis c b) (substBasis b c) :=
    fun x => DFunLike.congr_fun he x
  rw [algebraicIndependent_iff_injective_aeval, ← hh]
  exact (algebraicIndependent_iff_injective_aeval.mp hi).comp hl.injective

theorem subspace_direction_global [FiniteDimensional K E] (U V : Submodule K E) (hne : U ≠ V)
    (q : E →ₗ[K] L) (H : E →ₗ[K] E →ₗ[K] L) (hs : ∀ x y, H x y = H y x)
    (b : Basis (Fin (finrank K E)) K E) (hi : AlgebraicIndependent K (directionEntries q H hs b)) :
    ∃ (c : Basis (Fin (finrank K E)) K E) (s t : Set (Fin (finrank K E))),
      Submodule.span K (c '' s) = U ∧ Submodule.span K (c '' t) = V ∧
      adaptedDirectionsDistinct s t (directionEntries q H hs c) :=
  subspace_direction_ne U V hne (directionEntries q H hs)
    (fun c _ _ _ _ => directionEntries_independent q H hs b c hi)

theorem directionEntries_blocks [Fintype ι]
    (q : E →ₗ[K] L) (H : E →ₗ[K] E →ₗ[K] L) (hs : ∀ x y, H x y = H y x)
    (b : Basis ι K E) (s t : Set ι)
    (h : adaptedDirectionsDistinct s t (directionEntries q H hs b)) :
    let d := fun (r : Set ι) => directionDet
      (Matrix.of fun i j : r => H (b i) (b j)) (fun i : r => q (b i))
    d s false * d t true ≠ d s true * d t false := by
  have he := h 1 1 (by simp) (by simp)
  simp only [adaptedDirection, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mulVec] at he
  exact he

end
end Q484.Signed




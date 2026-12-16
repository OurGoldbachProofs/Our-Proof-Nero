import Q484.Rank.MatrixHull
import Q484.Curve.Generic

namespace Q484.Rank
open MvPolynomial
noncomputable section

variable (k : Type*) [Field k] {E ι σ ρ J : Type*} [Field E] [Algebra k E]
    [Fintype ι] [Fintype σ] [Fintype ρ] [Fintype J]

theorem matrixHull_eq_span (x : ι → E) (b : σ → E) (M : σ → ι → k)
    (hb : LinearIndependent k b)
    (hx : ∀ i, x i = ∑ j, algebraMap k E (M j i) * b j) :
    matrixHull k x = Submodule.span k (Set.range M) := by
  classical
  have he (a : ι → k) : (∑ i, algebraMap k E (a i) * x i) =
      ∑ j, (∑ i, a i * M j i) • b j := by
    simp only [hx, Finset.mul_sum, Algebra.smul_def, map_sum, map_mul,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  apply le_antisymm
  · intro y hy
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    let a : ι → k := fun i => φ (Pi.single i 1)
    have ha (z : ι → k) : φ z = ∑ i, a i * z i := by
      calc
        φ z = φ (∑ i, z i • Pi.single i (1 : k)) := congrArg φ (pi_eq_sum_univ' z)
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
    rw [ha]
    apply (matrixHull_mem k x y).mp hy a
    rw [he]
    apply Finset.sum_eq_zero
    intro j _
    rw [← ha]
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφ (M j)
      (Submodule.subset_span (Set.mem_range_self j))
    rw [hz, zero_smul]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (matrixHull_mem k x _).mpr
    intro a ha
    rw [he] at ha
    exact Fintype.linearIndependent_iff.mp hb (fun j => ∑ i, a i * M j i) ha j

def matrixSpaceRank (V : Submodule k (ρ × J → k)) : ℕ :=
  sSup (Set.range fun v : V => (Matrix.of fun i j => v.val (i,j)).rank)

theorem matrixSpaceRank_le_iff (V : Submodule k (ρ × J → k)) (r : ℕ) :
    matrixSpaceRank k V ≤ r ↔ ∀ v ∈ V, (Matrix.of fun i j => v (i,j)).rank ≤ r := by
  let f := fun v : V => (Matrix.of fun i j => v.val (i,j)).rank
  have hb : BddAbove (Set.range f) := by
    refine ⟨Fintype.card J, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact Matrix.rank_le_card_width _
  constructor
  · intro h v hv
    exact (le_csSup hb (Set.mem_range_self (⟨v,hv⟩ : V))).trans h
  · intro h
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨v, rfl⟩
    exact h _ v.property

theorem matrixSpaceRank_attained (V : Submodule k (ρ × J → k)) :
    ∃ v ∈ V, (Matrix.of fun i j => v (i,j)).rank = matrixSpaceRank k V := by
  let f := fun v : V => (Matrix.of fun i j => v.val (i,j)).rank
  have hb : BddAbove (Set.range f) := by
    refine ⟨Fintype.card J, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact Matrix.rank_le_card_width _
  obtain ⟨v, hv⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  exact ⟨v.val, v.property, hv⟩

def structuralRank (X : Matrix ρ J E) : ℕ :=
  matrixSpaceRank k (matrixHull k (fun ij : ρ × J => X ij.1 ij.2))

def structuralPolynomial (M : σ → ρ × J → k) : Matrix ρ J (MvPolynomial σ k) :=
  Matrix.of fun i j => ∑ s, C (M s (i,j)) * X s

theorem matrixSpaceRank_span [Infinite k] (M : σ → ρ × J → k)
    (x : σ → E) (hx : AlgebraicIndependent k x) :
    matrixSpaceRank k (Submodule.span k (Set.range M)) =
      ((structuralPolynomial k M).map (aeval x)).rank := by
  have he (y : σ → k) : (structuralPolynomial k M).map (aeval y) =
      Matrix.of (fun i j => (∑ s, y s • M s) (i,j)) := by
    ext i j
    simp [structuralPolynomial, Finset.sum_apply, mul_comm]
  have h (r : ℕ) : ((structuralPolynomial k M).map (aeval x)).rank ≤ r ↔
      matrixSpaceRank k (Submodule.span k (Set.range M)) ≤ r := by
    rw [Q484.Curve.generic_rank_test _ hx, matrixSpaceRank_le_iff]
    constructor
    · intro h v hv
      obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hv
      rw [← he]
      exact h y
    · intro h y
      rw [he]
      exact h _ ((Submodule.mem_span_range_iff_exists_fun k).mpr ⟨y, rfl⟩)
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem structuralRank_eq_fractionRing [Infinite k] (Y : Matrix ρ J E)
    (b : σ → E) (M : σ → ρ × J → k) (hb : LinearIndependent k b)
    (hy : ∀ i j, Y i j = ∑ s, algebraMap k E (M s (i,j)) * b s) :
    structuralRank k Y =
      ((structuralPolynomial k M).map
        (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).rank := by
  let f := IsScalarTower.toAlgHom k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  have he : (aeval (fun i : σ => f (X i)) :
      MvPolynomial σ k →ₐ[k] FractionRing (MvPolynomial σ k)) = f := by
    ext i
    simp
  have hz : AlgebraicIndependent k (fun i : σ => f (X i)) := by
    change Function.Injective (aeval (fun i : σ => f (X i)) :
      MvPolynomial σ k →ₐ[k] FractionRing (MvPolynomial σ k))
    rw [he]
    exact IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  unfold structuralRank
  rw [matrixHull_eq_span k _ b M hb (fun ij => hy ij.1 ij.2),
    matrixSpaceRank_span k M _ hz, he]
  rfl

end
end Q484.Rank

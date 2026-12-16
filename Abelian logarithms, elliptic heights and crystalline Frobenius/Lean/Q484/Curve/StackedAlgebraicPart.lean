import Q484.Curve.StackedGraph
import Q484.Curve.StackedGeneric

namespace Q484.Curve
open MvPolynomial
variable {F L ι E : Type*} [Field F] [Field L] [Algebra F L]

private theorem algebraicGraphZero {r : ℕ} (u : Fin r → F) (c : F)
    (x : Fin r → L) (hx : AlgebraicIndependent F x)
    (h : algebraMap F L c = ∑ i, algebraMap F L (u i) * x i) :
    c = 0 ∧ ∀ i, u i = 0 := by
  have hp : (C c : MvPolynomial (Fin r) F) = ∑ i, C (u i) * X i := by
    apply algebraicIndependent_iff_injective_aeval.mp hx
    simpa only [aeval_C,map_sum,map_mul,aeval_X] using h
  have hc : c = 0 := by
    have he := congrArg (MvPolynomial.eval (0 : Fin r → F)) hp
    simpa using he
  refine ⟨hc,fun i => ?_⟩
  have he := congrArg (MvPolynomial.eval (Pi.single i (1 : F))) hp.symm
  simpa [hc,Pi.single_apply] using he

set_option maxHeartbeats 1400000 in
theorem stackedAlgebraicPart [Finite ι] [AddCommGroup E] [Module L E]
    (m n a : ι → ℕ) (B : ι → Type*)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
    (re : ∀ j, (Fin (min (m j*n j) (a j)) ⊕
      Fin (a j - min (m j*n j) (a j))) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2))
    {V : Submodule L E} (y : E)
    (rows : y ∈ V ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k)))
    (alg : ∀ j b p, R j b y p ∈ Set.range (algebraMap F L)) :
    y ∈ V ↔ ∀ j, m j * n j < a j → ∀ b, R j b y = 0 := by
  classical
  let r := fun j => min (m j * n j) (a j)
  let M := fun j => (stack j).submatrix (Fin.castLE (min_le_left _ (a j))) id
  have hg := stackedGenericMin m n a stack generic
  obtain ⟨x,hx,hgraph⟩ := stackedGraph a r re M hg
  rw [rows]
  constructor
  · intro hy j hj b
    choose u hu using alg j b
    have zero (q : Fin (a j - r j)) :
        u (re j (.inr q)) = 0 ∧ ∀ i, u (re j (.inl i)) = 0 := by
      apply algebraicGraphZero (fun i => u (re j (.inl i))) (u (re j (.inr q)))
        (fun i => x ⟨j,i,q⟩)
      · exact hx.comp (fun i : Fin (r j) => ⟨j,i,q⟩) (by intro i k h; simpa using h)
      · simp only [hu]
        exact hgraph j _ (hy j b) q
    have hlt : r j < a j := lt_of_le_of_lt (min_le_left _ _) hj
    funext p
    change R j b y p = 0
    rw [← hu p]
    obtain ⟨i|q,rfl⟩ := (re j).surjective p
    · rw [(zero ⟨0,Nat.sub_pos_of_lt hlt⟩).2 i,map_zero]
    · rw [(zero q).1,map_zero]
  · intro hz j b
    by_cases h : m j * n j < a j
    · rw [hz j h b]
      exact Submodule.zero_mem _
    · have ht : Submodule.span L (Set.range fun i => M j i) = ⊤ := by
        apply Submodule.eq_of_le_of_finrank_eq le_top
        rw [stackedRowDimension a r re M hg j]
        simp [r,min_eq_right (le_of_not_gt h)]
      change R j b y ∈ Submodule.span L (Set.range fun i => M j i)
      rw [ht]
      trivial

end Q484.Curve

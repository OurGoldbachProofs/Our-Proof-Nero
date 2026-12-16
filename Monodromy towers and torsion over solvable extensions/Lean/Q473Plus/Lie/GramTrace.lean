import Q473Plus.Lie.IndexLattice

namespace Q473Plus.Lie.Nearby
open Matrix
variable {I D V F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [CommRing V] [IsDomain V] [Field F] [Algebra V F] [IsFractionRing V F]

def tracePair : Matrix D D F →ₗ[F] Matrix D D F →ₗ[F] F where
  toFun A :=
    { toFun := fun B => Matrix.trace (A * B)
      map_add' := by intro B C; rw [mul_add,Matrix.trace_add]
      map_smul' := by intro c B; rw [mul_smul_comm,Matrix.trace_smul]; rfl }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro C
    change Matrix.trace ((A+B)*C) = Matrix.trace (A*C) + Matrix.trace (B*C)
    rw [add_mul,Matrix.trace_add]
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro B
    change Matrix.trace ((c • A)*B) = c • Matrix.trace (A*B)
    rw [smul_mul_assoc,Matrix.trace_smul]

theorem integral_gram (x : I → Matrix D D F)
    (hint : ∀ i j, IsLocalization.IsInteger V (Matrix.trace (x i * x j))) :
    ∃ G : Matrix I I V, ∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j) := by
  have ex : ∀ i j, ∃ a : V, algebraMap V F a = Matrix.trace (x i * x j) := hint
  choose g hg using ex
  exact ⟨Matrix.of g,hg⟩

theorem gram_trace (T G M : Matrix I I V) (x y : I → Matrix D D F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hg : ∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j))
    (hm : ∀ i j, algebraMap V F (M i j) = Matrix.trace (y i * y j)) :
    G = Tᵀ * M * T := by
  have hf (j : I) : x j = ∑ i, (T.map (algebraMap V F)) i j • y i := by
    rw [hx j]
    apply Finset.sum_congr rfl
    intro i _
    apply Matrix.ext
    intro k l
    exact Algebra.smul_def (T i j) (y i k l)
  have H := gram_change (T.map (algebraMap V F)) x y hf tracePair
  have eg : Matrix.of (fun i j => tracePair (x i) (x j)) = G.map (algebraMap V F) :=
    Matrix.ext fun i j => (hg i j).symm
  have em : Matrix.of (fun i j => tracePair (y i) (y j)) = M.map (algebraMap V F) :=
    Matrix.ext fun i j => (hm i j).symm
  rw [eg,em] at H
  apply Matrix.ext
  intro i j
  apply IsFractionRing.injective V F
  have hij := congrArg (fun A : Matrix I I F => A i j) H
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,map_sum,map_mul] using hij

theorem gram_trace_exists (T : Matrix I I V) (x y : I → Matrix D D F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hg : ∀ i j, IsLocalization.IsInteger V (Matrix.trace (x i * x j)))
    (hm : ∀ i j, IsLocalization.IsInteger V (Matrix.trace (y i * y j))) :
    ∃ G M : Matrix I I V, (∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j)) ∧
      (∀ i j, algebraMap V F (M i j) = Matrix.trace (y i * y j)) ∧ G = Tᵀ * M * T := by
  obtain ⟨G,hG⟩ := integral_gram x hg
  obtain ⟨M,hM⟩ := integral_gram y hm
  exact ⟨G,M,hG,hM,gram_trace T G M x y hx hG hM⟩

end Q473Plus.Lie.Nearby

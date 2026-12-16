import Q484.Rank.Affine

namespace Q484.Curve
open MvPolynomial
variable {F L ι J : Type*} [Field F] [Field L] [Algebra F L]

theorem stackedGenericMin (m n a : ι → ℕ)
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2)) :
    AlgebraicIndependent F (fun s : Σ j, Fin (min (m j * n j) (a j)) × Fin (a j) =>
      stack s.1 (Fin.castLE (min_le_left _ _) s.2.1) s.2.2) := by
  let f : (Σ j, Fin (min (m j * n j) (a j)) × Fin (a j)) →
      (Σ j, Fin (m j * n j) × Fin (a j)) :=
    fun s => ⟨s.1, Fin.castLE (min_le_left _ _) s.2.1, s.2.2⟩
  apply h.comp f
  rintro ⟨j,i,q⟩ ⟨k,t,u⟩ he
  have hj : j = k := congrArg Sigma.fst he
  subst k
  have eq : (Fin.castLE (min_le_left _ (a j)) i, q) =
      (Fin.castLE (min_le_left _ (a j)) t, u) := by simpa [f] using he
  have hi : i = t := Fin.ext (congrArg (fun z => z.1.val) eq)
  have hq : q = u := congrArg Prod.snd eq
  rw [hi,hq]

private theorem splitIdentity {I H S : Type*} [Fintype I] [Fintype H] [DecidableEq I]
    (T : Matrix I H F) (B : Matrix H I F) (h : T * B = 1)
    (f : I → S) (t : I) :
    (∑ i, ∑ b, C (T t i) * C (B i b) * X (f b)) = X (f t) := by
  rw [Finset.sum_comm]
  simp_rw [← map_mul,← Finset.sum_mul,← map_sum,← Matrix.mul_apply,h]
  simp [Matrix.one_apply,ite_mul]

/-- Apply a different split coordinate matrix to each factor, retaining the
joint independence across all factors and all copies of each factor. -/
theorem stackedGenericSplit (r d : J → ℕ) (σ : J → Type*)
    [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
    (T : ∀ j, Matrix (σ j) (Fin (d j)) F)
    (B : ∀ j, Matrix (Fin (d j)) (σ j) F) (right : ∀ j, T j * B j = 1)
    (x : ∀ j, Fin (r j) → Fin (d j) → L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (d j) => x s.1 s.2.1 s.2.2)) :
    AlgebraicIndependent F (fun s : Σ j, Fin (r j) × σ j =>
      ∑ i, algebraMap F L (T s.1 s.2.2 i) * x s.1 s.2.1 i) := by
  let P : (Σ j, Fin (r j) × σ j) → MvPolynomial (Σ j, Fin (r j) × Fin (d j)) F :=
    fun s => ∑ i, C (T s.1 s.2.2 i) * X ⟨s.1,s.2.1,i⟩
  let Q : (Σ j, Fin (r j) × Fin (d j)) → MvPolynomial (Σ j, Fin (r j) × σ j) F :=
    fun s => ∑ i, C (B s.1 s.2.2 i) * X ⟨s.1,s.2.1,i⟩
  have inv : (fun s => aeval Q (P s)) = (X : _ → MvPolynomial (Σ j, Fin (r j) × σ j) F) := by
    funext s
    rcases s with ⟨j,b,t⟩
    simp only [P,Q,map_sum,map_mul,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,
      Finset.mul_sum,← mul_assoc]
    exact splitIdentity (T j) (B j) (right j)
      (fun i => (⟨j,b,i⟩ : Σ k, Fin (r k) × σ k)) t
  let z := fun s : Σ j, Fin (r j) × Fin (d j) => x s.1 s.2.1 s.2.2
  have eval : (fun s : Σ j, Fin (r j) × σ j =>
      ∑ i, algebraMap F L (T s.1 s.2.2 i) * x s.1 s.2.1 i) =
      fun s => aeval z (P s) := by funext s; simp [P,z]
  rw [eval]
  intro p q hpq
  have hp : aeval P (p-q) = 0 :=
    (Q484.Rank.generic_image_zero_iff P h (p-q)).mp (by rw [map_sub,hpq,sub_self])
  have hg := congrArg (aeval Q) hp
  rw [MvPolynomial.comp_aeval_apply P (aeval Q),inv,map_zero] at hg
  apply sub_eq_zero.mp
  simpa using hg

theorem stackedGenericSelect (m d : J → ℕ) (σ : J → Type*)
    [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
    (T : ∀ j, Matrix (σ j) (Fin (d j)) F)
    (B : ∀ j, Matrix (Fin (d j)) (σ j) F) (right : ∀ j, T j * B j = 1)
    (x : ∀ j, Fin (m j) → Fin (d j) → L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (m j) × Fin (d j) => x s.1 s.2.1 s.2.2))
    (a r : ι → ℕ) (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (f : (Σ j, Fin (r j) × Fin (a j)) ↪ (Σ j, Fin (m j) × σ j))
    (agree : ∀ s : Σ j, Fin (r j) × Fin (a j), M s.1 s.2.1 s.2.2 =
      ∑ i, algebraMap F L (T (f s).1 (f s).2.2 i) * x (f s).1 (f s).2.1 i) :
    AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) => M s.1 s.2.1 s.2.2) := by
  rw [funext agree]
  exact (stackedGenericSplit m d σ T B right x h).comp f f.injective

end Q484.Curve

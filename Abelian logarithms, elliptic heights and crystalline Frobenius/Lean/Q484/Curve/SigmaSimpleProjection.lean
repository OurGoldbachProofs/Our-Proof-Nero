import Q484.Curve.StackedProjections

namespace Q484.Curve
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L]
    {σ : Type*} {n g : ℕ} (a : σ → ℕ)
    (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F)) (s : σ)

def simpleProjection : (Fin g → F) →ₗ[F] Matrix (Fin n) (Fin (a s)) F where
  toFun x := Matrix.of fun r c => T x ⟨s,r,c⟩
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem simpleProjection_surjective : Function.Surjective (simpleProjection a T s) := by
  intro M
  let v : ∀ t : σ, Fin n × Fin (a t) → F := Pi.single s (fun z => M z.1 z.2)
  refine ⟨T.symm (fun z => v z.1 z.2),?_⟩
  ext r c
  change T (T.symm (fun z => v z.1 z.2)) ⟨s,r,c⟩ = M r c
  rw [LinearEquiv.apply_symm_apply]
  simp [v]

def simpleProjectionL : (Fin g → L) →ₗ[L] Matrix (Fin n) (Fin (a s)) L :=
  stackedCoordinates (fun _ : Unit => n) (fun _ => g) (fun _ => σ)
    (fun z => a z.2) (fun _ => T) ⟨(),s⟩

theorem simpleProjectionL_single (k : Fin g) (r : Fin n) (c : Fin (a s)) :
    simpleProjectionL L a T s (Pi.single k 1) r c =
      algebraMap F L (simpleProjection a T s (Pi.single k 1) r c) := by
  change (∑ i, algebraMap F L (T (Pi.single i 1) ⟨s,r,c⟩) *
    (Pi.single k (1 : L) : Fin g → L) i) = algebraMap F L (T (Pi.single k 1) ⟨s,r,c⟩)
  simp [Pi.single_apply]

theorem simpleProjectionL_algebraic (x : Fin g → F) (r : Fin n) (c : Fin (a s)) :
    simpleProjectionL L a T s (fun k => algebraMap F L (x k)) r c =
      algebraMap F L (simpleProjection a T s x r c) := by
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin g → F) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ k, algebraMap F L (T (Pi.single k 1) ⟨s,r,c⟩) * algebraMap F L (x k)) =
    algebraMap F L (T x ⟨s,r,c⟩)
  conv_rhs => rw [hx]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem simpleProjectionL_surjective : Function.Surjective (simpleProjectionL L a T s) := by
  intro N
  choose v hv using fun (i : Fin n) (j : Fin (a s)) =>
    simpleProjection_surjective a T s (Matrix.of fun r c => if r = i ∧ c = j then 1 else 0)
  refine ⟨∑ i, ∑ j, N i j • (fun k => algebraMap F L (v i j k)),?_⟩
  ext r c
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    simpleProjectionL_algebraic,hv,Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem simpleProjectionL_stackedFactorLog {M : Type*} [AddCommGroup M]
    (log : M →+ (Fin g → L)) (x : M) :
    simpleProjectionL L a T s (log x) =
      stackedFactorLog (M := fun _ : Unit => M) (fun _ : Unit => n) (fun _ => g)
        (fun _ => σ) (fun z => a z.2) (fun _ => T) (fun _ => log) ⟨(),s⟩ x := rfl

theorem stackedFactorLog_simpleProjection {I : Type*} (n d : I → ℕ)
    (σ : I → Type*) (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    {M : I → Type*} [∀ i, AddCommGroup (M i)] (log : ∀ i, M i →+ (Fin (d i) → L))
    (j : Σ i, σ i) (x : M j.1) :
    stackedFactorLog n d σ a T log j x =
      simpleProjectionL L (fun s => a ⟨j.1,s⟩) (T j.1) j.2 (log j.1 x) := rfl

end
end Q484.Curve

import Q484.Curve.SigmaFieldSpace

namespace Q484.Curve
open scoped TensorProduct
noncomputable section
variable {F E T σ : Type*} [Field F] [CharZero F] [Ring E] [Algebra ℚ E]
    [AddCommGroup T] [Module F T]
    (m n : ℕ) (a : σ → ℕ) (ρ : E →+* Module.End F T)
    (p : ∀ s, T →ₗ[F] Matrix (Fin n) (Fin (a s)) F)
    (s : σ) (hs : m*n < a s) (hp : Function.Surjective (p s))

include hs hp in
theorem sigmaFieldAction_unique {C D : Matrix (Fin n) (Fin n) F}
    (h : ∀ x, C * p s x = D * p s x) : C = D := by
  let b : Fin (a s) := ⟨0,Nat.zero_lt_of_lt hs⟩
  ext i j
  obtain ⟨x,hx⟩ := hp (Matrix.of fun r _ => if r = j then 1 else 0)
  have he := h x
  rw [hx] at he
  simpa [Matrix.mul_apply] using congrArg (fun M => M i b) he

private def sigmaFieldMatrix (hs : m*n < a s)
    (u : sigmaFieldSpace m n a ρ p) : Matrix (Fin n) (Fin n) F :=
  Classical.choose (u.property s hs)

private theorem sigmaFieldMatrix_apply (hs : m*n < a s)
    (u : sigmaFieldSpace m n a ρ p) (x : T) :
    p s (ρ u.val x) = sigmaFieldMatrix m n a ρ p s hs u * p s x :=
  Classical.choose_spec (u.property s hs) x

def sigmaFieldAction (hs : m*n < a s) (hp : Function.Surjective (p s)) :
    sigmaFieldSpace m n a ρ p →ₐ[ℚ] Matrix (Fin n) (Fin n) F := by
  let r : sigmaFieldSpace m n a ρ p →+* Matrix (Fin n) (Fin n) F :=
    { toFun := sigmaFieldMatrix m n a ρ p s hs
      map_zero' := by
        apply sigmaFieldAction_unique m n a p s hs hp
        intro x
        rw [← sigmaFieldMatrix_apply]
        simp
      map_one' := by
        apply sigmaFieldAction_unique m n a p s hs hp
        intro x
        rw [← sigmaFieldMatrix_apply]
        simp
      map_add' := by
        intro u v
        apply sigmaFieldAction_unique m n a p s hs hp
        intro x
        rw [← sigmaFieldMatrix_apply,Matrix.add_mul,← sigmaFieldMatrix_apply,
          ← sigmaFieldMatrix_apply]
        change p s (ρ (u.val + v.val) x) = _
        rw [map_add,LinearMap.add_apply,map_add]
      map_mul' := by
        intro u v
        apply sigmaFieldAction_unique m n a p s hs hp
        intro x
        rw [← sigmaFieldMatrix_apply,Matrix.mul_assoc,← sigmaFieldMatrix_apply,
          ← sigmaFieldMatrix_apply]
        change p s (ρ (u.val * v.val) x) = _
        rw [map_mul,mul_apply_eq_comp] }
  exact r.toRatAlgHom

include hs hp in
theorem sigmaFieldAction_apply (u : sigmaFieldSpace m n a ρ p) (x : T) :
    p s (ρ u.val x) = sigmaFieldAction m n a ρ p s hs hp u * p s x :=
  sigmaFieldMatrix_apply m n a ρ p s hs u x

variable {D : Type*} [Ring D] [Algebra ℚ D]
    (inc : D →ₐ[ℚ] sigmaFieldSpace m n a ρ p)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (compat : ∀ d x, p s (ρ (inc d).val x) = W ((1 : F) ⊗ₜ[ℚ] d) s * p s x)

include hs hp compat in
theorem sigmaFieldAction_ground (d : D) :
    sigmaFieldAction m n a ρ p s hs hp (inc d) = W ((1 : F) ⊗ₜ[ℚ] d) s := by
  apply sigmaFieldAction_unique m n a p s hs hp
  intro x
  rw [← sigmaFieldAction_apply,compat]

include hs hp compat in
theorem sigmaFieldAction_span :
    Submodule.span F (Set.range ((sigmaFieldAction m n a ρ p s hs hp).comp inc)) = ⊤ := by
  let U := Submodule.span F (Set.range ((sigmaFieldAction m n a ρ p s hs hp).comp inc))
  have mem (z : F ⊗[ℚ] D) : W z s ∈ U := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,Pi.add_apply]; exact U.add_mem hx hy
    | tmul c d =>
      have he : c ⊗ₜ[ℚ] d = c • ((1 : F) ⊗ₜ[ℚ] d) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [he,map_smul,Pi.smul_apply,← sigmaFieldAction_ground m n a ρ p s hs hp inc W compat]
      exact U.smul_mem c (Submodule.subset_span ⟨d,rfl⟩)
  apply top_unique
  intro M _
  obtain ⟨z,hz⟩ := W.surjective (fun _ => M)
  have h := mem z
  rw [hz] at h
  exact h

end
end Q484.Curve

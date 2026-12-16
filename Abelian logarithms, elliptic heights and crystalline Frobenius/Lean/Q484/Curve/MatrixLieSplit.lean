import Q484.Curve.MatrixLieUnits
namespace Q484.Curve
open Module
open scoped Matrix Classical
noncomputable section
variable {F σ V R : Type*} [Field F] [Fintype σ] {n : ℕ}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Ring R] [Nontrivial R] [Algebra F R]

def lieFlatten (a : σ → ℕ) :
    (∀ s, Fin n → Fin (a s) → F) ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F) where
  toFun y z := y z.1 z.2.1 z.2.2
  invFun x s i p := x ⟨s,i,p⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem matrixLieSplit (W : R ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (ρ : R →ₐ[F] Module.End F V) :
    ∃ (a : σ → ℕ) (T : V ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F)),
      ∀ (s : σ) (r : R) (p : Fin (a s)) (x : V),
        (fun v => T (ρ r x) ⟨s,v,p⟩) = W r s *ᵥ (fun v => T x ⟨s,v,p⟩) := by
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    exact zero_ne_one (W.injective (Subsingleton.elim (W 0) (W 1)))
  let o : Fin n := ⟨0,hn⟩
  let φ := ρ.comp W.symm.toAlgHom
  let a := fun s => finrank F (lieCorner φ o s)
  let B : ∀ s, lieCorner φ o s ≃ₗ[F] (Fin (a s) → F) :=
    fun s => (finBasis F (lieCorner φ o s)).equivFun
  let T := ((LinearEquiv.ofBijective (lieParts φ o) (lieParts_bijective φ o)).trans
    (LinearEquiv.piCongrRight fun s => LinearEquiv.piCongrRight fun _ => B s)).trans
      (lieFlatten a)
  refine ⟨a,T,?_⟩
  intro s r p x
  funext v
  have he : liePart φ o s v (ρ r x) =
      ∑ k, W r s v k • liePart φ o s k x := by
    apply Subtype.ext
    change φ (lieUnit s o v) (ρ r x) = _
    have hr : ρ r = φ (W r) := by simp [φ]
    rw [hr,← Module.End.mul_apply,← map_mul,lieUnit_row]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower]
    rfl
  change B s (liePart φ o s v (ρ r x)) p =
    ∑ k, W r s v k * B s (liePart φ o s k x) p
  rw [he]
  simp [Finset.sum_apply]
end
end Q484.Curve


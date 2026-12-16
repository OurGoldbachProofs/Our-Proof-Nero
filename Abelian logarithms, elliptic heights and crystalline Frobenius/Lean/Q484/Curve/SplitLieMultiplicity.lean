import Q484.Curve.MatrixLieSplit

namespace Q484.Curve
open Module
open scoped Matrix Classical
set_option maxHeartbeats 1200000

theorem splitLieMultiplicity {F σ V R : Type*} [Field F] [Fintype σ] {n : ℕ}
    [AddCommGroup V] [Module F V] [Ring R] [Algebra F R]
    (W : R ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (ρ : R →ₐ[F] Module.End F V) (a : σ → ℕ)
    (T : V ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F))
    (hT : ∀ (s : σ) (r : R) (p : Fin (a s)) (x : V),
      (fun v => T (ρ r x) ⟨s,v,p⟩) = W r s *ᵥ (fun v => T x ⟨s,v,p⟩))
    (s : σ) (o : Fin n) :
    finrank F (LinearMap.range (ρ (W.symm (lieUnit s o o)))) = a s := by
  let P := ρ (W.symm (lieUnit s o o))
  have coord (t : σ) (i : Fin n) (p : Fin (a t)) (x : V) :
      T (P x) ⟨t,i,p⟩ = if t = s ∧ i = o then T x ⟨t,o,p⟩ else 0 := by
    have h := congrFun (hT t (W.symm (lieUnit s o o)) p x) i
    rw [W.apply_symm_apply] at h
    change T (P x) ⟨t,i,p⟩ = _ at h
    rw [h]
    by_cases ht : t = s
    · subst t
      by_cases hi : i = o
      · subst i
        simp [lieUnit,Matrix.mulVec,dotProduct,ite_and]
      · simp [lieUnit,Matrix.mulVec,dotProduct,hi]
    · simp [lieUnit,Matrix.mulVec,dotProduct,ht]
  let q : LinearMap.range P →ₗ[F] (Fin (a s) → F) := {
    toFun x p := T x.val ⟨s,o,p⟩
    map_add' := by intro x y; funext p; simp
    map_smul' := by intro c x; funext p; simp }
  have inj : Function.Injective q := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    have he (p : Fin (a s)) : T x ⟨s,o,p⟩ = T y ⟨s,o,p⟩ := by
      have hh : T (P x) ⟨s,o,p⟩ = T (P y) ⟨s,o,p⟩ := congrFun h p
      simpa [coord] using hh
    apply Subtype.ext
    apply T.injective
    funext u
    obtain ⟨t,i,p⟩ := u
    change T (P x) ⟨t,i,p⟩ = T (P y) ⟨t,i,p⟩
    rw [coord,coord]
    split
    · rename_i ht
      obtain ⟨rfl,_⟩ := ht
      exact he p
    · rfl
  have sur : Function.Surjective q := by
    intro z
    let w : (Σ t, Fin n × Fin (a t)) → F :=
      fun u => if h : u.1 = s then z (Fin.cast (congrArg a h) u.2.2) else 0
    refine ⟨⟨P (T.symm w),T.symm w,rfl⟩,?_⟩
    funext p
    change T (P (T.symm w)) ⟨s,o,p⟩ = z p
    rw [coord,T.apply_symm_apply]
    simp [w]
  simpa using (LinearEquiv.ofBijective q ⟨inj,sur⟩).finrank_eq

end Q484.Curve

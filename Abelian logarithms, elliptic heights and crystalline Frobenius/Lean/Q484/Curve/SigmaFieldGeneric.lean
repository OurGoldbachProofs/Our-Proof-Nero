import Q484.Curve.SigmaGeneric
import Q484.Curve.GeneralSigmaRows

namespace Q484.Curve
open Module MvPolynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {g m n a : ℕ}

private theorem sigma_entry_sum
    (p : (Fin g → F) →ₗ[F] Matrix (Fin n) (Fin a) F)
    (v : Fin g → F) (r : Fin n) (c : Fin a) :
    p v r c = ∑ k, v k * p (Pi.single k 1) r c := by
  have h : v = ∑ k, v k • Pi.single k (1 : F) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul]

set_option maxHeartbeats 1200000 in
theorem sigma_field_generic [Infinite F]
    (p : (Fin g → F) →ₗ[F] Matrix (Fin n) (Fin a) F)
    (u : Fin m → Module.End F (Fin g → F))
    (pL : (Fin g → L) →ₗ[L] Matrix (Fin n) (Fin a) L)
    (uL : Fin m → Module.End L (Fin g → L))
    (hp : ∀ k r c, pL (Pi.single k 1) r c = algebraMap F L (p (Pi.single k 1) r c))
    (hu : ∀ j k l, uL j (Pi.single k 1) l = algebraMap F L (u j (Pi.single k 1) l))
    (v : Fin m → Fin g → L)
    (hv : AlgebraicIndependent F (fun t : Fin m × Fin g => v t.1 t.2))
    (hrows : ∀ r, pL (∑ j, uL j (v j)) r ∈
      Submodule.span L (Set.range fun i => generalSigmaStack pL v i)) :
    ∀ w : Fin m → Fin g → F, LinearIndependent F (fun i => generalSigmaStack p w i) →
      ∀ r, (∑ j, (p.comp (u j)) (w j)) r ∈
        Submodule.span F (Set.range fun i => generalSigmaStack p w i) := by
  intro w hi r
  let M : Matrix (Fin a) (Fin m × Fin n) (MvPolynomial (Fin m × Fin g) F) :=
    Matrix.of fun c t => ∑ k : Fin g, X (t.1,k) * C (p (Pi.single k 1) t.2 c)
  let z : Fin a → MvPolynomial (Fin m × Fin g) F := fun c =>
    ∑ j : Fin m, ∑ k : Fin g, X (j,k) * C ((p.comp (u j)) (Pi.single k 1) r c)
  let x := fun t : Fin m × Fin g => v t.1 t.2
  have hcomp (j : Fin m) (k : Fin g) (c : Fin a) :
      (pL.comp (uL j)) (Pi.single k 1) r c =
        algebraMap F L ((p.comp (u j)) (Pi.single k 1) r c) := by
    simp only [LinearMap.comp_apply]
    rw [sigma_entry_sum pL, sigma_entry_sum p]
    simp only [map_sum,map_mul,hp,hu]
  have hm : (fun t c => aeval x (M c t)) = (fun t => generalSigmaStack pL v t) := by
    funext t c
    change _ = pL (v t.1) t.2 c
    rw [sigma_entry_sum pL]
    simp [M,x,hp]
  have hz : (fun c => aeval x (z c)) = pL (∑ j, uL j (v j)) r := by
    funext c
    rw [map_sum pL,Matrix.sum_apply]
    change _ = ∑ j, (pL.comp (uL j)) (v j) r c
    simp only [z,map_sum,map_mul,aeval_X,aeval_C]
    apply Finset.sum_congr rfl
    intro j _
    rw [sigma_entry_sum (pL.comp (uL j))]
    simp only [x,hcomp]
  have hmem : (fun c => aeval x (z c)) ∈ columnsAt M x := by
    rw [columnsAt,hm,hz]
    exact hrows r
  refine sigma_generic_mem M z hv hmem (fun t => w t.1 t.2) _ _ ?_ ?_ hi
  · intro c t
    change _ = p (w t.1) t.2 c
    rw [sigma_entry_sum p]
    simp [M]
  · intro c
    rw [Matrix.sum_apply]
    simp only [z,map_sum,map_mul,aeval_X,aeval_C]
    apply Finset.sum_congr rfl
    intro j _
    rw [sigma_entry_sum (p.comp (u j))]
    simp

end Q484.Curve

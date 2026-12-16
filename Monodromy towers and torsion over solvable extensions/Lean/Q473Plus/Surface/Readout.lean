import Q473Plus.Surface.Action

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R]

def readout (u z : R) : (Fin 4 → R) →ₗ[R] (R × R) where
  toFun x := (u*x 2-z*x 0,u*x 3-z*x 1)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

theorem readout_surj (D u z : R) (hu : IsUnit (u^2-D*z^2)) :
    Function.Surjective (readout u z) := by
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hu
  rintro ⟨i,j⟩
  refine ⟨![D*z*e*i,D*z*e*j,u*e*i,u*e*j],?_⟩
  ext <;> simp [readout]
  · linear_combination i*he
  · linear_combination j*he

theorem linear_base (D t c a b v w i j : R) :
    ![(a*v+D*b*w)*i,(a*v+D*b*w)*j,(b*v+a*w)*i,(b*v+a*w)*j] ∈
      surfaceProduct D t c a b v w := by
  apply Submodule.subset_span
  refine ⟨linMat D a b i 0 j,Submodule.subset_span
    (Or.inl ⟨1,0,0,i,0,j,by simp⟩),_,surfaceP_base D t v w,?_⟩
  funext n
  fin_cases n <;> simp [mulVec,dotProduct,Fin.sum_univ_four,linMat] <;> ring

theorem readout_kernel (D t c a b v w u z : R) (hu : IsUnit (u^2-D*z^2))
    (eu : u = a*v+D*b*w) (ez : z = b*v+a*w) :
    LinearMap.ker (readout u z) ≤ surfaceProduct D t c a b v w := by
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hu
  intro x hx
  have hx' : readout u z x = 0 := hx
  have h₁ : u*x 2-z*x 0 = 0 := congrArg Prod.fst hx'
  have h₂ : u*x 3-z*x 1 = 0 := congrArg Prod.snd hx'
  have H := linear_base D t c a b v w (e*(u*x 0-D*z*x 2)) (e*(u*x 1-D*z*x 3))
  rw [← eu, ← ez] at H
  convert H using 1
  funext n
  fin_cases n <;> simp
  · linear_combination -x 0*he + D*z*e*h₁
  · linear_combination -x 1*he + D*z*e*h₂
  · linear_combination -x 2*he + u*e*h₁
  · linear_combination -x 3*he + u*e*h₂

theorem readout_semi (D t c a b v w u z i j s : R) :
    (t*(-u*w-z*v)*i+t*c*(u*v+D*z*w)*s,t*(-u*w-z*v)*j) ∈
      (surfaceProduct D t c a b v w).map (readout u z) := by
  refine ⟨(t • semiMat D i 0 j (c*s)) *ᵥ ![v,0,w,0],Submodule.subset_span
    ⟨_,Submodule.subset_span (Or.inr ⟨i,0,j,s,rfl⟩),_,surfaceP_base D t v w,rfl⟩,?_⟩
  rw [smul_mulVec]
  ext <;> simp [readout,mulVec,dotProduct,Fin.sum_univ_four,semiMat] <;> ring

theorem readout_upper (D t c a b v w u z : R)
    (eu : u = a*v+D*b*w) (ez : z = b*v+a*w)
    (I J : Ideal R) (hi : t^2 ∈ I) (hj : t^2 ∈ J)
    (hx : t*(-u*w-z*v) ∈ I) (hy : t*(-u*w-z*v) ∈ J)
    (hs : t*c*(u*v+D*z*w) ∈ I) :
    (surfaceProduct D t c a b v w).map (readout u z) ≤ Submodule.prod I J := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply action_test
  · intro x
    change readout u z (t^2 • x) ∈ I.prod J
    rw [map_smul]
    exact ⟨Ideal.mul_mem_right _ I hi,Ideal.mul_mem_right _ J hj⟩
  · intro i j
    have E : readout u z (linMat D a b i 0 j *ᵥ ![v,0,w,0]) = 0 := by
      rw [eu,ez]
      ext <;> simp [readout,mulVec,dotProduct,Fin.sum_univ_four,linMat] <;> ring
    apply Submodule.mem_comap.mpr
    rw [E]
    exact Submodule.zero_mem _
  · intro i j s
    apply Submodule.mem_comap.mpr
    have E : readout u z ((t • semiMat D i 0 j (c*s)) *ᵥ ![v,0,w,0]) =
        (t*(-u*w-z*v)*i+t*c*(u*v+D*z*w)*s,t*(-u*w-z*v)*j) := by
      rw [smul_mulVec]
      ext <;> simp [readout,mulVec,dotProduct,Fin.sum_univ_four,semiMat] <;> ring
    rw [E]
    exact ⟨I.add_mem (Ideal.mul_mem_right _ I hx) (Ideal.mul_mem_right _ I hs),
      Ideal.mul_mem_right _ J hy⟩

end Q473Plus.Surface

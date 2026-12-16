import Q473Plus.Surface.Bracket

namespace Q473Plus.Surface
variable {R : Type*} [CommRing R]

theorem linMat_scale (D e f x y z r : R) :
    r • linMat D e f x y z = linMat D (r*e) (r*f) x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linMat] <;> ring

theorem semiMat_scale (D x y z s r : R) :
    r • semiMat D x y z s = semiMat D (r*x) (r*y) (r*z) (r*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [semiMat] <;> ring

/-- All the lattices are contained in the reference lattice, independently of N. -/
theorem surface_bound_above (D t c a b : R) :
    surfaceF D t c a b ≤ surfaceF D 1 1 1 0 := by
  apply Submodule.span_le.mpr
  rintro _ (⟨k,u,v,x,y,z,rfl⟩ | ⟨x,y,z,s,rfl⟩)
  · simpa using lin_mem D 1 1 1 0 0 (a*k+t^2*u) (b*k+t^2*v) x y z
  · rw [semiMat_scale]
    simpa using semi_mem D 1 1 1 0 (t*x) (t*y) (t*z) (t*(c*s))

/-- Their common floor is t² times the reference lattice. -/
theorem surface_bound_below (D t c a b : R) (hc : c ∣ t) :
    (surfaceF D 1 1 1 0).map (t^2 • LinearMap.id) ≤ surfaceF D t c a b := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ (⟨k,u,v,x,y,z,rfl⟩ | ⟨x,y,z,s,rfl⟩)
  · change t^2 • linMat D (1*k+1^2*u) (0*k+1^2*v) x y z ∈ surfaceF D t c a b
    simp only [linMat_scale, one_mul, one_pow, zero_mul, zero_add]
    simpa using lin_mem D t c a b 0 (k+u) v x y z
  · obtain ⟨w,hw⟩ := dvd_mul_of_dvd_left hc s
    change t^2 • ((1 : R) • semiMat D x y z (1*s)) ∈ surfaceF D t c a b
    simp only [one_smul, one_mul, sq, ← smul_smul]
    rw [semiMat_scale D x y z s t, hw]
    exact semi_mem D t c a b _ _ _ _

theorem surface_compare (D t c a b e f : R) (hc : c ∣ t)
    {X : Matrix (Fin 4) (Fin 4) R} (h : X ∈ surfaceF D t c e f) :
    t^2 • X ∈ surfaceF D t c a b :=
  surface_bound_below D t c a b hc ⟨X,surface_bound_above D t c e f h,rfl⟩

end Q473Plus.Surface


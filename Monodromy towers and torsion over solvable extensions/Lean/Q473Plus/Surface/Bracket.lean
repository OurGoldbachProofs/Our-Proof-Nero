import Q473Plus.Exact.Bracket

namespace Q473Plus.Surface
variable {R : Type*} [CommRing R]

/-- Real coordinates precede imaginary coordinates. The square of ω is D.
The traceless matrix has diagonal x,-x and off-diagonal entries y,z. -/
def linMat (D a b x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a*x, a*y, D*b*x, D*b*y;
     a*z, -(a*x), D*b*z, -(D*b*x);
     b*x, b*y, a*x, a*y;
     b*z, -(b*x), a*z, -(a*x)]

/-- The operator (B + sωI)σ, with B traceless. -/
def semiMat (D x y z s : R) : Matrix (Fin 4) (Fin 4) R :=
  !![x, y, -(D*s), 0;
     z, -x, 0, -(D*s);
     s, 0, -x, -y;
     0, s, -z, x]

def surfaceGenerators (D t c a b : R) : Set (Matrix (Fin 4) (Fin 4) R) :=
  {M | (∃ k u v x y z : R, M = linMat D (a*k + t^2*u) (b*k + t^2*v) x y z) ∨
    (∃ x y z s : R, M = t • semiMat D x y z (c*s))}

def surfaceF (D t c a b : R) := Submodule.span R (surfaceGenerators D t c a b)



open Q473Plus.Exact

def matBracket (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) R →ₗ[R] Matrix (Fin 4) (Fin 4) R →ₗ[R] Matrix (Fin 4) (Fin 4) R :=
  LinearMap.mul R _ - (LinearMap.mul R _).flip

theorem matBracket_apply (A B : Matrix (Fin 4) (Fin 4) R) :
    matBracket R A B = A * B - B * A := rfl

set_option maxHeartbeats 1800000 in
theorem lin_lin (D a b e f x y z X Y Z : R) :
    matBracket R (linMat D a b x y z) (linMat D e f X Y Z) =
      linMat D (a*e+D*b*f) (a*f+b*e)
        (y*Z-z*Y) (2*(x*Y-X*y)) (2*(z*X-x*Z)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matBracket_apply, linMat] <;> ring

set_option maxHeartbeats 1800000 in
theorem lin_semi (D a b x y z X Y Z s t : R) :
    matBracket R (linMat D a b x y z) (t • semiMat D X Y Z s) =
      t • semiMat D (a*(y*Z-z*Y)+2*b*D*s*x) (a*2*(x*Y-X*y)+2*b*D*s*y)
        (a*2*(z*X-x*Z)+2*b*D*s*z) (b*(2*x*X+y*Z+z*Y)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matBracket_apply, linMat, semiMat] <;> ring

set_option maxHeartbeats 1800000 in
theorem semi_semi (D t x y z s X Y Z S : R) :
    matBracket R (t • semiMat D x y z s) (t • semiMat D X Y Z S) =
      linMat D (t^2) 0 (y*Z-z*Y) (2*(x*Y-X*y)) (2*(z*X-x*Z)) +
      linMat D 0 (t^2) (2*(s*X-S*x)) (2*(s*Y-S*y)) (2*(s*Z-S*z)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matBracket_apply, linMat, semiMat] <;> ring

theorem lin_mem (D t c a b k u v x y z : R) :
    linMat D (a*k+t^2*u) (b*k+t^2*v) x y z ∈ surfaceF D t c a b :=
  Submodule.subset_span (show _ ∈ surfaceGenerators D t c a b from
    Or.inl ⟨k,u,v,x,y,z,rfl⟩)

theorem semi_mem (D t c a b x y z s : R) :
    t • semiMat D x y z (c*s) ∈ surfaceF D t c a b :=
  Submodule.subset_span (show _ ∈ surfaceGenerators D t c a b from
    Or.inr ⟨x,y,z,s,rfl⟩)

theorem surface_bracket_le (D t c a b : R) (hb : c ∣ b) (ht : c ∣ t^2) :
    bracketSpan (matBracket R) (surfaceF D t c a b) ≤
      surfaceF D t c (a^2+D*b^2) (2*a*b) := by
  have mixed (k u v x y z X Y Z s : R) :
      matBracket R (linMat D (a*k+t^2*u) (b*k+t^2*v) x y z)
        (t • semiMat D X Y Z (c*s)) ∈ surfaceF D t c (a^2+D*b^2) (2*a*b) := by
    rw [lin_semi]
    obtain ⟨w,hw⟩ := dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_of_dvd_left hb k) (dvd_mul_of_dvd_left ht v))
      (2*x*X+y*Z+z*Y)
    rw [hw]
    exact semi_mem _ _ _ _ _ _ _ _ _
  unfold surfaceF
  apply bracketSpan_le
  rintro _ (⟨k,u,v,x,y,z,rfl⟩ | ⟨x,y,z,s,rfl⟩) _
    (⟨l,U,V,X,Y,Z,rfl⟩ | ⟨X,Y,Z,S,rfl⟩)
  · rw [lin_lin]
    have h₁ : (a*k+t^2*u)*(a*l+t^2*U)+D*(b*k+t^2*v)*(b*l+t^2*V) =
        (a^2+D*b^2)*(k*l)+t^2*(a*k*U+u*a*l+t^2*u*U+D*(b*k*V+v*b*l+t^2*v*V)) := by ring
    have h₂ : (a*k+t^2*u)*(b*l+t^2*V)+(b*k+t^2*v)*(a*l+t^2*U) =
        2*a*b*(k*l)+t^2*(a*k*V+u*b*l+t^2*u*V+b*k*U+v*a*l+t^2*v*U) := by ring
    rw [h₁,h₂]
    exact lin_mem _ _ _ _ _ _ _ _ _ _ _
  · exact mixed _ _ _ _ _ _ _ _ _ _
  · rw [matBracket_apply, ← neg_sub]
    exact Submodule.neg_mem _ (mixed l U V X Y Z x y z s)
  · rw [semi_semi]
    apply Submodule.add_mem
    · simpa [surfaceF] using lin_mem D t c (a^2+D*b^2) (2*a*b) 0 1 0
        (y*Z-z*Y) (2*(x*Y-X*y)) (2*(z*X-x*Z))
    · simpa [surfaceF] using lin_mem D t c (a^2+D*b^2) (2*a*b) 0 0 1
        (2*(c*s*X-c*S*x)) (2*(c*s*Y-c*S*y)) (2*(c*s*Z-c*S*z))

end Q473Plus.Surface


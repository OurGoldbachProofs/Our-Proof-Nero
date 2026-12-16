import Q473Plus.Surface.Bracket

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R]

def surfaceP (D t v w : R) : Submodule R (Fin 4 → R) where
  carrier := {x | ∃ k : R, ∃ y : Fin 4 → R,
    x = k • ![v,0,w,0] + t^2 • y ∧ t^2 ∣ v*y 1 + D*w*y 3}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨j,x,rfl,hx⟩ ⟨k,y,rfl,hy⟩
    refine ⟨j+k,x+y,by rw [add_smul,smul_add]; abel,?_⟩
    simp only [Pi.add_apply,mul_add]
    rw [add_add_add_comm]
    exact dvd_add hx hy
  smul_mem' := by
    rintro c _ ⟨k,y,rfl,hy⟩
    refine ⟨c*k,c • y,by rw [smul_add,mul_smul,smul_comm c (t^2)],?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    convert dvd_mul_of_dvd_right hy c using 1
    ring

def surfaceProduct (D t c a b v w : R) :=
  Submodule.span R {x : Fin 4 → R | ∃ M ∈ surfaceF D t c a b,
    ∃ y ∈ surfaceP D t v w, M *ᵥ y = x}

theorem surfaceP_base (D t v w : R) : ![v,0,w,0] ∈ surfaceP D t v w :=
  ⟨1,0,by simp⟩

theorem surfaceP_horizontal (D t v w x y : R) :
    t^2 • ![x,0,y,0] ∈ surfaceP D t v w :=
  ⟨0,![x,0,y,0],by simp⟩

theorem surface_floor (D t c a b v w : R) (hn : a^2-D*b^2=1)
    (x : Fin 4 → R) : t^2 • x ∈ surfaceProduct D t c a b v w := by
  have single (i j u s : R) :
      t^2 • ![i*u,j*u,i*s,j*s] ∈ surfaceProduct D t c a b v w := by
    apply Submodule.subset_span
    refine ⟨linMat D a b i 0 j,Submodule.subset_span
      (Or.inl ⟨1,0,0,i,0,j,by simp⟩),_,surfaceP_horizontal D t v w
      (a*u-D*b*s) (a*s-b*u),?_⟩
    rw [mulVec_smul]
    congr 1
    funext k
    fin_cases k <;> simp [mulVec,dotProduct,Fin.sum_univ_four,linMat]
    all_goals first | linear_combination i*u*hn | linear_combination j*u*hn |
      linear_combination i*s*hn | linear_combination j*s*hn
  have H := Submodule.add_mem (surfaceProduct D t c a b v w)
    (single 1 0 (x 0) (x 2)) (single 0 1 (x 1) (x 3))
  rw [← smul_add] at H
  convert H using 1
  congr 1
  funext k
  fin_cases k <;> simp

theorem action_test (D t c a b v w : R) (Q : Submodule R (Fin 4 → R))
    (floor : ∀ x : Fin 4 → R, t^2 • x ∈ Q)
    (linear : ∀ i j : R, linMat D a b i 0 j *ᵥ ![v,0,w,0] ∈ Q)
    (semi : ∀ i j s : R, (t • semiMat D i 0 j (c*s)) *ᵥ ![v,0,w,0] ∈ Q) :
    surfaceProduct D t c a b v w ≤ Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,hM,_,⟨k,y,rfl,_⟩,rfl⟩
  rw [mulVec_add,mulVec_smul,mulVec_smul]
  refine Q.add_mem (Q.smul_mem k ?_) (floor _)
  induction hM using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih jh => rw [add_mulVec]; exact Q.add_mem ih jh
  | smul r _ _ ih => rw [smul_mulVec]; exact Q.smul_mem r ih
  | mem M h =>
    rcases h with ⟨l,u,s,i,o,j,rfl⟩ | ⟨i,o,j,s,rfl⟩
    · have H := Q.add_mem (linear (l*i) (l*j))
        (floor (linMat D u s i 0 j *ᵥ ![v,0,w,0]))
      convert H using 1
      funext n
      fin_cases n <;> simp [mulVec,dotProduct,Fin.sum_univ_four,linMat] <;> ring
    · convert semi i j s using 1
      rw [smul_mulVec,smul_mulVec]
      congr 1
      funext n
      fin_cases n <;> simp [mulVec,dotProduct,Fin.sum_univ_four,semiMat]

end Q473Plus.Surface

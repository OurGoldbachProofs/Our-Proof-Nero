import Q473Plus.Lie.TripleSystem
import Q473Plus.Lie.Contraction

namespace Q473Plus.Lie.Triple
variable {K V : Type*} [Field K] [NormedAddCommGroup V] [Module K V]
    [IsUltrametricDist V] (b : V →ₗ[K] V →ₗ[K] V)
    (bound : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖)

private theorem parts (x : Coords V) : ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2.1‖ ≤ ‖x‖ ∧ ‖x.2.2‖ ≤ ‖x‖ := by
  simp only [Prod.norm_def]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem add_bound {u v : V} {C : ℝ} (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) :
    ‖u+v‖ ≤ C := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

include bound

theorem quad_bound (x : Coords V) : ‖quad b x‖ ≤ ‖x‖ ^ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := parts x
  simp only [quad,Prod.norm_def,max_le_iff,pow_two] at *
  exact ⟨(bound _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity)),
    (bound _ _).trans (mul_le_mul h₃ h₁ (norm_nonneg _) (by positivity)),
    (bound _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))⟩

theorem boundary_bound (x y w : Coords V) :
    ‖boundary b y w - boundary b x w‖ ≤ dist y x * ‖w‖ := by
  obtain ⟨h₁,h₂,h₃⟩ := parts (y-x)
  obtain ⟨k₁,k₂,k₃⟩ := parts w
  rw [dist_eq_norm]
  have h : boundary b y w - boundary b x w = boundary b (y-x) w := by
    simp only [boundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_sub,
      Prod.snd_sub, map_sub, LinearMap.sub_apply]
    abel
  rw [h]
  exact add_bound (add_bound
    ((bound _ _).trans (mul_le_mul h₁ k₁ (norm_nonneg _) (norm_nonneg _)))
    ((bound _ _).trans (mul_le_mul h₂ k₂ (norm_nonneg _) (norm_nonneg _))))
    ((bound _ _).trans (mul_le_mul h₃ k₃ (norm_nonneg _) (norm_nonneg _)))

theorem diff_bound (x y w : Coords V) :
    ‖differential b y w - differential b x w‖ ≤ dist y x * ‖w‖ := by
  obtain ⟨h₁,h₂,h₃⟩ := parts (y-x)
  obtain ⟨k₁,k₂,k₃⟩ := parts w
  have aux {s t u v : V} (hs : ‖s‖ ≤ ‖y-x‖) (ht : ‖t‖ ≤ ‖w‖)
      (hu : ‖u‖ ≤ ‖w‖) (hv : ‖v‖ ≤ ‖y-x‖) :
      ‖b s t + b u v‖ ≤ dist y x * ‖w‖ := by
    rw [dist_eq_norm]
    exact add_bound ((bound _ _).trans (mul_le_mul hs ht (norm_nonneg _) (norm_nonneg _)))
      ((bound _ _).trans ((mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _)).trans
        (mul_comm _ _).le))
  let z := y - x
  have he : differential b y w - differential b x w =
      (b z.2.1 w.2.2 + b w.2.1 z.2.2, b z.2.2 w.1 + b w.2.2 z.1,
       b z.1 w.2.1 + b w.1 z.2.1) := by
    ext <;> simp only [z,differential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Prod.fst_sub,Prod.snd_sub,map_sub,LinearMap.sub_apply] <;> abel
  rw [he, Prod.norm_def, Prod.norm_def]
  exact max_le (aux h₂ k₃ k₂ h₃) (max_le (aux h₃ k₁ k₃ h₁) (aux h₁ k₂ k₁ h₂))

theorem correct [CompleteSpace V] [IsUltrametricDist (Coords V)]
    (jac : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (skew : ∀ x y, b x y = -b y x) (alt : ∀ x, b x x = 0)
    (cont : Continuous (residual b))
    (P : Coords V →+ Coords V) (Q : V →+ Coords V) (x : Coords V)
    {a C q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C) (hq : 0 ≤ q) (hlt : q < 1)
    (margin : C^2*a ≤ q) (base : ‖residual b x‖ ≤ a)
    (hp : ∀ w, ‖P w‖ ≤ C*‖w‖) (hQ : ∀ w, ‖Q w‖ ≤ C*‖w‖)
    (initial : ∀ w, ‖differential b x (P w) + Q (boundary b x w) - w‖ ≤ q * ‖w‖) :
    ∃ y : Coords V, dist y x ≤ C*a ∧ b y.1 y.2.1 = y.2.2 ∧
      b y.2.2 y.1 = (2 : K) • y.1 ∧ b y.2.1 y.2.2 = (2 : K) • y.2.1 := by
  have hs := stable_split (differential b) (boundary b) P Q x hc margin hp hQ
    (diff_bound b bound x) (boundary_bound b bound x) initial
  obtain ⟨y,hy,hzero⟩ := solve_quadratic (residual b) (differential b) (boundary b)
    P Q (quad b) x ha hc hq hlt margin base cont (expansion b) (bianchi b jac skew alt)
    hp (quad_bound b bound) hs
  exact ⟨y,hy,exact_triple b y hzero⟩

end Q473Plus.Lie.Triple

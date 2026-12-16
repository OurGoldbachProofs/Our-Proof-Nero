import Q473Plus.Elliptic.Residual

namespace Q473Plus.Elliptic.Theta
open Matrix
open scoped commutatorElement
variable {R G : Type*} [CommRing R] [Group G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R)

def congruence (r : R) : Subgroup G where
  carrier := {g | ∃ X, ρ g = 1 + r • X}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro g h ⟨X,hx⟩ ⟨Y,hy⟩
    refine ⟨X * ρ h + Y,?_⟩
    rw [map_mul,hx,add_mul,one_mul,smul_mul_assoc,smul_add,hy]
    abel
  inv_mem' := by
    rintro g ⟨X,hx⟩
    refine ⟨-(ρ g⁻¹ * X),?_⟩
    have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rw [hx,mul_add,mul_one,mul_smul_comm] at h
    rw [smul_neg,← sub_eq_add_neg]
    exact eq_sub_of_add_eq h

theorem square_congruence (r : R) :
    ⁅congruence ρ r,congruence ρ r⁆ ≤ congruence ρ (r*r) := by
  apply Subgroup.commutator_le.mpr
  rintro g ⟨X,hx⟩ h ⟨Y,hy⟩
  have e : ρ (g*h) = ρ (h*g) + (r*r) • (X*Y - Y*X) := by
    rw [map_mul,map_mul,hx,hy]
    simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_sub,mul_smul]
    abel
  refine ⟨(X*Y-Y*X)*ρ (h*g)⁻¹,?_⟩
  rw [show ⁅g,h⁆ = (g*h)*(h*g)⁻¹ by simp [commutatorElement_def,mul_assoc],
    map_mul,e,add_mul,smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]

theorem det_derived (h : ℕ) (hh : 1 ≤ h) (g : G) (hg : g ∈ Subgroup.derivedSeries G h) :
    (ρ g).det = 1 := by
  let K : Subgroup G := {
    carrier := {g | (ρ g).det = 1}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change (ρ a).det = 1 at ha
      change (ρ b).det = 1 at hb
      change (ρ (a*b)).det = 1
      rw [map_mul,det_mul,ha,hb,one_mul]
    inv_mem' := by
      intro a ha
      change (ρ a).det = 1 at ha
      change (ρ a⁻¹).det = 1
      rw [← one_mul (ρ a⁻¹).det,← ha,← det_mul,← map_mul,mul_inv_cancel,map_one,det_one,ha] }
  have sub : Subgroup.derivedSeries G 1 ≤ K := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    change (ρ ⁅a,b⁆).det = 1
    rw [show ⁅a,b⁆ = (a*b)*(b*a)⁻¹ by simp [commutatorElement_def,mul_assoc],
      map_mul,det_mul,map_mul,det_mul,mul_comm (ρ a).det,← det_mul,
      ← map_mul,← det_mul,← map_mul,mul_inv_cancel,map_one,det_one]
  exact sub (Subgroup.derivedSeries_antitone G hh hg)

end Q473Plus.Elliptic.Theta

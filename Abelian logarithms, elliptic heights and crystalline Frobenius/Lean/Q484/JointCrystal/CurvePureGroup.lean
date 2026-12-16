import Q484.Height.WeierstrassPure
import Q484.Crystal.Unipotent

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal
noncomputable section

abbrev Mat2 (K : Type) := Matrix (Fin 2) (Fin 2) K

def sameDet (K : Type) [CommRing K] [IsDomain K] : Subgroup ((Mat2 K)ˣ × (Mat2 K)ˣ) where
  carrier := {u | u.1.val.det = u.2.val.det}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.1.val.det = a.2.val.det at ha
    change b.1.val.det = b.2.val.det at hb
    change (a.1.val * b.1.val).det = (a.2.val * b.2.val).det
    rw [Matrix.det_mul, Matrix.det_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change a.1.val.det = a.2.val.det at ha
    change (a.1⁻¹).val.det = (a.2⁻¹).val.det
    have h : a.1.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp a.1.isUnit).ne_zero
    apply mul_left_cancel₀ h
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one, ha, ← Matrix.det_mul,
      Units.mul_inv, Matrix.det_one]

variable {K G : Type} [Field K] [Group G]

private theorem cmShear (r s : G →* (Mat2 K)ˣ)
    (comm : ∀ g h, s g * s h = s h * s g)
    (lift : ∀ M : Mat2 K, M.det ≠ 0 → ∃ g, (r g).val = M)
    (D B : Mat2 K) (hd : D.det ≠ 0) (hb : B.det ≠ 0) (he : D*B = B*(B*D)) :
    ∃ g, (r g).val = B ∧ s g = 1 := by
  obtain ⟨g,hg⟩ := lift D hd
  obtain ⟨h,hh⟩ := lift B hb
  refine ⟨g*h*(h*g)⁻¹, ?_, by rw [map_mul,map_inv,map_mul,map_mul,comm g h,mul_inv_cancel]⟩
  have hh' : r (g*h) = r h * r (h*g) := by
    rw [map_mul,map_mul]
    apply Units.ext
    simpa only [Units.val_mul,hg,hh] using (show (r g).val * (r h).val =
      (r h).val * ((r h).val * (r g).val) by rw [hg,hh,he])
  rw [map_mul, map_inv, hh', mul_inv_cancel_right, hh]

theorem cmPure (r s : G →* (Mat2 K)ˣ)
    (comm : ∀ g h, s g * s h = s h * s g)
    (lift : ∀ M : Mat2 K, M.det ≠ 0 → ∃ g, (r g).val = M)
    (ht : (2 : K) ≠ 0) (A : Mat2 K) (ha : A.det = 1) :
    ∃ g, (r g).val = A ∧ s g = 1 := by
  have up (u : K) : ∃ g, (r g).val = upperShear u ∧ s g = 1 := by
    apply cmShear r s comm lift !![2,0;0,1]
    · simp [Matrix.det_fin_two,ht]
    · simp [Matrix.det_fin_two,upperShear]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperShear, Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have lo (u : K) : ∃ g, (r g).val = lowerShear u ∧ s g = 1 := by
    apply cmShear r s comm lift !![1,0;0,2]
    · simp [Matrix.det_fin_two,ht]
    · simp [Matrix.det_fin_two,lowerShear]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerShear, Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  obtain ⟨z,rfl⟩ := fiveShears_surj A ha
  obtain ⟨a,ha₁,ha₂⟩ := up (z 0)
  obtain ⟨b,hb₁,hb₂⟩ := lo (z 1)
  obtain ⟨c,hc₁,hc₂⟩ := up (z 2)
  obtain ⟨d,hd₁,hd₂⟩ := lo (z 3)
  obtain ⟨e,he₁,he₂⟩ := up (z 4)
  exact ⟨a*b*c*d*e, by simp [fiveShears,ha₁,hb₁,hc₁,hd₁,he₁],
    by simp [ha₂,hb₂,hc₂,hd₂,he₂]⟩

end
end Q484.JointCrystal



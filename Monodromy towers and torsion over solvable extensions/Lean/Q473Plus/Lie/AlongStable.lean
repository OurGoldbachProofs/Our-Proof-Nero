import Q473Plus.Lie.Sandwich
namespace Q473Plus.Lie.Nearby
open Matrix
variable {R V : Type} [CommRing R] [CommRing V] {r d : ℕ}

theorem flat_congr (j : R →+* V) (β : Fin r → V) (t : R)
    (x y : Fin r → Fin d → R) (h : ∀ k i, t ∣ x k i - y k i) (i : Fin d) :
    j t ∣ flat j β x i - flat j β y i := by
  rw [flat,flat,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  rw [← mul_sub,← map_sub]
  exact dvd_mul_of_dvd_right (map_dvd j (h k i)) _

def alongGroup (j : R →+* V) (β : Fin r → V) (t : R) (w : Fin d → V) :
    AddSubgroup (Fin r → Fin d → R) where
  carrier := {x | along j β (j t) w x}
  zero_mem' := ⟨0,by simp [flat]⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,fun i => ?_⟩
    have e : flat j β (x+y) i = flat j β x i + flat j β y i := by
      simp [flat,mul_add,Finset.sum_add_distrib]
    rw [e,mul_add,add_sub_add_comm]
    exact dvd_add (ha i) (hb i)
  neg_mem' := by
    rintro x ⟨a,ha⟩
    refine ⟨-a,fun i => ?_⟩
    have e : flat j β (-x) i = -flat j β x i := by simp [flat,Finset.sum_neg_distrib]
    rw [e,mul_neg,show -flat j β x i - -(w i * a) = -(flat j β x i - w i * a) by ring]
    exact dvd_neg.mpr (ha i)

theorem flat_mulVec (j : R →+* V) (β : Fin r → V) (A : Matrix (Fin d) (Fin d) R)
    (x : Fin r → Fin d → R) (i : Fin d) :
    flat j β (fun k => A *ᵥ x k) i = (A.map j *ᵥ flat j β x) i := by
  simp only [flat,mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem along_stable (j : R →+* V) (β : Fin r → V) (t : R) (w : Fin d → V)
    (A B : Matrix (Fin d) (Fin d) R) (red : ∀ i k, t ∣ A i k - B i k)
    (z : V) (hz : B.map j *ᵥ w = z • w)
    (x : Fin r → Fin d → R) (hx : x ∈ alongGroup j β t w) :
    (fun k => A *ᵥ x k) ∈ alongGroup j β t w := by
  obtain ⟨c,hc⟩ := hx
  refine ⟨z*c,fun i => ?_⟩
  have h := flat_congr j β t (fun k => A *ᵥ x k) (fun k => B *ᵥ x k) (by
    intro k b
    rw [← Pi.sub_apply,← Matrix.sub_mulVec,mulVec,dotProduct]
    exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (red b l) _) i
  have h' : j t ∣ (B.map j *ᵥ (flat j β x - c • w)) i := by
    rw [mulVec,dotProduct]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right ?_ _
    simpa [mul_comm] using hc l
  rw [flat_mulVec j β B] at h
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hz,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h'
  rw [show c * (z * w i) = w i * (z*c) by ring] at h'
  simpa only [sub_add_sub_cancel] using dvd_add h h'
end Q473Plus.Lie.Nearby

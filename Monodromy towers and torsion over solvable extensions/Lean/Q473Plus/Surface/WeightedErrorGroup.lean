import Q473Plus.Surface.WeightedErrorOpen

namespace Q473Plus.Surface
open scoped commutatorElement
variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G] {p : ℕ} [Fact p.Prime]
    {n t s : ℕ} {w : I → ℤ} {X Y : Matrix I I ℤ_[p]}

theorem weightedError_mul_right (hx : X ∈ weightedError p n w t)
    (hy : Y - 1 ∈ weightedError p n w s) : X * Y ∈ weightedError p n w t := by
  have h := weightedError_anti (Nat.le_add_right t s) (weightedError_mul hx hy)
  rw [mul_sub,mul_one] at h
  exact (sub_add_cancel (X*Y) X) ▸ (weightedError p n w t).add_mem h hx

theorem weightedError_prod (hx : X - 1 ∈ weightedError p n w t)
    (hy : Y - 1 ∈ weightedError p n w t) : X * Y - 1 ∈ weightedError p n w t := by
  have h := (weightedError p n w t).add_mem (weightedError_mul_right hx hy) hy
  rwa [sub_mul,one_mul,sub_add_sub_cancel] at h

def weightedErrorGroup (π : G →* (Matrix I I ℤ_[p])ˣ) (n : ℕ) (w : I → ℤ) (t : ℕ) :
    Subgroup G where
  carrier := {g | (π g).val - 1 ∈ weightedError p n w t ∧
    (π g⁻¹).val - 1 ∈ weightedError p n w t}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (π (a*b)).val - 1 ∈ _ ∧ (π ((a*b)⁻¹)).val - 1 ∈ _
    rw [mul_inv_rev,map_mul,map_mul,Units.val_mul,Units.val_mul]
    exact ⟨weightedError_prod ha.1 hb.1,weightedError_prod hb.2 ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2,by rw [inv_inv]; exact ha.1⟩

theorem weightedErrorGroup_anti {π : G →* (Matrix I I ℤ_[p])ˣ} (h : s ≤ t) :
    weightedErrorGroup π n w t ≤ weightedErrorGroup π n w s :=
  fun _ hg => ⟨weightedError_anti h hg.1,weightedError_anti h hg.2⟩

theorem weightedErrorGroup_open [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* (Matrix I I ℤ_[p])ˣ) (n : ℕ) (w : I → ℤ) (t : ℕ) (ct : Continuous π) :
    IsOpen (weightedErrorGroup π n w t : Set G) := by
  have c : Continuous (fun g => (π g).val - 1) :=
    (Units.continuous_val.comp ct).sub continuous_const
  have o := weightedError_open p n w t
  exact (o.preimage c).inter (o.preimage (c.comp continuous_inv))

private theorem weighted_comm {π : G →* (Matrix I I ℤ_[p])ˣ} {x y : G}
    (hx : x ∈ weightedErrorGroup π n w t) (hy : y ∈ weightedErrorGroup π n w s) :
    (π ⁅x,y⁆).val - 1 ∈ weightedError p n w (t+s) := by
  have a := weightedError_mul hx.1 hy.1
  have b := weightedError_mul hy.1 hx.1
  rw [Nat.add_comm s t] at b
  have h := (weightedError p n w (t+s)).sub_mem a b
  rw [show ((π x).val - 1)*((π y).val - 1) - ((π y).val - 1)*((π x).val - 1) =
    (π x).val*(π y).val - (π y).val*(π x).val by noncomm_ring] at h
  have r := weightedError_mul_right (weightedError_mul_right h hx.2) hy.2
  rw [sub_mul,sub_mul,mul_assoc (π y).val,map_inv,map_inv,Units.mul_inv,mul_one,
    Units.mul_inv] at r
  simpa only [commutatorElement_def,map_mul,map_inv,Units.val_mul] using r

theorem weightedErrorGroup_comm (π : G →* (Matrix I I ℤ_[p])ˣ)
    (n : ℕ) (w : I → ℤ) (t s : ℕ) :
    ⁅weightedErrorGroup π n w t,weightedErrorGroup π n w s⁆ ≤
      weightedErrorGroup π n w (t+s) := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  refine ⟨weighted_comm hx hy,?_⟩
  have h := weighted_comm hy hx
  rw [Nat.add_comm s t] at h
  simpa only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc] using h

end Q473Plus.Surface

import Q484.Tensor.Count

namespace Q484.Tensor

variable {A : Type*} [AddCommGroup A] {N n : ℕ} [NeZero N]

-- Section 2.1. A choice of division point Q and torsion coordinates b.
def divisionRow (b : (Fin n → ZMod N) →+ A) (Q : A) (x : MarkedCode N n) :
    A × (Fin n → A) :=
  (x.1.val • Q + b x.2.1, fun k => b (fun i => x.2.2 i k))

omit [NeZero N] in
theorem divisionRowMultiple (b : (Fin n → ZMod N) →+ A) (Q : A)
    (x : MarkedCode N n) :
    N • (divisionRow b Q x).1 = x.1.val • (N • Q) := by
  have hz : N • x.2.1 = 0 := by
    ext i
    simp [Pi.smul_apply, nsmul_eq_mul]
  change N • (x.1.val • Q + b x.2.1) = _
  rw [smul_add, ← map_nsmul, hz, map_zero, add_zero, smul_comm]

theorem divisionRowAction (b : (Fin n → ZMod N) →+ A)
    (hb : ∀ y : A, N • y = 0 → ∃ v, b v = y)
    (σ : A →+ A) (Q : A) (hQ : σ (N • Q) = N • Q) (χ : ZMod N) :
    ∃ c : MarkedCode N n, c.1 = χ ∧ ∀ x : MarkedCode N n,
      divisionRow b Q (markedRelabel c x) =
        (σ (divisionRow b Q x).1, fun k => σ ((divisionRow b Q x).2 k)) := by
  obtain ⟨t, ht⟩ := hb (σ Q - Q) (by rw [smul_sub, ← map_nsmul, hQ, sub_self])
  let e : Fin n → Fin n → ZMod N := fun j i => if i = j then 1 else 0
  have hex : ∀ j, ∃ v, b v = σ (b (e j)) := by
    intro j
    apply hb
    have hz : N • e j = 0 := by
      ext i
      simp [Pi.smul_apply, nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]
  choose M hM using hex
  have hlin (v : Fin n → ZMod N) :
      b (fun i => ∑ j, M j i * v j) = σ (b v) := by
    have hv : (∑ j, (v j).val • e j) = v := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp [e, nsmul_eq_mul]
    have hm : (fun i => ∑ j, M j i * v j) = ∑ j, (v j).val • M j := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp [nsmul_eq_mul, mul_comm]
    rw [hm, map_sum]
    conv_rhs => rw [← hv, map_sum, map_sum]
    simp only [map_nsmul, hM]
  refine ⟨(χ,t,fun i j => M j i), rfl, ?_⟩
  intro x
  apply Prod.ext
  · change x.1.val • Q + b (fun i => x.1 * t i + ∑ j, M j i * x.2.1 j) =
      σ (x.1.val • Q + b x.2.1)
    have ht' : (fun i => x.1 * t i + ∑ j, M j i * x.2.1 j) =
        x.1.val • t + (fun i => ∑ j, M j i * x.2.1 j) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply]
      simp [nsmul_eq_mul]
    rw [ht', map_add, map_nsmul, ht, smul_sub, hlin, map_add, map_nsmul]
    abel
  · funext k
    exact hlin (fun i => x.2.2 i k)

end Q484.Tensor

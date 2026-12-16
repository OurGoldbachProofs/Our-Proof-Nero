import Q484.Curve.Jet

namespace Q484.Curve
open Module

variable {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F]

/-- The row functions are images of coordinate differentials under
injective pullback, divided by one fixed nonzero rational differential.
The constants of differentiation in the function field are k. -/
theorem jet_pullback_minor {a : ℕ} (L : (Fin a → k) →ₗ[k] F)
    (hinj : Function.Injective L) (D : Derivation k F F)
    (hconst : ∀ z, D z = 0 → ∃ b : k, z = algebraMap k F b)
    (p q : Fin a) (hpq : p ≠ q) :
    L (Pi.single p 1) * D (L (Pi.single q 1)) ≠
      L (Pi.single q 1) * D (L (Pi.single p 1)) := by
  classical
  let u := L (Pi.single p 1)
  let v := L (Pi.single q 1)
  have hu : u ≠ 0 := by
    intro h
    have he := hinj (show L (Pi.single p 1) = L 0 by rw [map_zero]; exact h)
    simpa using congrFun he p
  change u * D v ≠ v * D u
  intro hw
  have he : u * (v / u) = v := by field_simp
  have hd : D (u * (v / u)) = D v := congrArg (fun z => D z) he
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have hz : D (v / u) = 0 := by
    apply (mul_eq_zero.mp (show u * D (v / u) = 0 from ?_)).resolve_left hu
    apply mul_left_cancel₀ hu
    calc
      u * (u * D (v / u)) = u * D v - (u * (v / u)) * D u := by
        rw [← hd]
        ring
      _ = u * 0 := by rw [he, hw, sub_self, mul_zero]
  obtain ⟨b, hb⟩ := hconst _ hz
  have hlin : L (Pi.single q 1) = L (b • Pi.single p 1) := by
    rw [map_smul, Algebra.smul_def]
    change v = algebraMap k F b * u
    rw [← hb, mul_comm, he]
  simpa [hpq, Ne.symm hpq] using congrFun (hinj hlin) q

/-- §12, lines 4659–4668. Evaluation at a transcendental point is a
field embedding. A change of local parameter rescales the first row
and adds a multiple of it to the derivative row. -/
theorem jet_order_of_pullback {E ι : Type*} [AddCommGroup E] [Module K E]
    [CharZero K] [Fintype ι] {a : ι → ℕ}
    (V : Submodule K E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (P S T : ∀ j, Submodule K (Fin (a j) → K))
    (hS : differentialCoeffs c 0 ∈ V → ∀ j, S j ≤ P j)
    (hT : differentialCoeffs c 1 ∈ V → ∀ j, T j ≤ P j)
    (hg : ∀ U : ∀ j, Submodule K (Fin (a j) → K),
      (U = S ∨ U = fun j => S j ⊔ T j) → (∀ j, U j ≤ P j) →
      DominantCurveIncidence (fun j => finrank K (P j)) a (fun j => finrank K (U j)))
    (i : ι) (hi : finrank K (P i) < a i)
    (L : (Fin (a i) → k) →ₗ[k] F) (hinj : Function.Injective L)
    (D : Derivation k F F) (hconst : ∀ z, D z = 0 → ∃ b : k, z = algebraMap k F b)
    (ev : F →+* K) (t u v : K) (ht : t ≠ 0) (hu : u ≠ 0)
    (hx : (fun j => t * ev (L (Pi.single j 1))) ∈ S i)
    (hy : (fun j => u * ev (D (L (Pi.single j 1))) + v * ev (L (Pi.single j 1))) ∈ T i) :
    (ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2) ∧
      (2 ≤ ∑ j, finrank K (S j) * (a j - finrank K (P j)) → ExactIntegralOrder V c 1) := by
  classical
  let p : Fin (a i) := ⟨0, by omega⟩
  refine jet_local_order V c hzero P S T hS hT hg i hi _ _ hx hy ?_ ?_
  · intro h
    have hz : t * ev (L (Pi.single p 1)) = 0 := congrFun h p
    have he := (mul_eq_zero.mp hz).resolve_left ht
    rw [← map_zero ev] at he
    have hl := ev.injective he
    have h0 := hinj (hl.trans (map_zero L).symm)
    simpa using congrFun h0 p
  · intro ha
    let q : Fin (a i) := ⟨1, by omega⟩
    have hpq : p ≠ q := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    refine ⟨p, q, ?_⟩
    intro h
    apply jet_pullback_minor L hinj D hconst p q hpq
    apply ev.injective
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ (mul_ne_zero ht hu)
    linear_combination h

end Q484.Curve

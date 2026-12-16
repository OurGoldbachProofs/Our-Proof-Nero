import Q484.Curve.LocalOrder

namespace Q484.Curve
open Module

variable {K E X ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [TopologicalSpace X] [Fintype ι]

theorem jet_positive {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (S : Submodule K W) {x : W}
    (hx : x ∈ S) (hn : x ≠ 0) : 0 < finrank K S := by
  have h : (⊥ : Submodule K W) < S := by
    refine lt_of_le_not_ge bot_le ?_
    intro he
    apply hn
    simpa using he hx
  simpa using Submodule.finrank_lt_finrank_of_lt h

/-- A nonzero Wronskian makes the kernel of the alternating coordinate
functional a proper subspace of the jet space containing the first row. -/
theorem jet_two {a : ℕ} (S : Submodule K (Fin a → K)) {x y : Fin a → K}
    (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ 0)
    (p q : Fin a) (hw : x p * y q ≠ x q * y p) :
    2 ≤ finrank K S := by
  let f : (Fin a → K) →ₗ[K] K :=
    { toFun := fun z => x p * z q - x q * z p
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf (z : Fin a → K) : f z = x p * z q - x q * z p := rfl
  have he : x ∈ S ⊓ LinearMap.ker f := by
    refine ⟨hx, LinearMap.mem_ker.mpr ?_⟩
    rw [hf, mul_comm, sub_self]
  have ht : S ⊓ LinearMap.ker f < S := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have hz := LinearMap.mem_ker.mp (show y ∈ LinearMap.ker f from (h hy).2)
    rw [hf] at hz
    exact hw (sub_eq_zero.mp hz)
  have hp := jet_positive _ he hn
  have hd := Submodule.finrank_lt_finrank_of_lt ht
  omega

/-- X is the topological space of the product of Grassmannians over
the field of definition. The dimension bound on the closed image is
the geometric fiber-dimension input, in quotient coordinates. -/
theorem jet_incidence {a : ι → ℕ}
    (P S : ∀ j, Submodule K (Fin (a j) → K))
    (hsub : ∀ j, S j ≤ P j)
    (x : X) (hx : closure ({x} : Set X) = Set.univ)
    (image : Set X) (hm : x ∈ image)
    (dim : Set X → ℕ)
    (hfull : dim Set.univ = ∑ j, finrank K (P j) * (a j - finrank K (P j)))
    (hf : dim (closure image) ≤
      (∑ j, (finrank K (P j) - finrank K (S j)) *
        (finrank K ((Fin (a j) → K) ⧸ S j) -
          (finrank K (P j) - finrank K (S j)))) + 1) :
    DominantCurveIncidence (fun j => finrank K (P j)) a (fun j => finrank K (S j)) := by
  have hd : closure image = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hx]
    exact closure_mono (Set.singleton_subset_iff.mpr hm)
  have hs (j : ι) := Submodule.finrank_mono (hsub j)
  refine ⟨hs, dim (closure image), ?_, ?_⟩
  · rw [hd, hfull]
  · apply hf.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    have hq := hits_quotient_codim (S j) (finrank K (P j)) (hs j) (P j).finrank_le
    have ha : finrank K (Fin (a j) → K) = a j := by simp
    rw [ha] at hq
    change (finrank K (P j) - finrank K (S j)) *
      (finrank K ((Fin (a j) → K) ⧸ S j) - (finrank K (P j) - finrank K (S j))) ≤
      (finrank K (P j) - finrank K (S j)) * (a j - finrank K (P j))
    apply le_of_eq
    exact Nat.add_right_cancel (hq.trans (by rw [← Nat.add_mul, Nat.sub_add_cancel (hs j)]))

/-- Row projections of a differential whose coefficient lies in V
land in the chosen plane. Taking two coefficients gives the sum of
their row spaces. -/
theorem jet_rows {W : Type*} [AddCommGroup W] [Module K W]
    {ρ : Type*} (V : Submodule K E) (P : Submodule K W)
    (row : ρ → E →ₗ[K] W) (h : ∀ i, V ≤ P.comap (row i))
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) :
    Submodule.span K (Set.range (fun i => row i u)) ⊔
      Submodule.span K (Set.range (fun i => row i v)) ≤ P := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i hu
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i hv

/-- Apply the two rank tests directly to the ideal-order criterion.
The geometric interface is uniform for the two possible lists of rows. -/
theorem jet_local_order [CharZero K] {a : ι → ℕ}
    (V : Submodule K E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (P S T : ∀ j, Submodule K (Fin (a j) → K))
    (hS : differentialCoeffs c 0 ∈ V → ∀ j, S j ≤ P j)
    (hT : differentialCoeffs c 1 ∈ V → ∀ j, T j ≤ P j)
    (hg : ∀ U : ∀ j, Submodule K (Fin (a j) → K),
      (U = S ∨ U = fun j => S j ⊔ T j) → (∀ j, U j ≤ P j) →
      DominantCurveIncidence (fun j => finrank K (P j)) a (fun j => finrank K (U j)))
    (i : ι) (hi : finrank K (P i) < a i)
    (x y : Fin (a i) → K) (hx : x ∈ S i) (hy : y ∈ T i) (hn : x ≠ 0)
    (hw : 2 ≤ a i → ∃ p q, x p * y q ≠ x q * y p) :
    (ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2) ∧
      (2 ≤ ∑ j, finrank K (S j) * (a j - finrank K (P j)) → ExactIntegralOrder V c 1) := by
  have hx' : x ∈ S i ⊔ T i := (show S i ≤ S i ⊔ T i from le_sup_left) hx
  have hy' : y ∈ S i ⊔ T i := (show T i ≤ S i ⊔ T i from le_sup_right) hy
  let J : ∀ j, Submodule K (Fin (a j) → K) := fun j => S j ⊔ T j
  refine local_hits_order V c hzero (fun j => finrank K (P j)) a
    (fun j => finrank K (S j)) (fun j => finrank K (J j))
    (fun h => hg S (.inl rfl) (hS h))
    (fun h k => hg (fun j => S j ⊔ T j) (.inr rfl)
      (fun j => sup_le (hS h j) (hT k j))) i hi (jet_positive _ hx' hn) ?_
  intro h
  obtain ⟨p, q, hpq⟩ := hw h
  exact jet_two _ hx' hy' hn p q hpq

end Q484.Curve

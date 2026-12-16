import Q484.Stopping.ScalarMovement

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

/-- L1245. Keep the chosen primes indexed by the original finite pool. -/
theorem scalarMovement_pool (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M b : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b)
    (pool : Finset ℕ) (hpool : ∀ p ∈ pool, p.Prime) (hc : 2 * b ≤ pool.card) (hne : pool.Nonempty) :
    ∃ t : Finset ↥pool, t.Nonempty ∧ pool.card ≤ 2 * t.card ∧
      ∀ p ∈ t, ∃ x ∈ reducedEquationLattice p.val F,
        (A.map (Int.castRingHom (ZMod p.val))).mulVec x ∉ reducedEquationLattice p.val F := by
  classical
  obtain ⟨s,hs,hcard,_,hmove⟩ := scalarMovement_half F A T hT hm R M b hR hA hsize pool hpool hc
  let e : ↥s ↪ ↥pool :=
    ⟨fun p => ⟨p.val, hs p.property⟩, fun _ _ he => Subtype.ext (congrArg (fun p : ↥pool => p.val) he)⟩
  let t := s.attach.map e
  have he : t.card = s.card := by simp [t]
  have hpos := Finset.card_pos.mpr hne
  refine ⟨t, Finset.card_pos.mp (by omega), by omega, ?_⟩
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
  exact hmove q.val q.property

end Q484.Stopping


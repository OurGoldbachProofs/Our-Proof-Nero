import Q484.Readout.NodeFieldBounds

namespace Q484.Readout
open MvPolynomial Q484.Smooth
variable {n : ℕ} {K σ : Type} [Field K] [Algebra K ℂ] [Fintype σ]
local notation "Σ₀" => Unit ⊕ (Option (Fin n) × σ)

theorem nodeFieldUniform (P : Fin n → σ → MvPolynomial σ K) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧
      ∀ {F : Type} [Field F] [Algebra K F] (ψ : F →ₐ[K] ℂ),
        (∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B) ∧
        (∀ i j, (nodeField (F := F) P i j).totalDegree ≤ d) := by
  classical
  let p := fun x : Fin n × Σ₀ => nodeField (F := K) P x.1 x.2
  let b := fun x => simplexMass (MvPolynomial.map (algebraMap K ℂ) (p x))
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 B, Finset.univ.sup (fun x => (p x).totalDegree), le_max_left _ _, ?_⟩
  intro F _ _ ψ
  have hm (i : Fin n) (j : Σ₀) :
      nodeField (F := F) P i j = MvPolynomial.map (algebraMap K F) (p (i,j)) := by
    rcases j with _ | ⟨(_ | l),j⟩
    · simp [p,nodeField]
    · simp only [p,nodeField]
      induction P i j using MvPolynomial.induction_on with
      | C a => simp
      | add q r hq hr => simp only [map_add,hq,hr]
      | mul_X q r hq => simp only [map_mul,map_X,rename_X,hq]
    · simp [p,nodeField]
  constructor
  · intro i j
    rw [hm, map_map, show ψ.toRingHom.comp (algebraMap K F) = algebraMap K ℂ from
      RingHom.ext fun a => ψ.commutes a]
    exact (hB (Set.mem_range_self (f := b) (i,j))).trans (le_max_right _ _)
  · intro i j
    rw [hm]
    simp only [totalDegree, support_map_of_injective _ (algebraMap K F).injective]
    exact Finset.le_sup (f := fun x => (p x).totalDegree) (Finset.mem_univ (i,j))

end Q484.Readout


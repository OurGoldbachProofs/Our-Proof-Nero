import Q484.QuantFull.IntegerComparison
import Q484.MixedFull.Reindex
namespace Q484.QuantTheta
open Q484.Main Q484.MovingCompare Q484.Stopping Q484.Mixed Q484.Tensor Q484.Readout Q484.Quant
open Q484.CompareFull Q484.Upper
open scoped Classical Matrix
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r t d : ℕ} {E : ℝ} {x : ι → K}

theorem graphRelabel (e : Fin d ≃ Letter ι) {k N : ℕ}
    (S : AddSubgroup ((Fin k → Letter ι) → ZMod N))
    (A : (Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N)) :
    relabelGroup (reindexUnit e A) (S.map (permute (wordEquiv k e) N).toAddMonoidHom) =
      (S.map (orderedTensor (ZMod N) (Letter ι) k A).toAddEquiv.toAddMonoidHom).map
        (permute (wordEquiv k e) N).toAddMonoidHom := by
  unfold relabelGroup
  rw [AddSubgroup.map_map, AddSubgroup.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro v
  funext w
  change tensorRelabel k (reindexUnit e A) (v ∘ wordEquiv k e) w =
    orderedTensor (ZMod N) (Letter ι) k A v (e ∘ w)
  rw [reindexUnit_apply]
  have h : (fun y : Fin k → Letter ι => (v ∘ wordEquiv k e) (e.symm ∘ y)) = v := by
    funext y
    exact congrArg v (show wordEquiv k e (e.symm ∘ y) = y by
      funext i; change e (e.symm (y i)) = y i; simp)
  rw [h]

theorem graphInteger (seq : QuantitativeInput r t E x) (B : Type) [Field B] [NumberField B]
    [Algebra B ℂ] (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (A C : ℝ) (j n m bound : ℕ) :
    let k := Fintype.card ι * r
    let N := m^k
    let y := seq.powerStage A n
    let F := powerForms k τ U v C (y (t-1)) y j
    let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (seq.c n))
    ∀ (S : AddSubgroup ((Fin k → Letter ι) → ZMod N))
      (g : (Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N)),
      FrequencyBudget (S.map (orderedTensor (ZMod N) (Letter ι) k g).toAddEquiv.toAddMonoidHom)
        ((rationalLattice V).toAddSubgroup.map (reduceIntegral N))
        (∏ l ∈ primeWindowSet ⌊y j⌋₊, l) →
      ∀ w : ι → ℤ, (∀ i, (w i).natAbs ≤ m^bound) →
      let M := periodDiagonal τ U * jetMatrix (fun i => (w i : ℂ))
      integerTest seq B e τ U v A C j n m bound
        (relabelGroup (reindexUnit e g) (S.map (permute (wordEquiv k e) N).toAddMonoidHom))
        (sampleDirection (gridJets B seq n e) w (fun _ => (M.submatrix e e)ᵀ)) := by
  intro k N y F V S g budget w hw M
  exact ⟨_,w,graphRelabel e S g,budget,hw,rfl⟩

#print axioms graphInteger
end Q484.QuantTheta


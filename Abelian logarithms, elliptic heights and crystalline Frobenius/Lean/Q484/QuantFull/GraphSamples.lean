import Q484.QuantFull.GridCorrected
import Q484.QuantFull.InitialTransform
import Q484.QuantFull.PermuteSample
import Q484.OneEquation.GraphSamples
namespace Q484.QuantTheta
open Q484.Smooth Q484.Main Q484.Stopping Q484.Readout Q484.Upper Q484.Corners Q484.Compression
open scoped Classical Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d k : ℕ}

theorem graphSamples {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {F : Set ((Fin k → Letter ι) → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p n q : ℕ}
    (cond : ConditionedAt (fun _ => Sum.inl ()) (sample k τ U v) F P p k n q)
    (e : Fin d ≃ Letter ι) :
    let m := sampledIndex F P q
    let N := m^k
    let W := fun l : ↥P => reducedEquationLattice l.val F
    ∀ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
      (B : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Letter ι) → ZMod l.val))
      (compl : ∀ l, IsCompl (W l) (B l)) (z : ∀ l, B l →ₗ[ZMod l.val] W l),
      let S := samplingSubgroup (fun _ => Sum.inl ()) P hq hd (fun l => pulledGraph (compl l) (z l))
      let S' := S.map (permute (wordEquiv k e) N).toAddMonoidHom
      S'.index = m ∧ ¬ p ∣ m ∧
        ∀ [NeZero N] [Fintype S'] {K : Type} [Field K] [CharZero K] (σ₀ : K →ₐ[ℚ] ℂ),
        let h₀ := fun j => pureCoordinates k (jetDirection ι K) (wordEquiv k e j)
        sampledBounds (globalFullTransform
          (fun _ : Fin k => ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ)
          (fun j => σ₀ (h₀ j))) m k N S' := by
  intro m N W hq hd B compl z S S'
  obtain ⟨hi,hp,h⟩ := Q484.OneEquation.graph_samples cond hq hd B compl z
  refine ⟨(S.index_map_equiv (permute (wordEquiv k e) N)).trans hi,hp,?_⟩
  intro nz ft K _ _ σ₀ h₀
  unfold h₀
  rw [initialTransform]
  exact permuteSample (wordEquiv k e) (S:=S) h

#print axioms graphSamples
end Q484.QuantTheta




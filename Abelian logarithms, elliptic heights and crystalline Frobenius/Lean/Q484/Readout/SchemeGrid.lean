import Q484.Readout.Tower
import Q484.Readout.SchemeLift
import Q484.Readout.Basis
import Q484.Readout.Kummer
import Q484.Readout.Residue

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

noncomputable section
universe u

variable {K L Ω : Type u} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]

abbrev fieldRows (E : Over (Spec (.of K))) (F : Type u) [Field F] [Algebra K F] :=
  schemePoints E (Over.mk (fieldSpecMap K F))

/-- L1304–1317 on actual scheme points. The injective period labels are
chosen once for the entire level, before the prime and its translation. -/
theorem schemeGridShears (A E : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [GrpObj E] [IsCommMonObj E] (π : E ⟶ A) [IsMonHom π]
    {KernelSpace TangentSpace ComplexPoints Idx : Type*} [AddCommGroup KernelSpace] [Module ℚ KernelSpace] [AddCommGroup TangentSpace] [Module ℂ TangentSpace]
    [AddCommGroup ComplexPoints] (i : KernelSpace →+ fieldRows E Ω) (inj : Function.Injective i)
    (exactAt : ∀ x, mapFieldPoints (L := Ω) π x = 0 → ∃ a, i a = x)
    (N threshold : ℕ) [NeZero N]
    (R : schemePoints E (Over.mk (𝟙 (Spec (.of K))))) (Q : fieldRows E L)
    (hQ : N • towerPoints K L Ω E Q = restrictPoints E (fieldPointArrow K Ω) R)
    (cover : ∀ b : fieldRows E Ω, N • b = 0 → ∃ a, towerPoints K L Ω E a = b)
    (k : fieldRows E Ω →+ ComplexPoints) (kinj : Function.Injective k)
    (algebraic : ∀ c : ComplexPoints, N • c = 0 → ∃ b, k b = c)
    (e : (Idx → ℂ) ≃ₗ[ℂ] TangentSpace) (exp : TangentSpace →+ ComplexPoints) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ j, ∃ a : ℤ, z j = a)
    (orbit : ∀ ℓ : ℕ, ℓ.Prime → threshold ≤ ℓ → ℓ ∣ N →
      ∀ q : fieldRows A Ω, ℓ • q = mapFieldPoints π (restrictPoints E (fieldPointArrow K Ω) R) →
      ∀ t : fieldRows A Ω, ℓ • t = 0 →
        ∃ g : Ω ≃ₐ[K] Ω, (∀ y : fieldRows A Ω, N • y = 0 → g • y = y) ∧ g • q = q + t) :
    ∃ label : (Idx → ZMod N) →+ fieldRows E L,
      (∀ v, k (towerPoints K L Ω E (label v)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v) ∧
      Function.Injective label ∧ (∀ t : fieldRows E L, N • t = 0 → ∃ v, label v = t) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], threshold ≤ ℓ → ∀ (hd : ℓ ∣ N) (u : Idx → ZMod ℓ),
      ∃ τ : L ≃ₐ[K] L, ∃ v : Idx → ZMod N,
      ∀ (x : ℕ) (w : Idx → ZMod N) (S : Idx → Idx → ZMod N),
        τ • (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ j, τ • label (S j) = label (S j)) ∧
        residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  have hj := towerPoints_injective K L Ω E
  obtain ⟨label, hl, hs, hi, compat⟩ :=
    periodLabels_uniform N _ hj cover k kinj algebraic e exp onto ker
  refine ⟨label, hl, hi, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, hv⟩ := hs (towerPoints K L Ω E t) (by rw [← map_nsmul, ht, map_zero])
    exact ⟨v, hj hv⟩
  intro ℓ _ hlarge hd u
  obtain ⟨small, hsmall, hb⟩ := compat ℓ hd
  have upstairs := schemeKummerOrbit A E π i inj exactAt (NeZero.ne N) (NeZero.ne ℓ) R
    (orbit ℓ Fact.out hlarge hd)
  obtain ⟨σ, fixed, v, shift, red⟩ := kummer_label_reduction hd hQ
    (fun g : Ω ≃ₐ[K] Ω => smul_extendPoints g R)
    ((towerPoints K L Ω E).comp label) small hs hsmall hb upstairs u
  have fixedL : ∀ t : fieldRows E L, N • t = 0 → σ.restrictNormal L • t = t := by
    intro t ht
    apply hj
    rw [towerPoints_commutes]
    exact fixed _ (by rw [← map_nsmul, ht, map_zero])
  have shiftL : σ.restrictNormal L • Q - Q = label v := by
    apply hj
    rw [map_sub, towerPoints_commutes]
    exact shift
  refine ⟨σ.restrictNormal L, v, ?_⟩
  intro x w S
  obtain ⟨row, cols⟩ := kummer_row_action _ Q label fixedL shiftL x w S
  exact ⟨row, cols, residueRow_shear hd red x w S⟩

end
end Q484.Readout



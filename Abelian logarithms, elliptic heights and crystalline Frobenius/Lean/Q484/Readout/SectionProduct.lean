import Q484.Readout.SectionRadius
import Q484.Readout.SectionDirection
import Q484.Readout.ProductSeries
import Q484.Readout.WordDenominator

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}

def sectionTube {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c) (ψ : L →+* ℂ)
    (x : fieldRows E.total L) (s : Γ(E.total.left,C.U)) (v : Fin n → ℂ) (z : ℂ) : Prop :=
  letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
  let σ : L →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
  let y := restrictPoints E.total (embeddingArrow σ) x
  ∃ exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ,
    complexExponential E exp ∧ ∃ R W : ℝ, ‖v‖ < R ∧
    (∀ w : Fin n → ℂ, ‖w‖ < R →
      (y + exp ((baseCoordinates ℂ c good).symm w)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) ∧
    (∀ w : Fin n → ℂ, ‖w‖ < R →
      ‖sectionAt C s (y + exp ((baseCoordinates ℂ c good).symm w))‖ ≤ W) ∧
    z = sectionAt C s (y + exp ((baseCoordinates ℂ c good).symm v))

set_option maxHeartbeats 3500000

theorem sectionProduct [NumberField L] {T : Type} {d : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U),
    ∀ (ψ : T → L →+* ℂ) (w : T → Fin d → ℂ) (I J P : Ideal (𝓞 L)) (B : ℕ)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (x : L) (_ : IdealClears I x) (y : Option (Fin n) → fieldRows E.total L)
      (hy : ∀ j, (y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (z : T → Unit ⊕ (Option (Fin n) × ρ) → ℂ),
      (∀ t, z t (.inl ()) = ψ t x + w t i) →
      (∀ t j u, sectionTube C c good (ψ t) (y j) (C.coord u)
        (fun l => w t (e j l)) (z t (.inr (j,u)))) →
      (∀ j u m, m ≤ B → ∀ a : Fin m → Fin n, IdealClears (I * J ^ m)
        (sectionValue C.U (wordDeriv D a (C.coord u)) (y j).toMul.left (hy j))) →
      (∀ m : ℕ, m ≤ B → IdealClears (P ^ m) (m.factorial : L)⁻¹) →
      ∀ u, IntegralSeries ψ w I (J * P) B 1 (fun t => z t u) := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  refine ⟨D,?_⟩
  intro ψ w I J P B i e x hx y hy z h0 ht hw hp
  refine productSeries ψ w I (J * P) B i e x hx
    (fun j u => sectionJet C D (y j) (hy j) (C.coord u)) ?_ z h0 ?_
  · intro j u
    exact algebraicJet_clears_mul D (fun s => sectionValue C.U s (y j).toMul.left (hy j))
      (C.coord u) (hw j u) hp
  · intro t j u
    letI : Algebra K ℂ := ((ψ t).comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] ℂ := { ψ t with commutes' := fun _ => rfl }
    obtain ⟨exp,h,R,W,hr,hm,hb,hz⟩ := ht t j u
    rw [hz]
    exact sectionJet_radius C h (baseCoordinates ℂ c good) D hD σ (y j) (hy j)
      (C.coord u) hm hb (fun l => w t (e j l)) hr

end Q484.Readout

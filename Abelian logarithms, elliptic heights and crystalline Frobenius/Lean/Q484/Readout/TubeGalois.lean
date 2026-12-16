import Q484.Readout.SectionProduct
import Q484.Readout.GaloisJet
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}

set_option maxHeartbeats 3000000

theorem sectionTube_galois {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (τ : L →+* ℂ) (g : L ≃ₐ[K] L)
    (x y : fieldRows E.total L) (hxy : g • x = y)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (s : Γ(E.total.left,C.U)) (v : Fin n → ℂ) {z z' : ℂ}
    (hz : sectionTube C c good (τ.comp g.toRingEquiv.toRingHom) x s v z)
    (hz' : sectionTube C c good τ y s v z') : z = z' := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  have hs (ψ : L →+* ℂ) (a : fieldRows E.total L)
      (ha : a.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (b : ℂ)
      (hb : sectionTube C c good ψ a s v b) :
      HasSum (fun k => ψ (sectionJet C D a ha s k) * ∏ i, v i ^ k i) b := by
    letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
    obtain ⟨exp,h,R,W,hr,hm,hb',he⟩ := hb
    rw [he]
    exact sectionJet_radius C h (baseCoordinates ℂ c good) D hD σ a ha s hm hb' v hr
  have h := hs _ x hx z hz
  apply HasSum.unique h
  have he (k : Fin n → ℕ) : (τ.comp g.toRingEquiv.toRingHom) (sectionJet C D x hx s k) =
      τ (sectionJet C D y hy s k) :=
    congrArg τ (sectionJet_galois C D g x y hxy hx hy s k)
  simp only [he]
  exact hs _ y hy z' hz'

theorem gridTube_galois {N d : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (τ : L →+* ℂ) (g : L ≃ₐ[K] L)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (hm : ∀ x j, (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (chart : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (v : (Fin d → ℂ) → Option (Fin n) → Fin n → ℂ)
    (f : Fin N → (Fin d → ℂ) → ℂ)
    (h0 : ∀ x ψ w, (∀ i, ‖w i‖ = 1) → chart x ψ w (.inl ()) = f x.1 w)
    (ht : ∀ x ψ w j u, (∀ i, ‖w i‖ = 1) → sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
      (v w j) (chart x ψ w (.inr (j,u)))) :
    ∀ x w, (∀ i, ‖w i‖ = 1) → chart x (τ.comp g.toRingEquiv.toRingHom) w =
      chart (fullGridPerm label hi ho Q hf g x) τ w := by
  intro x w hw
  funext a
  rcases a with (_ | ⟨j,u⟩)
  · rw [h0 _ _ _ hw, h0 _ _ _ hw]
    rfl
  · exact sectionTube_galois C hU c good τ g _ _ (gridBlock_smul Q label hi ho hf g x j)
      (hm x j) (hm _ j) (C.coord u) (v w j) (ht x _ w j u hw) (ht _ τ w j u hw)

end Q484.Readout


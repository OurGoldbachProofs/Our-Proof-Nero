import Q484.PositiveSection.ZeroOtherCoordJet
import Q484.PositiveSection.ZeroDerivCoord
import Q484.PositiveSection.ZeroTupleCoord
import Q484.Readout.SectionEval

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Local MvPolynomial
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

variable {n l N : ℕ} {ρ K F : Type} [Field K] [Field F] [Algebra K F]

noncomputable def zeroOtherW (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (P : Fin n → ρ → MvPolynomial ρ K) (t : Fin l) :
    Unit ⊕ (Option (Fin n) × ρ) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K
  | .inl _ => if t = i then 1 else 0
  | .inr (a,j) => Function.extend (e a)
      (fun u => rename (fun v => Sum.inr (a,v)) (P u j)) 0 t

theorem zeroOtherGridJet [Fintype ρ] [CharZero F] [NeZero N]
    {A : AbelianVariety K} {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    ∀ (x : FullGrid (Fin n) N), chartKeep C 0 label x →
    ∀ j, algebraicJet (fun t => zeroWordD
      (fun a b => MvPolynomial.map (algebraMap K F) (zeroOtherW i e P a b)) t)
      (aeval (zeroTupleCoord C label x)) (X j) =
      letterCoordinates C 0 label i e (fun a => D a) x j := by
  letI := (sectionConstants C).toAlgebra
  intro D P hp x hx
  let W := fun a b => MvPolynomial.map (algebraMap K F) (zeroOtherW i e P a b)
  refine zeroDerivCoord C 0 label i e (fun a => D a) x hx W (zeroTupleCoord C label x) ?_ ?_ ?_
  · intro t
    simp [W,zeroOtherW,apply_ite]
  · rw [zeroTupleCoord,dif_pos hx]
    rfl
  · rintro ⟨a,j⟩
    let y := gridBlock 0 label x a
    refine zeroOtherCoordJet (e a) (fun v => Sum.inr (a,v)) W (zeroTupleCoord C label x)
      C.coord D P (sectionRing C y.toMul (hx a)) (sectionRing_constants C y.toMul (hx a))
      hp ?_ ?_ ?_ j
    · intro v
      rw [zeroTupleCoord,dif_pos hx]
      rfl
    · intro t v
      simp only [W,zeroOtherW,(e a).injective.extend_apply]
    · intro t ht v
      simp only [W,zeroOtherW,Function.extend_apply' _ _ _ ht,Pi.zero_apply,map_zero]

end Q484.PositiveSection

import Q473Plus.Surface.FourHalves
import Q473Plus.Surface.OneCurve

namespace Q473Plus.Surface
open Matrix Q473Plus.Exact.Words Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {R S L : Type*} [CommRing R] [CommRing S] [Group L]

def halvesAction (f : R →+* S) (j : L →* Matrix.GeneralLinearGroup (Fin 4) R) :
    MulAction L (Space S) where
  smul g x := fourHalves S ((f.mapMatrix (j g).val) *ᵥ (fourHalves S).symm x)
  one_smul x := by
    change fourHalves S ((f.mapMatrix (j 1).val) *ᵥ (fourHalves S).symm x) = x
    rw [map_one,Units.val_one,map_one,one_mulVec,LinearEquiv.apply_symm_apply]
  mul_smul g h x := by
    change fourHalves S ((f.mapMatrix (j (g*h)).val) *ᵥ (fourHalves S).symm x) =
      fourHalves S ((f.mapMatrix (j g).val) *ᵥ (fourHalves S).symm
        (fourHalves S ((f.mapMatrix (j h).val) *ᵥ (fourHalves S).symm x)))
    rw [map_mul,Units.val_mul,map_mul,LinearEquiv.symm_apply_apply,mulVec_mulVec]

theorem halves_reduce (f : R →+* S) (v : Fin 4 → R) :
    reducePair f (fourHalves R v) = fourHalves S (f ∘ v) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem halves_action_reduce (f : R →+* S) (j : L →* Matrix.GeneralLinearGroup (Fin 4) R)
    (g : L) (v : Fin 4 → R) :
    letI := halvesAction f j
    g • reducePair f (fourHalves R v) = reducePair f (fourHalves R ((j g).val *ᵥ v)) := by
  letI := halvesAction f j
  change fourHalves S ((f.mapMatrix (j g).val) *ᵥ (fourHalves S).symm
    (reducePair f (fourHalves R v))) = _
  rw [halves_reduce,LinearEquiv.symm_apply_apply,halves_reduce]
  apply congrArg (fourHalves S)
  funext i
  exact (f.map_mulVec (j g).val v i).symm

variable {K : Type} [Field K] {A : AbelianVariety K}
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    {l : ℕ} [Fact l.Prime]

theorem residual_of_standard
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ p, F p)
    (place : standardPlace A l ((Pi.evalMonoidHom F l).comp ρ)) : residualPlace A l ρ := by
  obtain ⟨G,e,C,_,symp,action⟩ := place
  let f := PadicInt.toZModPow (p := l) 1
  let j := G.subtype.comp e.toMonoidHom
  letI act := halvesAction f j
  refine ⟨act,(C.coord 1 (by decide)).trans (fourHalves _).toAddEquiv,?_,?_⟩
  · intro g x y hx
    have h := LayerCoordinates.representation_apply (Gal K) C 1 (by decide) g x y hx
    rw [← action] at h
    exact congrArg (fourHalves _) h.symm
  · intro E hE
    obtain ⟨g,hg⟩ := standard_full G symp E hE
    obtain ⟨z,rfl⟩ := e.surjective g
    refine ⟨z,?_⟩
    intro x
    obtain ⟨v,rfl⟩ := (fourHalves ℤ_[l]).surjective x
    exact (halves_action_reduce f j z v).trans (congrArg (reducePair f) (hg v))

end Q473Plus.Surface


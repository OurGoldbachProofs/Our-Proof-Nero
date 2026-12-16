import Q484.Smooth.JointPhysical
import Q484.Smooth.TensorJet

namespace Q484.Smooth

def jetFinOne (m : ℕ) : JetIndex 1 m ≃ Fin m where
  toFun a := ⟨a.val 0, by simpa [jetDegree, Fin.sum_univ_one] using a.property⟩
  invFun i := ⟨fun _ => i.val, by simpa [jetDegree, Fin.sum_univ_one] using i.isLt⟩
  left_inv a := by
    apply Subtype.ext
    funext j
    fin_cases j
    rfl
  right_inv i := rfl

def jointJetOne (R : Type*) (m : ℕ) : (R → JetIndex 1 m) ≃ (R → Fin m) where
  toFun a r := jetFinOne m (a r)
  invFun b r := (jetFinOne m).symm (b r)
  left_inv a := funext fun r => (jetFinOne m).symm_apply_apply (a r)
  right_inv b := funext fun r => (jetFinOne m).apply_symm_apply (b r)

def jointJetRows (R G : Type*) (m : ℕ) :
    ((R → G) × (R → JetIndex 1 m)) ≃ (R → Fin m × G) where
  toFun p r := (jetFinOne m (p.2 r), p.1 r)
  invFun y := (fun r => (y r).2, fun r => (jetFinOne m).symm (y r).1)
  left_inv p := Prod.ext rfl (funext fun r => (jetFinOne m).symm_apply_apply (p.2 r))
  right_inv y := funext fun r => Prod.ext ((jetFinOne m).apply_symm_apply (y r).1) rfl

variable {R G F : Type*} [Fintype R] [Group G]

noncomputable def jointCharacter (χ : R → F → G →* ℂˣ) :
    Matrix (R → G) (R → F) ℂ :=
  Matrix.of fun y f => ∏ r, (χ r (f r) (y r) : ℂ)

noncomputable def jointJetMatrix (χ : R → F → G →* ℂˣ) (x : R → F → ℂ) (m : ℕ) :
    Matrix ((R → G) × (R → JetIndex 1 m)) (R → F) ℂ :=
  (jointMatrix (fun r => sampleForward (χ r) (x r) m)).submatrix (jointJetRows R G m) id

theorem jointCharacterColumn (χ : R → F → G →* ℂˣ) (x : R → F → ℂ) (m : ℕ)
    (y : R → G) (a : R → JetIndex 1 m) (f : R → F) :
    jointJetMatrix χ x m (y,a) f = jointCharacter χ y f *
      tensorJetColumn m (fun r (_ : Fin 1) => x r (f r)) a := by
  unfold tensorJetColumn
  rw [jointCharacter, Matrix.of_apply, ← Finset.prod_mul_distrib]
  change (∏ r, (χ r (f r) (y r) : ℂ) *
    (x r (f r) ^ (a r).val 0 / ((a r).val 0).factorial)) = _
  apply Finset.prod_congr rfl
  intro r _
  simp [multiJetColumn, jetCoeff, Fin.prod_univ_one]

end Q484.Smooth

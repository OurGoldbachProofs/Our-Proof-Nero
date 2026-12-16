import Q484.ChartPhysical.True
import Q484.Arch.GridEvaluation
import Q484.Criterion.BoundedExtension
import Q484.PositiveSection.ZeroSpecialize

namespace Q484.ChartPhysical
open Q484.Arch Q484.Smooth Q484.Criterion Q484.ReceivingFull
open Q484.Readout Q484.PositiveSection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n N l : ℕ} [NeZero N] {F : Type} [Field F]

theorem signedRaw (J : ℕ)
    (a : FullGrid (Fin n) N → (Fin l → ℕ) →
      MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :
    let G := Multiplicative (FullGrid (Fin n) N)
    let order := fun x : JetIndex l J × G => (x.2.toAdd, (globalJetOrder G l J x).2)
    let raw : Matrix (JetIndex l J × G) (JetIndex l J × G) (MvPolynomial (Fin n) F) :=
      shiftedJet (jetIndices l J) (globalJetOrder (FullGrid (Fin n) N) l J) 1
        (fun x j => zeroSpecialize (a x j))
    raw = ((polyGridJet (jetIndices l J) a).map zeroSpecialize).submatrix order order := by
  intro G order raw
  apply Matrix.ext
  intro i j
  simp only [raw, order, Matrix.submatrix_apply, Matrix.map_apply, polyGridJet,
    shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
  change (if i.2.toAdd = j.2.toAdd ∧ j.1.val ≤ i.1.val then
      zeroSpecialize (a j.2.toAdd (i.1.val - j.1.val)) else 0) =
    zeroSpecialize (if i.2.toAdd = j.2.toAdd then
      (if j.1.val ≤ i.1.val then a j.2.toAdd (i.1.val - j.1.val) else 0) else 0)
  by_cases h : i.2.toAdd = j.2.toAdd <;>
    by_cases h' : j.1.val ≤ i.1.val <;> simp [h, h']

theorem signedRaw_trueIndex {A B : Type} {k m : ℕ} (J : ℕ)
    (a : BoundedAlphabet (A × B) k m → FullGrid (Fin n) N → (Fin l → ℕ) →
      MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) (u : BoundedAlphabet (A × B) k m) :
    let G := Multiplicative (FullGrid (Fin n) N)
    let order := fun x : JetIndex l J × G => (x.2.toAdd, (globalJetOrder G l J x).2)
    let raw := boundedExtension m (fun _ : Unit => fun r =>
      shiftedJet (jetIndices l J) (globalJetOrder (FullGrid (Fin n) N) l J) 1
        (fun x j => zeroSpecialize (a r x j))) ()
    raw (trueIndex u) =
      ((polyGridJet (jetIndices l J) (a u)).map zeroSpecialize).submatrix order order := by
  intro G order raw
  unfold raw trueIndex
  rw [boundedExtension_apply _ _ _ _ _ _ u.2.property]
  exact signedRaw J (a u)

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedRaw_trueIndex

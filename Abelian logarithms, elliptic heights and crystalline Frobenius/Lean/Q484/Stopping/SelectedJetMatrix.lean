import Q484.Stopping.LatticeSampling
import Q484.Smooth.JetSampling

namespace Q484.Stopping
open Q484.Smooth

variable {κ : Type*} [DecidableEq κ] {n N : ℕ} [NeZero N]

private def selectedResidue (key : Fin n ↪ κ) (i : Fin n → Fin N) (k : κ) : ZMod N :=
  ∑ p, if key p = k then ((i p).val : ZMod N) else 0

private theorem selectedResidue_key (key : Fin n ↪ κ) (i : Fin n → Fin N) (p : Fin n) :
    selectedResidue key i (key p) = ((i p).val : ZMod N) := by
  simp [selectedResidue, key.injective.eq_iff]

def selectedFrequency (key : Fin n ↪ κ) :
    (Fin n → Fin N) ↪ Multiplicative (κ → ZMod N) where
  toFun i := Multiplicative.ofAdd (selectedResidue key i)
  inj' := by
    intro i j e
    funext p
    apply Fin.ext
    have h := congrArg (fun f : Multiplicative (κ → ZMod N) => f.toAdd (key p)) e
    change selectedResidue key i (key p) = selectedResidue key j (key p) at h
    rw [selectedResidue_key, selectedResidue_key] at h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (i p).isLt, Nat.mod_eq_of_lt (j p).isLt]
      using congrArg ZMod.val h

variable [Fintype κ]

private theorem selectedSum {R : Type*} [Semiring R] (key : Fin n ↪ κ)
    (i : Fin n → Fin N) (v : κ → R) (φ : ZMod N → R) (hφ : φ 0 = 0) :
    ∑ k, φ (selectedResidue key i k) * v k =
      ∑ p, φ ((i p).val : ZMod N) * v (key p) := by
  calc
    _ = ∑ k ∈ Finset.univ.map key, φ (selectedResidue key i k) * v k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hk
      have hk' : ∀ p, key p ≠ k := fun p e =>
        hk (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, e⟩)
      simp [selectedResidue, hk', hφ]
    _ = _ := by rw [Finset.sum_map]; simp only [selectedResidue_key]

theorem selectedFrequency_char (S : AddSubgroup (κ → ZMod N)) (key : Fin n ↪ κ)
    (i : Fin n → Fin N) (g : Multiplicative S) :
    (latticePair S (selectedFrequency key i) g : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * g.toAdd.val (key p)).val / N) := by
  rw [latticePair_apply]
  have e := selectedSum key i g.toAdd.val id rfl
  simp only [id_eq] at e
  change ZMod.stdAddChar (∑ k, selectedResidue key i k * g.toAdd.val k) = _
  rw [e, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

theorem selectedFrequency_node (h : κ → ℂ) (key : Fin n ↪ κ) (i : Fin n → Fin N) :
    latticeNode h (selectedFrequency key i) = ∑ p, ((i p).val : ℂ) * h (key p) := by
  have e := selectedSum key i h (fun z => (z.val : ℂ)) (by simp)
  rw [latticeNode, integralForm_apply]
  simp only [latticeLift, Int.cast_natCast]
  change ∑ k, ((selectedResidue key i k).val : ℂ) * h k = _
  rw [e]
  exact Finset.sum_congr rfl fun p _ => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i p).isLt]

theorem selectedJetMatrix (S : AddSubgroup (κ → ZMod N)) (h : κ → ℂ)
    (key : Fin n ↪ κ) (m : ℕ) :
    (sampleJets (latticePair S) (latticeNode h) m).submatrix
        (Prod.swap : Fin m × Multiplicative S → _) (selectedFrequency key (N := N)) =
      Matrix.of (fun y i => Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * y.2.toAdd.val (key p)).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) * h (key p)) y.1) := by
  ext y i
  exact sampleGridColumn m (latticePair S) (latticeNode h) (selectedFrequency key)
    (fun g p => g.toAdd.val (key p)) (fun p => h (key p))
    (selectedFrequency_char S key) (selectedFrequency_node h key) y i

end Q484.Stopping

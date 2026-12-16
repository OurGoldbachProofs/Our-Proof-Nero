import Q484.Stopping.LatticePullback
import Q484.Stopping.SamplingSubgroup

namespace Q484.Stopping
variable {κ : Type} (pool : Finset ℕ)
    (C : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))

def poolPullback (z : ℤ) : Submodule ℤ (κ → ℤ) :=
  if hz : z.toNat ∈ pool then integralPullback (C ⟨z.toNat,hz⟩) else ⊤

theorem poolPullback_nat (l : ℕ) (hl : l ∈ pool) :
    poolPullback pool C l = integralPullback (C ⟨l,hl⟩) := by
  simp [poolPullback,hl]

theorem poolPullback_multiple :
    ∀ z ∈ pool.image (fun l : ℕ => (l : ℤ)), ∀ v, z • v ∈ poolPullback pool C z := by
  intro z hz v
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
  rw [poolPullback_nat pool C l hl]
  exact integralPullback_multiple _ v

theorem poolPullback_sup [Fintype κ] (F : Set (κ → ℤ))
    (W : Submodule ℤ (κ → ℤ))
    (hW : ∀ v : κ → ℤ, (∀ f ∈ F, ∑ i, f i * v i = 0) → v ∈ W)
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (C l)) :
    ∀ z ∈ pool.image (fun l : ℕ => (l : ℤ)), W ⊔ poolPullback pool C z = ⊤ := by
  intro z hz
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
  rw [poolPullback_nat pool C l hl]
  exact integralPullback_sup F W hW _ (hc ⟨l,hl⟩).sup_eq_top

theorem poolPullback_sampling {N q : ℕ} (e : κ) (hqN : q ∣ N)
    (hd : ∀ l : ↥pool, l.val ∣ N) (v : κ → ℤ) (hv : (q : ℤ) ∣ v e)
    (hu : ∀ z ∈ pool.image (fun l : ℕ => (l : ℤ)), v ∈ poolPullback pool C z) :
    (fun i => (v i : ZMod N)) ∈ samplingSubgroup e pool hqN hd C := by
  refine (samplingSubgroup_cast e pool hqN hd C v).mpr ⟨hv,?_⟩
  intro l
  have hv' := hu _ (Finset.mem_image_of_mem (fun n : ℕ => (n : ℤ)) l.property)
  rw [poolPullback_nat pool C l.val l.property] at hv'
  exact hv'

end Q484.Stopping

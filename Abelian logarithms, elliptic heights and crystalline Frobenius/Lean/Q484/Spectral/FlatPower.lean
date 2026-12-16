import Q484.Spectral.NetworkProduct

namespace Q484.Spectral
open scoped Classical

variable {S J : Type*} [Fintype S] [Fintype J] {d e : S → Type*}
  [∀ i, Fintype (d i)]

theorem flatPower (K : Type*) [Fintype K] [DecidableEq J] [DecidableEq K]
    (A : ∀ i, Matrix (e i) (J → d i) ℂ) (T : J → (∀ i, d i) → ℂ) :
    ∃ B : ∀ i, Matrix (K → e i) (K × J → d i) ℂ, ∀ out : ∀ i, K → e i,
      contractSites B (siteProduct (d := fun _ => d) (fun r : K × J => T r.2)) out =
        ∏ k, contractSites A (siteProduct (d := fun _ => d) T) (fun i => out i k) := by
  refine ⟨fun i => Matrix.of (fun (x : K → e i) (y : K × J → d i) =>
    ∏ k, A i (x k) (fun j => y (k,j))), ?_⟩
  intro out
  simp only [contractSites, siteProduct, Matrix.of_apply]
  rw [Fintype.prod_sum]
  let curryLabels : (∀ i, K × J → d i) ≃ (K → ∀ i, J → d i) :=
    { toFun := fun y k i j => y i (k,j)
      invFun := fun z i r => z r.1 i r.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← curryLabels.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm, Fintype.prod_prod_type]
  rfl

end Q484.Spectral

import Q484.JointCrystal.JetSample
import Q484.JointCrystal.Coordinates

namespace Q484.JointCrystal
open Matrix Q484.Crystal
variable {ι κ K : Type} [Field K] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

theorem jet_zero_agree (B : Matrix (Fin 2) (Fin 2) K) (c : Cross ι κ K)
    (i j : Col ι κ) (hj : pureColumn j) :
    jetMatrix B 0 c i j = pureColMatrix B i j := by
  classical
  have hz : logPart (Pi.single j (1 : K)) = 0 := by
    funext ia
    cases j <;> simp_all [pureColumn, logPart, Pi.single_apply]
  rw [jetMatrix, LinearMap.toMatrix'_apply]
  cases i with
  | moving a b =>
    cases j <;> simp_all [jetMap, pureColMatrix, Pi.single_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, pureColumn]
    rename_i u v
    fin_cases u <;> simp
  | _ =>
    simp [jetMap, hz, Pi.single_apply, Matrix.mulVec, dotProduct]
    <;> cases j <;> simp_all [pureColumn, pureColMatrix, Pi.single_apply]

theorem jet_cancel_marks (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) :
    ∃ n : MarkIndex ι κ → K, ∀ d : Cross ι κ K,
      jetMatrix B m c * jetMatrix 1 n d = jetMatrix B 0 (d + c) := by
  let u : ι × Fin 2 → K := fun i => m (.inl i)
  let n : MarkIndex ι κ → K := Sum.elim (-u) (fun j => c u j - m (.inr j))
  refine ⟨n, fun d => ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  simp only [jetMatrix, LinearMap.toMatrix'_mulVec]
  generalize (Pi.single i (1 : K) : Col ι κ → K) = x
  have e : logPart (jetMap 1 n d x) = logPart x - x .scalar • u := by
    funext ia
    simp [logPart, jetMap, n, sub_eq_add_neg]
  funext s
  cases s with
  | center j =>
    change jetMap 1 n d x (.center j) + c (logPart (jetMap 1 n d x)) j +
      jetMap 1 n d x .scalar * m (.inr j) = _
    rw [e, map_sub, map_smul]
    simp [jetMap, n]
    ring
  | _ => simp [jetMap, n, u]

theorem image_agree {G : Type} [Mul G]
    (ρ : G → Matrix (Col ι κ) (Col ι κ) K)
    (mul : ∀ x y, ρ (x * y) = ρ x * ρ y)
    (lift : ∀ B : Matrix (Fin 2) (Fin 2) K, B.det = 1 →
      ∃ σ m c, ρ σ = jetMatrix B m c)
    (translate : ∀ n : MarkIndex ι κ → K, ∃ τ d, ρ τ = jetMatrix 1 n d)
    (b : Fin 5 → K) :
    ∃ σ, ∀ i j, pureColumn j → ρ σ i j = shearColMatrix b i j := by
  obtain ⟨σ, m, c, hσ⟩ := lift _ (fiveShears_det b)
  obtain ⟨n, hn⟩ := jet_cancel_marks (fiveShears b) m c
  obtain ⟨τ, d, hτ⟩ := translate n
  refine ⟨σ * τ, ?_⟩
  rw [mul, hσ, hτ, hn]
  exact jet_zero_agree _ _

end Q484.JointCrystal

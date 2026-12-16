import Q473Plus.Effect.GenericCoordinates
namespace Q473Plus.Effect
variable {k S R : Type} [Field k] [Field S] [Algebra k S] [CommRing R] [Algebra k R]
    {n l m : ℕ} {ι : Type} [Finite ι]

def genericSearch [DecidableEq S] (z : Fin n → S) (hz : IsTranscendenceBasis k z)
    (g : S) (hg : g ≠ 0) (hm : 0 < m)
    (H : Fin l → S) (j : Fin l) (hj : H j ≠ 0)
    (A : ι → Subalgebra k S) [∀ i, IsIntegrallyClosed (A i)] [∀ i, IsFractionRing (A i) S]
    (scale : ι → S) (reg : ∀ i, g * scale i ^ m ∈ A i)
    (forms : ∀ i q, g * z q * scale i ^ m ∈ A i)
    (L : ℤ × ℤ → Submodule k R) (generic : R →ₐ[k] S)
    (extend : ∀ a : ℕ, ∀ s : S, (∀ i q, s * H q * scale i ^ a ∈ A i) →
      ∃ u ∈ L (-1,a), generic u = s)
    {rank : ℕ → ℕ} (basis : ∀ a, Fin (rank a) → R)
    (span : ∀ a : ℕ, L (-1,a) = Submodule.span k (Set.range (basis a))) :
    {p : ℕ × R // 0 < p.1 ∧ p.2 ∈ L (-1,p.1) ∧ p.2 ≠ 0} := by
  let value := fun p : ℕ × ℕ => if h : p.2 < rank p.1 then basis p.1 ⟨p.2,h⟩ else 0
  let check := fun p : ℕ × ℕ => decide (0 < p.1 ∧ generic (value p) ≠ 0)
  have hit : ∃ p, check p = true := by
    obtain ⟨a,ha,s,hs,h⟩ := big_section z hz g hg hm H j hj A scale reg forms
    obtain ⟨u,hu,e⟩ := extend a s h
    rw [span] at hu
    obtain ⟨i,hi⟩ := (test_sections (basis a) generic).mp ⟨u,hu,e.symm ▸ hs⟩
    refine ⟨(a,i.val),decide_eq_true ⟨ha,?_⟩⟩
    have hn : basis a i ≠ 0 := fun eq => hi (by rw [eq,map_zero])
    simpa [value,i.isLt] using hi
  let sol := certificate Nat.unpair (fun ⟨a,i⟩ => ⟨Nat.pair a i,Nat.unpair_pair a i⟩) check hit
  have ok : 0 < sol.val.1 ∧ generic (value sol.val) ≠ 0 := of_decide_eq_true sol.property
  refine ⟨(sol.val.1,value sol.val),ok.1,?_,fun e => ok.2 (by rw [show value sol.val = 0 from e,map_zero])⟩
  dsimp only
  rw [span]
  unfold value
  split
  · exact Submodule.subset_span ⟨_,rfl⟩
  · exact Submodule.zero_mem _
end Q473Plus.Effect
